import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s36266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 9002812839971183280166) (lf 57349)) (node (lf 532513) (lf 1080976073842098252) (lf 532513) (lf 532513)) (node (lf 127008023109831) (lf 900825490670485556) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490069641) (lf 3293523) (lf 9002983983354093436978) (lf 13490069641)) (node (lf 16174817425) (lf 8043708236831480463376) (lf 16174817425) (lf 16174817425)) (node (lf 44535523139655) (lf 927853679062138956) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 8117315064743311228936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 878307490117713936) (lf 8117513256112264724548) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 8855419025868775440412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 122608700391436) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077785) (lf 828753594659684364) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 112161125400620) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187741) (lf 14630469716) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398294557) (lf 105014769614890) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 7748380189865518874644) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335435) (lf 3195187) (lf 801734197529428010) (lf 1335435)) (node (lf 30239724199943) (lf 1117024662070427760) (lf 30239724199943) (lf 30239724199943)) (node (lf 1044953874296258756) (lf 8043708256622689763380) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915977) (lf 134155384815696) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143965709) (lf 3440993) (lf 891813886658396216) (lf 42333143965709)) (node (lf 102816619602099) (lf 113260167282716) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465229) (lf 9150548944137946316878) (lf 5436465229) (lf 5436465229)) (node (lf 7718199347) (lf 7231952413996934955016) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981059645553156100) (lf 878304192388087836) (lf 945866977925791818) (lf 10182981059645553156100)) (node (lf 66524816023607) (lf 13423198254) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 860278798225293332) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 846777889042399244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129237020685) (lf 963877534318641198) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 927840484519739436) (lf 1564859) (lf 1564859)) (node (lf 6241787937) (lf 1004423675128807474) (lf 6241787937) (lf 6241787937)) (node (lf 8657969217) (lf 9002812830075578630164) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 882798990822244394) (lf 13221568645)) (node (lf 32438747488267) (lf 136349106503696) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291179273090748661770) (lf 9150449853951027707962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958123) (lf 1099005867393450088) (lf 1958123) (lf 1958123))) (node (node (lf 11745239183) (lf 3441009) (lf 8560280143281303289912) (lf 11745239183)) (node (lf 3557187605) (lf 7084360458003596869660) (lf 3557187605) (lf 3557187605)) (node (lf 50033618214931) (lf 860268901815189512) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272185396) (lf 7748515291257270468616) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12282159251) (lf 1597484) (lf 1044956066809086032) (lf 12282159251)) (node (lf 33539064487979) (lf 13423263798) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885015) (lf 1098983322371915796) (lf 16711885015) (lf 16711885015)) (node (lf 8255266907) (lf 909834881834975244) (lf 8255266907) (lf 8255266907))) (node (node (lf 846764701413228692) (lf 963877534855512118) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 565315) (lf 13422460972) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1098983324787834936) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 8117414150532183326740) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 9002857882564526833714) (lf 13355835527)) (node (lf 1433647) (lf 7084369458605781860368) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 112163608494156) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 6272559592575707807752) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512712200) (lf 3219847) (lf 9002956967253887303740) (lf 10035389081661512712200)) (node (lf 134702859460787) (lf 927851484870721564) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972369429) (lf 1044957718224109576) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 8560235080896750436360) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139157) (lf 1335380) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150619963546) (lf 13691846732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139083) (lf 122606687223846) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248985277) (lf 127550328799244) (lf 17248985277) (lf 17248985277))) (node (node (lf 1826977) (lf 918839888039215168) (lf 1826977) (lf 1826977)) (node (lf 918844288368394372) (lf 1080983764853276716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564549) (lf 107757508788287) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 945837291111841812) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 882796791798988838) (lf 155659)) (node (lf 1319057) (lf 981897979403911246) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 918844287226576948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 972888583004946506) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3408215) (lf 7453331383668640809016) (lf 5033271307)) (node (lf 131954281660560) (lf 981863889644453904) (lf 131954281660560) (lf 131954281660560)) (node (lf 43435743043599) (lf 981896874993287244) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323209296) (lf 7453250292487068925960) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 9002983993249698086980) (lf 14161436819)) (node (lf 101717107859607) (lf 12214255660) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 122609103093772) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 990883183660941324) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 113262784528428) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 136353804124246) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1044957720505810986) (lf 6241755165) (lf 6241755165)) (node (lf 2056383) (lf 6936741465019331723284) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3424567) (lf 6936804527508742930474) (lf 1089541)) (node (lf 1324114368627269638) (lf 7600761199080276983824) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1044953874296258696) (lf 981883680853753908) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150666052579048063176) (lf 1044957723190165586) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 909828285167910968) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 136349911810076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465169) (lf 1080981565829988436) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 7748461248061741924360) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990677) (lf 918823944650850332) (lf 1098989367538090058) (lf 12147990677)) (node (lf 106115288719541) (lf 100067638165556) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 1004403881905946644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 101160438923276) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127537679366701088780) (lf 837768497676632116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 864791188308672556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585337443753263136) (lf 1099000916571226162) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 2105537) (lf 7453313349478921994260) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1044928579018293290) (lf 1006706695)) (node (lf 10994736881380184383498) (lf 927820693310373904) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 129206509478091) (lf 981886979388637242) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 828737101985054728) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3539313) (lf 7969876248729490063420) (lf 11745222791)) (node (lf 33538930286613) (lf 8855247889082935050268) (lf 33538930286613) (lf 33538930286613)) (node (lf 102158438002440724053245970) (lf 1004396184519131144) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114419) (lf 8560181037701221892104) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429905047) (lf 12215148598) (lf 9002984000946279481426) (lf 14429905047)) (node (lf 103916399648939) (lf 136351656640566) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398278219) (lf 1004400584578973734) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056411) (lf 990899676335603724) (lf 2056411) (lf 2056411))) (node (node (lf 990895282651873428) (lf 109963646361658) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 927853678659469356) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1004411581171810364) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 7748515297854340235284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 891810588123512882) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 918844284810657808) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140421) (lf 113263120121934) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 7231790284410349322248) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3408255) (lf 9003002003250161090620) (lf 1204243)) (node (lf 134702591025301) (lf 1117002669220626460) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 122605478772748) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 9003001974662858768392) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139145) (lf 14631329882) (lf 14564139145) (lf 14564139145)) (node (lf 35738222026797) (lf 16107765872) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003407855771) (lf 1004421475300212774) (lf 138003407855771) (lf 138003407855771)) (node (lf 2007229) (lf 1044950569250865164) (lf 2007229) (lf 2007229))) (node (node (lf 1826971) (lf 963877535526600768) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 810743596075876398) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1004421477313478724) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 1098959680724140052) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 945847186716491814) (lf 1204357)) (node (lf 1400995) (lf 119859854393428) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 981894682009878580) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1099000918181838922) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3359067) (lf 8560136028093227171896) (lf 13624270987)) (node (lf 32439284441139) (lf 9150548910053085855760) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920480632667160590) (lf 9150548943038434689100) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194345) (lf 6789203534629336137736) (lf 16175194345) (lf 16175194345))) (node (node (lf 46731190509587) (lf 1080971122617221136) (lf 945864778902536262) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 13690830892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 118760074313740) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 972870983906312204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 136350381572140) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 810743593928343596) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 1004406082942500914) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 9002776801278559600660) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 8560118005998136262698) (lf 4630585349)) (node (lf 127005338427527) (lf 9664036880) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829174317131) (lf 8855301946572114755638) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621465800) (lf 1004423677678944344) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1140973575) (lf 3309923) (lf 990893079265935416) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 864776894657429532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418129) (lf 9150566962934502342742) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315699) (lf 9002839845076273135624) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 107212853379100) (lf 9003056054142271029322) (lf 3691175955)) (node (lf 136902151184567) (lf 112162266251316) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 1004411578487455764) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 1044936275599491084) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736230924) (lf 927848737702264884) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 102260219002924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942181) (lf 1004411580903374904) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 8117396136133673811988) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 9003001993354556440618) (lf 4764852231)) (node (lf 1053944579064422562) (lf 6862999522521609830416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478226456770) (lf 109964048367680) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 909801896485683208) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3309941) (lf 8117477222917199183932) (lf 1187857)) (node (lf 4094074901) (lf 837755298235498524) (lf 4094074901) (lf 4094074901)) (node (lf 1089990970954113218) (lf 1004411577682149384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641205941) (lf 8560199052099731406856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416376969) (lf 12886237248) (lf 9003002018643323879512) (lf 12416376969)) (node (lf 138001394393259) (lf 136351925076026) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398212635) (lf 1004406082137194534) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 1044943972181000204) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 927848738104918074) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 1080976068271767596) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 972882535489667132) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 9002893894868871446548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188959098322862084) (lf 3408207) (lf 945853783786258482) (lf 1188959098322862084)) (node (lf 16040452263) (lf 981894679593959440) (lf 16040452263) (lf 16040452263)) (node (lf 12249052440094493458444) (lf 117661166649428) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175194343) (lf 7748299118475156291592) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 878287698908119056) (lf 7969903274725300846660) (lf 3422773267)) (node (lf 1098979476296319124) (lf 927827290783072284) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327672078421) (lf 122606955347980) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 882786895388639244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 972878684649324680) (lf 98966985670700) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 33539064438813) (lf 117661435084876) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675162) (lf 1044957720237375526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 1098997064119549964) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 112163609403468) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 819754093865517108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547845) (lf 1099000917779185732) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 9002956945263654748180) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1098969576328790054) (lf 1204359)) (node (lf 160535408902148) (lf 981902379597906006) (lf 160535408902148) (lf 160535408902148)) (node (lf 128107668906181) (lf 7896125296833490157620) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098150) (lf 120959097602128) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 909820593553129611) (lf 3293533) (lf 7748515317645549535288) (lf 909820593553129611)) (node (lf 11289920815357227335731) (lf 98966515908636) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 999912930287337614) (lf 981897974504915022) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 7748434226463977652232) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 89620667007004) (lf 1098987168514834502) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 14630469676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 127556167467020) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 97861903990796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888187405) (lf 109964250431534) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 837768490630152236) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 122607492530226) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 801722102901522452) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 172037) (lf 3350935) (lf 7969840210036866383914) (lf 172037)) (node (lf 1035927981061849222) (lf 113259361976336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829174300683) (lf 1080963973643927606) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960491) (lf 1099000919121363032) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301723143) (lf 3309929) (lf 9002956965054864048184) (lf 5301723143)) (node (lf 64325255864371) (lf 981870486713892892) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033618231379) (lf 122608834625599) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306045013) (lf 7969840191345168711688) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1237139) (lf 1080971123422527516) (lf 1098993765584617552) (lf 1237139)) (node (lf 16711622837) (lf 119858847760436) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 972882532805312532) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302006923448) (lf 972880879511109644) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 103914654638229) (lf 1080971125033140276) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526433) (lf 105558753935404) (lf 12953526433) (lf 12953526433)) (node (lf 13060808272824844976194) (lf 972882535221231672) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3227907) (lf 7305757411287486660628) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 8117396152626348228658) (lf 10134560903)) (node (lf 4094009387) (lf 7600869285471334072336) (lf 4094009387) (lf 4094009387)) (node (lf 8634058124478159274122) (lf 981890277923520576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175112397) (lf 990866690986311688) (lf 16175112397) (lf 16175112397))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 1044938474622943292) (lf 82209907356971112272592904)) (node (lf 103916265447603) (lf 864776895999770652) (lf 103916265447603) (lf 103916265447603)) (node (lf 8929206034056095482002) (lf 972882532000006152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 990866690986868744) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458901) (lf 13691543628) (lf 12416458901) (lf 12416458901)) (node (lf 138001260044443) (lf 12885590080) (lf 138001260044443) (lf 138001260044443)) (node (lf 12765696388745191309338) (lf 1004411579695415334) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846332093) (lf 990902974870536204) (lf 16846332093) (lf 16846332093))) (node (node (lf 1319067) (lf 1080971125435793466) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 119852807913516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 1099000917242314812) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 9002902902068126203924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3244369) (lf 1098976173398556722) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 918813494458548240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738507) (lf 981902379933450326) (lf 14832738507) (lf 14832738507)) (node (lf 16040943791) (lf 9002677715489687502856) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 878297594512916496) (lf 990899676335702084) (lf 10134659219)) (node (lf 31339772796967) (lf 963856087936303132) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610133) (lf 122607894986764) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440295513) (lf 990873288056143884) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959660571) (lf 107214866432044) (lf 3959660571) (lf 3959660571)) (node (lf 33538661785629) (lf 13825114190) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241869909) (lf 1004406082405629994) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 6789149498030877360148) (lf 2105595) (lf 2105595))) (node (node (lf 4362346525) (lf 112163272949836) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 7527109350565335220276) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274535) (lf 972886383981690950) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 9003001981259928535060) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 828753596270444582) (lf 155653)) (node (lf 1319069) (lf 1117004870861127756) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 7527136372163099492404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257831) (lf 111063492853834) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3342675) (lf 9003001997752602951730) (lf 900799099506311300)) (node (lf 12886327440) (lf 8855364976076177129488) (lf 12886327440) (lf 12886327440)) (node (lf 61028331806791) (lf 7896134317226884448332) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974385) (lf 9002758780282980319240) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 109964250185744) (lf 8560235113882099269700) (lf 14161207443)) (node (lf 101717107957927) (lf 9150566931048665137180) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 108864469516300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077753) (lf 846767993437601804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 112155286855724) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 16107044948) (lf 12953559227) (lf 12953559227)) (node (lf 51133398229021) (lf 122606955659306) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 9002758786880050085908) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 3227955) (lf 7969795174040592597034) (lf 1597579)) (node (lf 56628540203047) (lf 85771570872336) (lf 56628540203047) (lf 56628540203047)) (node (lf 972888033719779464) (lf 8855364995867386429492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905372803301) (lf 972892981051457618) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42334217707533) (lf 3473761) (lf 7748524324844804292664) (lf 42334217707533)) (node (lf 133602945179827) (lf 10469670940) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434573) (lf 8855419053356566134862) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 7305739390291907379208) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 972888576092667978) (lf 10537312403)) (node (lf 66524816023605) (lf 112161863598126) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164759) (lf 1004393986301149204) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238745) (lf 882806686598234124) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51131384569877) (lf 981891932828155950) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 98961684070444) (lf 1564855) (lf 1564855)) (node (lf 1585337443753328720) (lf 1044957721042681906) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 1056833) (lf 6936804515414115024916) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 7969876238833885413418) (lf 13221666949)) (node (lf 58827831894059) (lf 810727101253910544) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233316286277107722) (lf 918844287629230138) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2056427) (lf 666607512983797768) (lf 2056427) (lf 2056427))) (node (node (lf 13892722831) (lf 3457393) (lf 9003002001051137835064) (lf 13892722831)) (node (lf 7852171315) (lf 900818891990007836) (lf 7852171315) (lf 7852171315)) (node (lf 63228026183699) (lf 1004384089891045384) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434528969722038816768052) (lf 9002893888271801679880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 11678277678) (lf 1098999263142838352) (lf 14429642899)) (node (lf 67624059232299) (lf 112162400469046) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885001) (lf 1099000914557960212) (lf 16711885001) (lf 16711885001)) (node (lf 8255135803) (lf 107757508788236) (lf 8255135803) (lf 8255135803))) (node (node (lf 990879889489084564) (lf 981891933365026870) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 117661166649388) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1099000916973879352) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8560136008302017871892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 882803388868755506) (lf 11208417415)) (node (lf 25841409253391) (lf 9150404794865009737744) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688581) (lf 981896882375311436) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 6567707497755597504520) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956873) (lf 3416479) (lf 8117540273311982485564) (lf 9731956873)) (node (lf 134702322573461) (lf 109961632448540) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995625029) (lf 1098983321566609416) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 9002956938666584981512) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458889) (lf 1597524) (lf 12416458889) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 13826064462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 945860936248999974) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105565) (lf 134148203872268) (lf 2105565) (lf 2105565))) (node (node (lf 1269911) (lf 918841539252813888) (lf 1269911) (lf 1269911)) (node (lf 8412634141899923931268) (lf 6715425586424339398702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 958565) (lf 122608700489796) (lf 958565) (lf 958565)) (node (lf 3522833) (lf 972858889278717972) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309861) (lf 7748515307749944885286) (lf 9518817189505810874372)) (node (lf 1581217) (lf 981897981551394894) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 927851486481334324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 1004421477716131914) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033287691) (lf 3424599) (lf 846777890384609336) (lf 5033287691)) (node (lf 131954281660560) (lf 1080943082922999824) (lf 131954281660560) (lf 131954281660560)) (node (lf 12322785372643846045710) (lf 1080976068271833164) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1657395039200673872) (lf 7748398197666958622728) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 7748434236364146507923) (lf 107212048072720) (lf 9003002007648207601732) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 12482723884) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 14965932044) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 846770192460890124) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 119859854393388) (lf 12550627467) (lf 12550627467)) (node (lf 106115557138589) (lf 131956025983066) (lf 106115557138589) (lf 106115557138589)) (node (lf 51132995575837) (lf 1099000916034355242) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 7305676346494193844244) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3506487) (lf 7231952432688632627242) (lf 872488965)) (node (lf 1324114369164140550) (lf 702640712344371216) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1044953874296242312) (lf 1080962874132299828) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1117024664621465828) (lf 1098993770618060882) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 7969903268128231079992) (lf 81000834017446539126980612)) (node (lf 8929061901273753084066) (lf 810733698323677212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434513) (lf 1080983764853276756) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 7969822176946659196936) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 918841536836894748) (lf 8117513259410799607882) (lf 12147925125)) (node (lf 12416639157) (lf 102266661453876) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 1004406080929234964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 945857082320945164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280084) (lf 878304193998700596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 864793387331960876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1585337443484827680) (lf 1004406083345154104) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 17249018097) (lf 828743700665794580) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1098971775352045610) (lf 1543577607)) (node (lf 102816082649227) (lf 79170474704912) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813212455051) (lf 1080966172667183162) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 846751500762972168) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3178869) (lf 8117450201319434911804) (lf 13892706439)) (node (lf 3825639445) (lf 819740899725983772) (lf 3825639445) (lf 3825639445)) (node (lf 102158438020455122562727954) (lf 1004403881100640264) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662517) (lf 9002902895471056437256) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659209) (lf 13087719478) (lf 8560280157574954451026) (lf 10134659209)) (node (lf 103916399648923) (lf 13423296570) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626206978131) (lf 860288695038050342) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056379) (lf 1044942872669356044) (lf 2056379) (lf 2056379))) (node (node (lf 990895282853224596) (lf 109964250529850) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1630403) (lf 112155823800364) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1004413780195098684) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3391821) (lf 9002902918560800620594) (lf 1122313)) (node (lf 11745452175) (lf 927851484065415184) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 963883583377424462) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 7305577260705321746440) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 3506559) (lf 9003056046445689634876) (lf 1812111379)) (node (lf 134702859460757) (lf 918820091528314908) (lf 134702859460757) (lf 134702859460757)) (node (lf 46734814781461) (lf 105014500835340) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 9003056017858387312648) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302433935496) (lf 16107462768) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738222026781) (lf 16644636792) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407790235) (lf 990896932522786854) (lf 138003407790235) (lf 138003407790235)) (node (lf 16443482301) (lf 1098993765584617484) (lf 16443482301) (lf 16443482301))) (node (node (lf 1237135) (lf 981891934036115520) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 981880382318870574) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241477) (lf 1004423676336767044) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 7969939277134040809492) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 972868784883367974) (lf 1335429)) (node (lf 1466531) (lf 131952334995540) (lf 1466531) (lf 1466531)) (node (lf 128107668906183) (lf 1080973873812209716) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860044900) (lf 122609640030288) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476885643) (lf 3391835) (lf 9002857885863061717048) (lf 11476885643)) (node (lf 32439284424723) (lf 9150666003643397701648) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717255) (lf 9150566957436944203852) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 7305712368694143107080) (lf 17248952553) (lf 17248952553))) (node (node (lf 46732801122323) (lf 1116999919636250640) (lf 972886377069412422) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 13825065004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788998) (lf 122610042732556) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775554777) (lf 990885382684229644) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1286173) (lf 136352529055788) (lf 1286173) (lf 1286173)) (node (lf 864795044787683484) (lf 819750793317302316) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 14832738461) (lf 882810542271004722) (lf 14832738461) (lf 14832738461)) (node (lf 1958079) (lf 6789203541226405904404) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 9002839863767970807850) (lf 1409392645)) (node (lf 819750800901554310) (lf 98965710602256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 109963377279030) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621449416) (lf 1044953873624399960) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3154255887) (lf 3342691) (lf 1044936275599687736) (lf 3154255887)) (node (lf 1482805) (lf 109961632120860) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 122605479125012) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 7305757404690416893960) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 963877533110681628) (lf 972892974139195472) (lf 5838659603)) (node (lf 16711622839) (lf 113261777895476) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 1004413777510744084) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 1098979471933243404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186389) (lf 107214463991860) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559225) (lf 1116994970222805036) (lf 12953559225) (lf 12953559225)) (node (lf 876647) (lf 1004413779926663224) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8560117993903508357140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 6936804531906789441586) (lf 4764917767)) (node (lf 1053937981793255562) (lf 7084360451406527102992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 1080973874617516096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974507) (lf 74772159496200) (lf 1974507) (lf 1974507))) (node (node (lf 9346855575561) (lf 3342709) (lf 945859281344397372) (lf 9346855575561)) (node (lf 7852236853) (lf 8043618171436002656284) (lf 7852236853) (lf 7852236853)) (node (lf 981902380672499858) (lf 1004413776705437704) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443547829) (lf 9002920909869565952008) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563860617) (lf 13087801408) (lf 9003056064037875679324) (lf 14563860617)) (node (lf 102816351084699) (lf 13423345728) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626072694859) (lf 882810541465698342) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 1098987168514752524) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 107214866645050) (lf 221207) (lf 221207)) (node (lf 11953940565911115702338) (lf 963883575726948396) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990851) (lf 1004421476776607804) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 891794095449096212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 145136138895364) (lf 3440975) (lf 972875381953134642) (lf 145136138895364)) (node (lf 131403384971431) (lf 1080973871396290576) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493409292) (lf 119860189937748) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175194319) (lf 7969660047360073564168) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570256915) (lf 10939924496) (lf 8117477227315245695044) (lf 5570256915)) (node (lf 1098981675319574676) (lf 7896134290838605381660) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133264076821) (lf 105015306240012) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 81369229328396) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429704) (lf 98960543219756) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738221977645) (lf 119860458373196) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029609626) (lf 1098983323579875366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 1044956066809085964) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 113263121031246) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 8855256909476329340980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 8117540251321749930004) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 9002956955159259398182) (lf 1335431)) (node (lf 160535408967684) (lf 1080981571400237142) (lf 160535408967684) (lf 160535408967684)) (node (lf 119310502109321) (lf 8855355988668131672116) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098148) (lf 122610311200848) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 15944059559947) (lf 3318163) (lf 7969876246530466807864) (lf 15944059559947)) (node (lf 11289920813158069854226) (lf 102265050841116) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1071978770998050958) (lf 1080977167783460942) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 8117369107938839773192) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156114) (lf 810737553593761820) (lf 8117513257211776352326) (lf 10182981059645553156114)) (node (lf 1515577) (lf 16107044908) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 127558314950668) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775325369) (lf 972875381952888844) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477261) (lf 918841538044854318) (lf 33537319477261) (lf 33537319477261)) (node (lf 516151) (lf 864790088797028396) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 1004418177570586674) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 7748434233061047418900) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 8117414162626811232298) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 9664364560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607051) (lf 9150666024534118629430) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255266891) (lf 1044957723861254236) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301985295) (lf 3342697) (lf 8117540271112959230008) (lf 5301985295)) (node (lf 4094074931) (lf 1116978477548273692) (lf 4094074931) (lf 4094074931)) (node (lf 63227757764691) (lf 122609103093823) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528305913909) (lf 8117414143935113560072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237127) (lf 1116999920441557020) (lf 990910671452045392) (lf 1237127)) (node (lf 16711688377) (lf 131953475846196) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248486510676) (lf 1004421474092253204) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854496202495295672) (lf 990895278289027084) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506840682645) (lf 878307492667850806) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559289) (lf 1116998268757737516) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1004421476508172344) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 7453331363877431509012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 9002839868166017318962) (lf 11208302727)) (node (lf 3020251149) (lf 810727103401459728) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 1080969471202066496) (lf 1679437) (lf 1679437)) (node (lf 1974477) (lf 1044909887320064008) (lf 1974477) (lf 1974477))) (node (node (lf 10035389073414974177288) (lf 3506553) (lf 1098981670956695612) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 8043645193033766928412) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076883) (lf 1004421473286946824) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 1044909887320621064) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942549) (lf 13691805772) (lf 14563942549) (lf 14563942549)) (node (lf 7010609527555859234970) (lf 119859653066816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439179) (lf 909832139229970470) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056413) (lf 115454224498700) (lf 2056413) (lf 2056413))) (node (node (lf 1319063) (lf 1116999922454822970) (lf 1319063) (lf 1319063)) (node (lf 97926681115943859833552900) (lf 131948912214060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 1004411581708681284) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 7748542319452104507412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13490004103) (lf 3162451) (lf 7969939293626715226162) (lf 13490004103)) (node (lf 12953444497) (lf 8855355968876922372112) (lf 12953444497) (lf 12953444497)) (node (lf 14832738501) (lf 1080981571735781462) (lf 14832738501) (lf 14832738501)) (node (lf 16040911055) (lf 6789149491433807593480) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 878300893047848976) (lf 1044942872669454404) (lf 10403094675)) (node (lf 30239992635415) (lf 981870486714220572) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045637) (lf 105015977410572) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 1044916484389896204) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107144219) (lf 107215269134380) (lf 6107144219) (lf 6107144219)) (node (lf 11658630518499585720364) (lf 131955220676686) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6241869901) (lf 882810541734133802) (lf 6241869901) (lf 6241869901)) (node (lf 2105591) (lf 6936723450620822208532) (lf 2105591) (lf 2105591))) (node (node (lf 270365) (lf 963882483530252364) (lf 270365) (lf 270365)) (node (lf 127008023060679) (lf 7600896326860307644468) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1004421477447696454) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 9003056024455457079316) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 7969822193439333613606) (lf 548869)) (node (lf 10805813393) (lf 113262784577614) (lf 10805813393) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 864790090139303988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 122609103142986) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3424597) (lf 9003056040948131495986) (lf 1138699)) (node (lf 16107700398) (lf 9150512881256066826256) (lf 16107700398) (lf 16107700398)) (node (lf 44535523106831) (lf 9150512914241415659596) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657386792662138960) (lf 6567806576947399835656) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013756563) (lf 918823943845543952) (lf 9002956971651933814852) (lf 12013756563)) (node (lf 101717107957911) (lf 11677319212) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 122608834625548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305946681) (lf 91264834125836) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 112163272884268) (lf 14698127515) (lf 14698127515)) (node (lf 103916399665309) (lf 16643981396) (lf 103916399665309) (lf 103916399665309)) (node (lf 6241820749) (lf 972882534281707562) (lf 6241820749) (lf 6241820749)) (node (lf 2056431) (lf 6567806583544469602324) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3277107) (lf 8117369126630537445418) (lf 1597587)) (node (lf 56628540137479) (lf 6641530507245635469328) (lf 56628540137479) (lf 56628540137479)) (node (lf 1044945627757707400) (lf 9150512901047276126260) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 1004421478253002834) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42334217805837) (lf 3490145) (lf 7969885253729721565240) (lf 42334217805837)) (node (lf 102816485367955) (lf 119857237147676) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523155985) (lf 9150666037728258162766) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 7453313342881852227592) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147925139) (lf 878307490923020316) (lf 990902974870585418) (lf 12147925139)) (node (lf 1405189058262908980) (lf 113261375242286) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804116066455) (lf 1004396185324437524) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 891813885987192844) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569869) (lf 1080971124630487086) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 981883680853491756) (lf 1564847) (lf 1564847)) (node (lf 1585317652275527712) (lf 1098976173398417458) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 2105593) (lf 7231952420594004721684) (lf 2105593) (lf 2105593)))) (node (node (node (lf 107762072748165) (lf 3522881) (lf 972870983906623530) (lf 107762072748165)) (node (lf 10994520702001000833034) (lf 109960826814480) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 99740291233317385788735498) (lf 109963645714490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925323) (lf 765686706262343688) (lf 1925323) (lf 1925323))) (node (node (lf 11745222795) (lf 3482023) (lf 7453367414664683094076) (lf 11745222795)) (node (lf 64324987412501) (lf 810733700471226396) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438020456222141603906) (lf 860278797419986952) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724904574675183108148) (lf 7748524298456525225992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159239) (lf 12080930868) (lf 1099005860212703312) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 119858981978166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354006221000) (lf 860280998456541222) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056435) (lf 945863679390810124) (lf 2056435) (lf 2056435))) (node (node (lf 8117414157133615939732) (lf 1080971125167358006) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 131954818023468) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 882810542942093372) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 9002857866071852417044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 7969876243231931924530) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 900825488254566416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 1080976074177642572) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 6789068426640514777096) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715081) (lf 3359103) (lf 8560262131081817030716) (lf 10805715081)) (node (lf 103916265447573) (lf 981894680399265820) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045651) (lf 1099000913752653832) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 9002983960264349253640) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942537) (lf 14362894422) (lf 14563942537) (lf 14563942537)) (node (lf 1548349) (lf 1638484) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 1004418176765280294) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105533) (lf 972892974139195404) (lf 2105533) (lf 2105533))) (node (node (lf 1269903) (lf 927848738507571264) (lf 1269903) (lf 1269903)) (node (lf 1026930679425286276) (lf 7084360467899201519662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827461) (lf 945863686705791044) (lf 827461) (lf 827461)) (node (lf 3424531) (lf 990873288056635412) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 9002893904764476096550) (lf 1106053)) (node (lf 12953329809) (lf 1080977173353726030) (lf 12953329809) (lf 12953329809)) (node (lf 119310502125765) (lf 109963243061300) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 1004423676739420234) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3490135) (lf 7969840217733447778360) (lf 5033517067)) (node (lf 16107700368) (lf 1116971880478834704) (lf 16107700368) (lf 16107700368)) (node (lf 12322920481182758551566) (lf 1117004865827668044) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194345) (lf 8117333079141820743688) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 963877532305375248) (lf 9003056050843736145988) (lf 1220629)) (node (lf 135801968418983) (lf 12885426220) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 115461539381260) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 882798990016725004) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 131952334995500) (lf 14698111115) (lf 14698111115)) (node (lf 12953559221) (lf 136354072559706) (lf 12953559221) (lf 12953559221)) (node (lf 12839352759550854397980) (lf 860288695843356722) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2023647) (lf 7748398204264028389396) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 828755795293700138) (lf 1409359877)) (node (lf 100617059360903) (lf 8043483056850111528976) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 837769591886659638) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1099000918718709842) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 945857082321141816) (lf 81000834017453136196747268)) (node (lf 8929043885775664726162) (lf 819740897712635932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965261) (lf 1117012562409111636) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 8117396129536604045320) (lf 16577880243) (lf 16577880243))) (node (node (lf 810733704834072708) (lf 927831143905607708) (lf 8560235117180634153034) (lf 810733704834072708)) (node (lf 136901614297269) (lf 105565196386356) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061472918) (lf 882810540257738772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 972878680487821324) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736280076) (lf 878307492533633076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 109963645501484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 882810542673657912) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 7748461254658811691028) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 8117513241818613563434) (lf 2617319431)) (node (lf 129205167055019) (lf 1080943082922672144) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 918844288031883328) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 882780298318807048) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3195253) (lf 9002893916859104002108) (lf 13892968591)) (node (lf 7852204085) (lf 7084387479601361141788) (lf 7852204085) (lf 7852204085)) (node (lf 133605361377491) (lf 1004406080123928584) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 7748542312855034740744) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416376981) (lf 12483584058) (lf 9003002015344788996178) (lf 12416376981)) (node (lf 138001394393267) (lf 112162668904506) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278171) (lf 1004403883113906214) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 1098986069003108364) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 918841538850160698) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 963882476215304236) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 122608163618876) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 8117450179329202356244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188959098322862084) (lf 3457357) (lf 7969903264829696196658) (lf 1188959098322862084)) (node (lf 16040452267) (lf 109960827142160) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140365) (lf 981897981886939214) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 7453151213295266594824) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 3539327) (lf 891820483728162884) (lf 3422724115)) (node (lf 846777897163571348) (lf 8043699236229295472668) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 64327135158293) (lf 122606686879756) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 828743699054886924) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490509791368) (lf 16644333688) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 33539064504365) (lf 113263388508236) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 1004423674323501094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1810621) (lf 990910671452045324) (lf 1810621) (lf 1810621))) (node (node (lf 1564823) (lf 1080971125838446656) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 6863008549512073887796) (lf 47834057990151) (lf 47834057990151)) (node (lf 2007269) (lf 1044957722250641476) (lf 2007269) (lf 2007269)) (node (lf 3326229) (lf 8117513229723985657876) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 990883183661285414) (lf 1597573)) (node (lf 160532187676676) (lf 131954482479188) (lf 160532187676676) (lf 160532187676676)) (node (lf 119310502125705) (lf 7600977391653600460852) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551800420) (lf 118760074313808) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624369291) (lf 3473755) (lf 7453367412465659838520) (lf 13624369291)) (node (lf 63225878470707) (lf 10469343260) (lf 63225878470707) (lf 63225878470707)) (node (lf 113813078204559) (lf 9150666036628746534988) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974505) (lf 7453286321284087955464) (lf 1974505) (lf 1974505))) (node (node (lf 46732801187861) (lf 10940022812) (lf 990900775847329862) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 688172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788950) (lf 120959097602060) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775554745) (lf 1044928579017981964) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944730714125) (lf 878301994572759086) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 864786790262095916) (lf 1564735) (lf 1564735)) (node (lf 121510666272924) (lf 1004410480989077554) (lf 121510666272924) (lf 121510666272924)) (node (lf 1827007) (lf 6936777493816350752788) (lf 1827007) (lf 1827007)))) (node (node (node (lf 106501) (lf 3506491) (lf 7453331375972059414570) (lf 106501)) (node (lf 1035927981531652258) (lf 13422952464) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50032947060747) (lf 1117002670965456950) (lf 50032947060747) (lf 50032947060747)) (node (lf 1925227) (lf 1044957723592818776) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3178857) (lf 1098979471933440056) (lf 5301739535)) (node (lf 3825639475) (lf 918820090991181852) (lf 3825639475) (lf 3825639475)) (node (lf 12396716465226540220432) (lf 122606687084582) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9224480056519836713138) (lf 7453331357280361742344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659591) (lf 981891931620196380) (lf 990907372917112912) (lf 5838659591)) (node (lf 12953526453) (lf 12080283700) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882133) (lf 122605479264276) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 882808885621522444) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230805) (lf 963877534721294388) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559201) (lf 109964048203820) (lf 12953559201) (lf 12953559201)) (node (lf 942183) (lf 122607895183416) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 9002839851673342902292) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 828760193340211250) (lf 4765048839)) (node (lf 1053944578863022218) (lf 900818891184701456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 1117002671636545600) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925325) (lf 945830694041518088) (lf 1925325) (lf 1925325))) (node (node (lf 18143082815497) (lf 3252619) (lf 972880879511273532) (lf 18143082815497)) (node (lf 64325524299797) (lf 9150422815860589019164) (lf 64325524299797) (lf 64325524299797)) (node (lf 1089988771729391762) (lf 945860934235734024) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 945830694042075144) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14564139159) (lf 1638563) (lf 14564139159) (lf 14564139159)) (node (lf 138001260109995) (lf 112163071557696) (lf 138001260109995) (lf 138001260109995)) (node (lf 12765561280206010400794) (lf 1004410480183771174) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846119099) (lf 111056043720716) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 963877535123947578) (lf 221199) (lf 221199)) (node (lf 11953868503918561476612) (lf 1080977167783411756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990819) (lf 1004423675799896124) (lf 1990819) (lf 1990819)) (node (lf 3260685) (lf 7748524305053594992660) (lf 3260685) (lf 3260685)))) (node (node (node (lf 145136608681988) (lf 3457359) (lf 990889780731052082) (lf 145136608681988)) (node (lf 131403384971407) (lf 1117002668415320080) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793849541) (lf 131954818023508) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 8117233999950018412552) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 13087408144) (lf 945863679390908484) (lf 5570453523)) (node (lf 1098981675520925844) (lf 8043708243428550230044) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327403610181) (lf 122607492284428) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393833) (lf 945837291111350284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 972878685320413320) (lf 107214463729708) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738221977629) (lf 131955086458956) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 1098999263142838284) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 119860190797914) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 7084387492795500675124) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 122608834707526) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 9002983966861419020308) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 6789203553321033809962) (lf 1597575)) (node (lf 1315106070263595012) (lf 1080983770423492698) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 128106595131529) (lf 927840484922605620) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 127550328799295) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740152582149) (lf 3375457) (lf 8117450199120411656248) (lf 24740152582149)) (node (lf 11289920815357093109778) (lf 13423050780) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1071978770998018190) (lf 1117005965339295822) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 9002812823478508863496) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645083369476) (lf 878300893853155356) (lf 8560235114981610897478) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 16643981356) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 134153237331980) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283625) (lf 990889780730806284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521677) (lf 927848737299611694) (lf 51129505521677) (lf 51129505521677)) (node (lf 516143) (lf 109963242799148) (lf 516143) (lf 516143)) (node (lf 6241853521) (lf 972882534818578482) (lf 6241853521) (lf 6241853521)) (node (lf 8658034753) (lf 7969795161945964691476) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 565253) (lf 3408193) (lf 8560136020396645777450) (lf 565253)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918146) (lf 900825491073138746) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255266859) (lf 1099000919389798492) (lf 8255266859) (lf 8255266859))) (node (node (lf 9731956875) (lf 3285391) (lf 8560262128882793775160) (lf 9731956875)) (node (lf 33538661834773) (lf 6715425576528734748700) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834460741651) (lf 122609640030271) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724918087124272316500) (lf 9002857859474782650376) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1499287) (lf 1335340) (lf 1044953867785797712) (lf 1499287)) (node (lf 1116998273120780468) (lf 136351522422836) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762043081) (lf 1004423673115541524) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 1044938474622779404) (lf 2056315) (lf 2056315))) (node (node (lf 121508719763613) (lf 918841538581725238) (lf 121508719763613) (lf 121508719763613)) (node (lf 9445602264933595545760) (lf 112163608428588) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925349) (lf 1044940129259290680) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 846758099175309332) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 846774591849726002) (lf 13355786375)) (node (lf 33538124898317) (lf 8043591143241168617488) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921925) (lf 9150666030031676768320) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876173) (lf 1098953083653816328) (lf 1876173) (lf 1876173))) (node (node (lf 10035389081661512728588) (lf 3539321) (lf 7969939299124273365052) (lf 10035389081661512728588)) (node (lf 134702591025331) (lf 9150449837458353291292) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972369477) (lf 990866690986729480) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 1098953083654373384) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416360585) (lf 13825761358) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029098) (lf 131954281152576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139091) (lf 1004413778718703654) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056381) (lf 118753162035212) (lf 2056381) (lf 2056381))) (node (node (lf 1319055) (lf 109964049014848) (lf 1319055) (lf 1319055)) (node (lf 112713432342661) (lf 136347495596076) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 909834889686761540) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 8560199058696801173524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9731907717) (lf 3227987) (lf 9002956961756329164850) (lf 9731907717)) (node (lf 16174817455) (lf 927820693713305616) (lf 16174817455) (lf 16174817455)) (node (lf 120960038027460) (lf 1117010368754810966) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911023) (lf 747672310303211528) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 878301992559493136) (lf 1098986069003206724) (lf 12013707411)) (node (lf 65424633258023) (lf 1080949679992766492) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995510293) (lf 122608163454988) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 1098959680723648524) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 13423108140) (lf 6107389979) (lf 6107389979)) (node (lf 11658617006051033448476) (lf 136353267253326) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241869853) (lf 1004410480452206634) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 7231871355800711905300) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 981896882039767116) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 837768492375031860) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1004423676470984774) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 6936741474914936373286) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 7969840207837843128358) (lf 155655)) (node (lf 12953329821) (lf 963883583041880142) (lf 12953329821) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 8855301945472603127860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1004418179181199434) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3490133) (lf 7305757431078695960632) (lf 2885787659)) (node (lf 16107552912) (lf 963849490866536464) (lf 16107552912) (lf 16107552912)) (node (lf 61028197556295) (lf 963882476215369804) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723024) (lf 7305676339897124077576) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14161240211) (lf 918841536031588368) (lf 8117540277710028996676) (lf 14161240211)) (node (lf 135802102669491) (lf 12080021548) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 111063492804620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926621024345) (lf 972868784883023884) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12550627475) (lf 113260637044780) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 131955757547606) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1004423674591936554) (lf 6241820701) (lf 6241820701)) (node (lf 2056415) (lf 6789167512429386874900) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 9002812842170206535722) (lf 7158066364012550996100)) (node (lf 1324114369164197927) (lf 900805697044971536) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8560262138234951729288) (lf 963869282075836468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 1004423677276291154) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 9002902921859335503928) (lf 80999653353768227677749252)) (node (lf 133603213615283) (lf 131951865233436) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965263) (lf 981902372551442516) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 828737103596027912) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 109964250284060) (lf 1044946171204337738) (lf 10537312389)) (node (lf 1405189058732695604) (lf 136351119769646) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9076798002144061571270) (lf 1004400583371014164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 909828284765110284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85835946946058649289785356) (lf 1116999921649516590) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 1080962874132037676) (lf 1581121) (lf 1581121)) (node (lf 1585337443753328672) (lf 1098983324385181746) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105585) (lf 7305739396888977145876) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1105927) (lf 3547567) (lf 990885382684540970) (lf 1105927)) (node (lf 10994736874783114616842) (lf 918813493921415184) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410416455883) (lf 918836584202731578) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925291) (lf 801715503818178568) (lf 1925291) (lf 1925291))) (node (node (lf 13892706443) (lf 3506545) (lf 882808886426894396) (lf 13892706443)) (node (lf 4094107701) (lf 8043591149838238384156) (lf 4094107701) (lf 4094107701)) (node (lf 102157552558725185994768402) (lf 1004393985495842824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087123332661300) (lf 8117459179931387346952) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 14429642887) (lf 13087703092) (lf 8117540285406610391122) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 131953610063926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 860285396503117862) (lf 1794139) (lf 1794139)) (node (lf 2056427) (lf 972885277557686284) (lf 2056427) (lf 2056427))) (node (node (lf 990895282853224602) (lf 878307492936286266) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 680003) (lf 136352864600108) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1004410481660166204) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 882786896194338836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 9150449830861283524624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 1117004871196672076) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 6936642379230459625480) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970662170760) (lf 3383707) (lf 9002983988851651575868) (lf 87970662170760)) (node (lf 134702859493557) (lf 1080973872201596956) (lf 134702859493557) (lf 134702859493557)) (node (lf 51132995624981) (lf 105013292728332) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 8560280116893024223240) (lf 16577880279) (lf 16577880279))) (node (node (lf 14564139169) (lf 14631067738) (lf 14564139169) (lf 14564139169)) (node (lf 35738222026805) (lf 14631370842) (lf 35738222026805) (lf 35738222026805)) (node (lf 120410684874907) (lf 972882534013272102) (lf 120410684874907) (lf 120410684874907)) (node (lf 2007261) (lf 990907372917112844) (lf 2007261) (lf 2007261))) (node (node (lf 1564827) (lf 107215269298240) (lf 1564827) (lf 1564827)) (node (lf 1026932878448541828) (lf 7527082325669036064814) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908965) (lf 1004418178778546244) (lf 1908965) (lf 1908965)) (node (lf 3178773) (lf 1044916484390387732) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 891803991053746214) (lf 1138821)) (node (lf 1368227) (lf 1117005970372755534) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 963880283500363828) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1044957722653294666) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3277145) (lf 8117414170323392626744) (lf 11476787339)) (node (lf 1466419) (lf 8855401004873196158992) (lf 1466419) (lf 1466419)) (node (lf 12322920481182758518798) (lf 8855401037858544992332) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1974511) (lf 9002776794681489833992) (lf 1974511) (lf 1974511))) (node (node (lf 29139004465171) (lf 981891930814890000) (lf 909835981749305414) (lf 29139004465171)) (node (lf 135801968320663) (lf 1638444) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 122609640030220) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 93463857414156) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 131954482479148) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 136355548954736) (lf 12953559197) (lf 12953559197)) (node (lf 14832853197) (lf 1004403883919212594) (lf 14832853197) (lf 14832853197)) (node (lf 2023615) (lf 8560054943508725055508) (lf 2023615) (lf 2023615)))) (node (node (node (lf 73733) (lf 3277113) (lf 7969822195638356869162) (lf 73733)) (node (lf 127005875364007) (lf 8855139796094808195088) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 900825490804703286) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129425608) (lf 990910678095855704) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1171471) (lf 3260771) (lf 972878680488017976) (lf 1171471)) (node (lf 8929061900174174208146) (lf 837755296490553372) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448785) (lf 1117024657037197396) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 8560117987306438590472) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 927848736091652124) (lf 8117540281008563880010) (lf 1237015)) (node (lf 12953526455) (lf 13423247412) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1004410478975811604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 990893079265738764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127663780156267462668) (lf 918841538447507508) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 918836583665713196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 1004410481391730744) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 7969822183543728963604) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 8560280135584721895466) (lf 4764803079)) (node (lf 837765199679471754) (lf 6715425569931664982032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410282221707) (lf 927851487286640704) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 891787497707765768) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 891816085681651772) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 900822190524940316) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410953375891) (lf 1004410478170505224) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114357) (lf 8117477194329896861704) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563860629) (lf 13087752250) (lf 9003056058540317540434) (lf 14563860629)) (node (lf 103916399583387) (lf 131953878499386) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626206978123) (lf 860290894061338662) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 108857020432396) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 927843788759089210) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 981896874993221676) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1004418178241675324) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8560172037099036901396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188959098322862084) (lf 3359055) (lf 9002920932959310135346) (lf 1188959098322862084)) (node (lf 11745419407) (lf 963880281084444688) (lf 11745419407) (lf 11745419407)) (node (lf 51132458639373) (lf 1080977173689270350) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 666607517010395144) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 734172510832263184) (lf 909834882237677636) (lf 5570207763)) (node (lf 1098981675520925874) (lf 9150503880653881835548) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133264076869) (lf 105014769303564) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 846758097832804364) (lf 16577650871) (lf 16577650871))) (node (node (lf 972878685320429716) (lf 16644595832) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 33539064504349) (lf 13690896460) (lf 33539064504349) (lf 33539064504349)) (node (lf 8191345281055680184474) (lf 1044940128051331110) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058959936684220) (lf 1044953867785797644) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1826967) (lf 1116999922857476160) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 7084369478396991160372) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876165) (lf 1098986074036666436) (lf 1876165) (lf 1876165)) (node (lf 3375389) (lf 8560235087493820203028) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1044926379995037734) (lf 1138823)) (node (lf 160535408967724) (lf 136352529055828) (lf 160535408967724) (lf 160535408967724)) (node (lf 128106595147913) (lf 918833285667848244) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598311524) (lf 122610042732624) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13624500363) (lf 3490139) (lf 882806687403638840) (lf 13624500363)) (node (lf 11289668611578937106450) (lf 95667980976156) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1071978770998051014) (lf 963883575726997582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105585) (lf 801715505831755784) (lf 2105585) (lf 2105585))) (node (node (lf 10182836931262867980292) (lf 13087506460) (lf 1044943972181082182) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 14362001452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713690646) (lf 122610311200780) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775456473) (lf 828760191729549324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237069837) (lf 878307492130979886) (lf 51129237069837) (lf 51129237069837)) (node (lf 532543) (lf 819754091852234796) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 1004411580500721714) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 7231925398996240449556) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 846770193803214890) (lf 4630618117)) (node (lf 1035923583015338118) (lf 112159850332176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 927841584434233398) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 1098997069152944216) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301723147) (lf 3211625) (lf 7969939296925250109496) (lf 5301723147)) (node (lf 31339638579221) (lf 85767544471580) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 122607492390962) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7748479262460251439112) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 1044950569250865232) (lf 5838921751)) (node (lf 136902151184565) (lf 117659824472116) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901719) (lf 1004418175557320724) (lf 8120901719) (lf 8120901719)) (node (lf 9187586568371679461560) (lf 103359462211596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 121508719730843) (lf 981891933230809140) (lf 121508719730843) (lf 121508719730843)) (node (lf 17248559293) (lf 918839882200645676) (lf 17248559293) (lf 17248559293)) (node (lf 942187) (lf 1004418177973239864) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 7231970434992514236436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 7969822200036403380274) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 7527082309176361648144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 918839882737614912) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974501) (lf 972852292208394248) (lf 1974501) (lf 1974501))) (node (node (lf 44531361882121) (lf 3424633) (lf 990895278289190972) (lf 44531361882121)) (node (lf 7852171285) (lf 900825489059872796) (lf 7852171285) (lf 7852171285)) (node (lf 1089990970752647314) (lf 1004418174752014344) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 972852292208951304) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 1638595) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109979) (lf 113262583201856) (lf 138001260109979) (lf 138001260109979)) (node (lf 12765696388745191374874) (lf 891817740720455718) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056437) (lf 972888576092618764) (lf 2056437) (lf 2056437))) (node (node (lf 10551816850932691550222) (lf 981891933633462330) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11953940561512599404548) (lf 117653516222508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 1044957721713770556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 8560181044298291658772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9731907719) (lf 3490127) (lf 1044932977064804402) (lf 9731907719)) (node (lf 131403384938639) (lf 7600977371862391160848) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 136352864600148) (lf 13758980293) (lf 13758980293)) (node (lf 16040943823) (lf 8559955857719852957704) (lf 16040943823) (lf 16040943823))) (node (node (lf 82814444134824463330082835) (lf 107212047745040) (lf 972885277557784644) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 8855364982673246896156) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 105015708942348) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440393785) (lf 972858889278226444) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269787) (lf 102265520603180) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 136353133035596) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810525) (lf 1004403883382341674) (lf 1810525) (lf 1810525)) (node (lf 14093889000144529899582) (lf 1099005860212703244) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 2214830097) (lf 927853686511222860) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 900822192135553076) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274567) (lf 1004418178912763974) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 8560280123490093989908) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 6936777505910978658346) (lf 1204363)) (node (lf 1368103) (lf 1117012567442522202) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 7896134304032744914996) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 127558314950736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957921293) (lf 3408225) (lf 9002893914660080746552) (lf 24740957921293)) (node (lf 11289920815357227327506) (lf 112160655638556) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 8781650092016033906830) (lf 8855401038958056620110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 6936804508817045258248) (lf 8255332435) (lf 8255332435))) (node (node (lf 83418980840616371454885892) (lf 837759151358033948) (lf 8560280150977884684358) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415303) (lf 134155384815628) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 1098976173398310924) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 33537050976269) (lf 107214061338670) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 918833285130780716) (lf 1581247) (lf 1581247)) (node (lf 8657805393) (lf 1004421476105519154) (lf 8657805393) (lf 8657805393)) (node (lf 1056881) (lf 8560090972305744085012) (lf 1056881) (lf 1056881)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 9002857878166480322602) (lf 10000343173)) (node (lf 32438747504683) (lf 131951059927056) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 864793388674187322) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 1099005865245966440) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3375473) (lf 9002983986652628320312) (lf 9731956871)) (node (lf 64325524299827) (lf 6862999529118679597084) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 122604673400840) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316468) (lf 882780299124572168) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1761431) (lf 548908) (lf 1098997064119550032) (lf 1761431)) (node (lf 1531963) (lf 105565330604086) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1044957719029415956) (lf 14564384969) (lf 14564384969)) (node (lf 8255332443) (lf 1098981670956531724) (lf 8255332443) (lf 8255332443))) (node (node (lf 121508719730837) (lf 927848737836482614) (lf 121508719730837) (lf 121508719730837)) (node (lf 1597507) (lf 113263120072748) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1044957721445335096) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 7969840197942238478356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 7969840214434912895026) (lf 11208351879)) (node (lf 4094009357) (lf 8855247882485865283600) (lf 4094009357) (lf 4094009357)) (node (lf 51132727140427) (lf 927853686846767180) (lf 51132727140427) (lf 51132727140427)) (node (lf 131957100675276) (lf 6124985639985762959368) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10035389081661512728584) (lf 3187075) (lf 8117513251714218213436) (lf 10035389081661512728584)) (node (lf 103915996995733) (lf 918844285615964188) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327403610195) (lf 1004423672310235144) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 8117513223126915891208) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563844233) (lf 13826023502) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029082) (lf 136352327729216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 105014501179430) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105589) (lf 120952453726220) (lf 2105589) (lf 2105589))) (node (node (lf 1564833) (lf 109964250579008) (lf 1564833) (lf 1564833)) (node (lf 1026932878649893058) (lf 1117010363385823276) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 860261) (lf 1004413780731969604) (lf 860261) (lf 860261)) (node (lf 3457297) (lf 9002920916466635718676) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13490004101) (lf 3277139) (lf 8117540267814424346674) (lf 13490004101)) (node (lf 16174669969) (lf 7896134284241535614992) (lf 16174669969) (lf 16174669969)) (node (lf 1695823) (lf 1117024662405972080) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 7748380183268449107976) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 878304191582781456) (lf 7969939303522319876164) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1116978477548601372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045589) (lf 107764957872140) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122617) (lf 765703198936973324) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537361555) (lf 13423370284) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187765) (lf 14362001492) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294605) (lf 1004411579963850794) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105567) (lf 747678907372978196) (lf 2105567) (lf 2105567))) (node (node (lf 270353) (lf 1080976071694614604) (lf 270353) (lf 270353)) (node (lf 127007083520135) (lf 8043618184630142189620) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 1044957722384859206) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 801731998506172454) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p36266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492609f852aa48f07640f1816ca48b0234124484f9136213a921c1d903c605ca920c0ef00720b5c27691bd247f46d408e47eb91361faa8eac3c108de06848e091d5247b21443f6c8390fd948ee91d84ff09ce3b8a91dcedf09da3ba28bdc60d22f548e608a81aaa46f179c30191fea46b1e243c2823104f148ce29c85a6a46319a43e2522f8cd20e740598264a45b19a4343522b8f3e12cc2d45229902e200a913d1ff0f4a1e5a912c3cb0b361664205472b8e321cac3cb522384f202440668454a4430234123481f91be207a90fc20902eb030c073417182e2076c0ba521d8212136217fc39b05fd486e01883d7243301bc90bc7bf109547b61cb91eca42b00c41eb521387960184066840a846f083c0338271046d484625984a714ed483e41d920d91ce206a905c1df03e2039a904c5a90352481e44f87f191c61fc2902c20b240704fc0b95201a33a21ba8ffc7470e8a175a8fec20f046d45ee107917aa3f717a4392862aa3f3075406e51f782f6156224dc59b019a126a8fac5e70c8a197a8f9c20123da47c62d491ef9086229645388a4a3db08041d851eb827a082c1978172a3d30e843a991e78cde1e5a8f2c59707421d543cb51e380860f8a8f0c6b302120ab20e5c6a30bae1b8436a41c9839207640e551d5858a1404076811ea3a7177c10d51d18bf601541f951cb8412039a8e4c0930b9617242e28257030e009a8dcc21910a701c43e4c8050f7f23843e445d98bb2472a3d9c04f00e517662f787b31d5600bc2f690bf0bb2170c2df909b23921ecc755909b005e214c85583c50bb2202c3df884f23a20f5a39dc74b0f2d1cde39d877b0e6d214e42983c123a9214e8ea88530bda42fc8dc884f0f7e202c2f690bf0bb2170c2df91c984360acc16b82d305863cb47d7908d20ae471407e82af069240ba8dcc5d90b8216f41eb83d908b613ec27491d308ad214e3d98eab0bda42fc2ec801f1e5a00ac2f7909b0782478442983d92372472485d51e18f663aac796802b012e40bc12d85d923bf213c3df91d9901608628e8c45d215d46e62378f2c8f673cb43d985ef2372426a8e4c5c10b7e13a48e451cd9e5a46e623590ae8f673cb42ec85ed217e1ecc2f7909b10a6213c3df880b23a2007c2e185bf237240bc10c821b04be0acc161908d239a415a8dcc84f0f7e202c2f791c52135214e1e083d7006e3cb23d9c5ed217e214c8dc87b323a946e62e185c105ae0b0c7d79057007e03f401347b3a3b2116c2f690bf0b8216f48ef88030f6621ec8f0803f1e5a3ebc232846f0a0242ac85d91b908ad47868ef880b0f7e213c01e83c110a617b485f85d90b86170401391e11f5e14041ec51e190161efc42783c10bda42fc2ec80ff216e13a41ec51df807a176410d51d9807a0f042f690bf0bb2476401f8faf05ae47048edc84f0f7e202c10d51d9807a214c2f690bf0bb2170c2e0802723b2213c3df880b04360b5c16191db1f5d477616982590439476e07e9056a3b30f048e083db1f5e13a407f90b690a7214c8e8c03d23a9214e42991d0a3af09840688683050d474602c8057003217b485f85d90b8616fc6dc8dbb04360acc16b82d305863ebc8469057055e0d2c8e848538032011c02e90a510a647562f7909a90a7202c3df884f10061ecc42985f7078617b485f85d90b8216fc1f983d90a1213a426a90b6a3a742ec2ad90b68f771eec46786c4a3a3055c0fa51cf8dde052418a51cd86920aba8e5c5e72179472685b855b09ad217e42f88df1091471e00b800f0105471601b825b0bca08628e1c157029607d28e0c5e1007614041ed46938d261a343cb51bf89da03bc08f51bd8bc60b5c10e51bb83f6075c2d387f911ce22728dcc5470ab642dc1e3869b01de132a8dbc11f236b20243f4c8bd0fd146ce388871d0f2d46c63a48570a35f1c5c3948796a3570f348d551ad82b205340fa51ab8ca2025c22a51a9879210641f251a78ea60d728cbc003234503e607d80f903e900162fb91970009126e33f849aa34b166c33f849e87c30f241f0516b84260b8c8b551a38d3a0a6a8d0c13d065605aa40ac59b09351f0e3e1881490b7226c42d519f8eee1a24472919d91ce22fa8cdc8df10bd0f9e1e483e6a3331ecc429486d918a21b28c5c3c92315205e46f8816a32f216c30b87bf1171465609f81f490ff1eec43f4005800a00048c9c5f707e1464623d83e6916f185c3dbc7b7116d20963dd882490ab1edc42a487d90c2235443e518f87920f92408c81111c220828c6c8e11021462e2f883e690cb03f409648238f7e2192407c8df101d206641188d5103146262fc8616a30f03fc096518581c2460e45187df918a1f7a8c0c1450282009a8bfc13b0272009a8bec749030a15c28bdc067047145e62cb844709350ebe1cb83aea2ef19a425691758f3e07fc8b9c5a90f8b228c3e288c30d0d45c6047826b04ad2d2616d80fd05592cfe59f8323063a2d2259fcb5f063e2cfa8b7c36d187d45b65468537150d45ae07e86a9055945a60ed81e3038d459e101813d02e545960c0818508ad45860ee81e5038d457e8b0916522bd45668ac82c7056a41728b2c2cd056a41828b0c2c722c1458e25c89faa2bf457c8b0c2d30576416a8afd0530586424a8aec4b314d1456e2578a72a2b3415415d908aa2af017c03181f4996314e42998cb0a2ab00bc01c80351c85) (ReplayFast.packedGroup 6 0x23ae1e6922291d300bc8dc48e78a724a62472d00b1765238e3cd9232872f0e5c8f948e18b2e4ab246fc031249d23663a391e691ab083c91e48cf841e48da462c3c12429230e01d91d4914f18fc910489b8786464a44bc0392379211e2f191dc87630e5c1d84265873a0992222c3c508890fbe1e183ee87e70f0c1f9430187360c02133c39d04cd11061e28440875b0e5c1d643ab872e0eaa1d4c39707510f5e1e083d687a70f041e943db87820f6a264c3c709910fc61e183f0898b0f1c26244c7878e131a3fcc8470ff1211642388448fc7211c3f141d7914e075a443c8a7110d1fd645387f490ef229c43b4839914e225a3f0c8a70fc1002e41c800a901b20e440647d990721f623e7c8390f9d1ef644d87bc9133226c44c47d791361f5a440c89b110122f646288c290eb231443a40f791b203da442c8d91109222e46c888a9127238c449486b91c621aa419c8e3106522b647388ac8f83239c3e0489191ce2242437c8e710dd20c64738830916722f4467488f917a223a41bc8bd106d20be45e882e90f3235443c486191aa21823e9c8d50fa520b6470882c9003237c40047b191be1ec243dc8df10f51dde4768776916323a43bb48af91d61dda456c8e50eed16e645785b8915722b42dc4801915616e23ffc8b30b711ff645885b883af1ffc0eb47fb8ffa075a3fcc80103ad1f963fd81d68f831fe40eb40f78fca03da005c7c100151ef63de800a8f731ee400547b58f6a002a3d8c7b100154b6e02183e6868b0e641a2434787320d1a21fc3c5087d110e1e28442887b0f1421e44cb878e132a964c211259146461e49190a587165c96152b984024ae2950c3a125410f961e483e4a363165c8d8526f873e49ba93dc20f24f549262cc9248977708445dd5271874249c293fc3cf24fd467619a919ca45707fc91552d98f4647b2922c63f248948d60649234a43b1acc90e51c1878247028e8c3c323a1478e1e491e2a5af17ac8d451a78742469a8bec59122f909e61d28278893f166c24f424f8422093a129c21104a50946108825087c70f241f1456d8b2e15b21efc3c907bd11661e6845888a70f342294451879a11425a4c213169112662cd8498892f166c24b449d8b361272189c3a306250c5e1d1831686330e8c18c44d1879e13421b1c3a106c50d761d0835c86b70e841ad4239841e08e211ac20f046908ee107823a84ab084412a5171842245c2154c21305510ab610982ac89b30f3c26c44d3879e134a119c20f046510261e584088a5f1664297452d8b3214b2295c5990a550c461d18310862b0e8c18a42b184260ac2155c21305550abe10982ae84af084412b440b8796102a203c3cb080d100e1e58402880b0f2c2024455879a115222bc3cd08ad135e1e784d68a4f166429345298b3214a21dec39f077945e633991788aeb165c2ba45718b2e15c22b7c5970add15ce2cb8572a2cb0f348b252c187964b0295dc3332575406e29f901aa4f30f3c93c5259842249628f0c21323c1473e1d191cea5ab010c8c542378c1a08da969c0ef15a920ae415888d914e2232414c8d910514b460ae816108554b3e36192cd87b24b2e42788d0a01b03b456a4f7d9efa4032964c26b011e094a963c7eb11a146462f79190a58b194c32b85d6a58706348d842778f2e09dc0fa52c180ce183420552bf84261d2c3a282b0a57b0324062802687b30f041ec52bb87461b9409e8314a5731e8c2d35211895a4842805d00b09be13e427a8fc8a56f0dac959500ba01613b42748fcaa0173fac28090fe9f031d242c8876e89ab0f3c26a4f7d9efa3e04280900a9efb13b42748f7ca56b0ddc959c5872515406e09f901a835707e41b5817903554ac62769100a55f14042769102a55b063405e81f4a5571e6c95384b91122224c47388e3113a222491981cf0a294aa62f3862e8fef1e6c29c8587252607ec45481ab108e1fda945c20125154a9e0be87430972155a952c081254708240b552a18e960d721f2c04107c94a7e2cc8544a53b180c317466f8ce219bc2eb529b874604f4188529983f6161c94bc79b24661c2c94ac8a111af236446b529383f6161c2d3528fa51e4a4c0d181a51c854a4e73a819f1cb14a46301862aa51f399c72581a11d7548f6134825097673f4488484e122092b767fc910b09d6453256ac3c10076047491e83d889ab1acc26a4abb97662b7456a83691575406e2cc86eb07f614b2806cf83203613ac806528d9a8638b42758df089ab042426a528b8f46169c8f783aea51305ec25c8554988327bc1b589da97770f3432885d6976731045dd836b17650d7e1d0835ea50f07640f1816aa50b135c26881430a7e14b2941c1e103de05aa940c20303c6071293fc0ff09ad49f693b927b80b608e293cc5970b32134293bc60b0c0e1e5a93ac20302d531061b88377188149ce1e780ff09a949c63a5835ea3cf1e9c8f3526f8f520ef2936c3cf09a949ae2fb804f0c2e49a6039926791721f3644d87cca4cb08240b95263827a0c5a930c20f0c0608d28cec39f04160e341de481ba33a206a92fc2050712164c92d436187420d8292ec3a10e960d8292dc183038d4966328809704a9495e2ee8616848b021c12252558cfa19e42eb453b8a1614ea1eac3c107a9494e0438248a4a329a456f809f1779493e2ee83d8a49b11b4235846121e5492e3c187790e71)) (q (ReplayFast.packedGroup 6 0x86aa01c5f724ad500628c9272a7fb1464209860108114fee35080f509914fe62f893ef88360f926a5c03f0be2106c8c74be39a96351c9f78be2a6e31b0c45988089a970e941cf8be305820ad46908d4b02ba482c1414be387460e949b88be307422fb45cb823f268235129fac53102d94fc620e9400a6e34fe49fe93fb1ace4dc40ae8d2128064fd42ef85e327e1500e3ca878f09ee13cc27084f91aa635ac6b18d730be2010435383e507ce10442c791e6a7eb4ff49b8815d1a42500c01c93f90de64fd408e87e90fd62024468821d280a351ca038d7328131a74361540799d6097c3b48d4ea80b0e841d182ab0d321aa43618d72a8070e841d180e901da0aa46a35371a7f6359c1cf93fd27f24fd40f681df074a33140b693711ade1c946b99403050a189c6065403874a0e7c27a8d530bd6010c8c7920b0c4e0a2a9b8c02f073e4fe437993f5074a177c8e9880b100a1f343db80750c3603449b854018bd60f929fed3f903da1e040ef878f27f61ce49fe8172a7ff1a9c93f53fd9ace4fd40f6878f166a14cc5978b37082e14b29fdd3f527f2150c59753f9a7ea0e8c1cf8b3d067a352c9fbc32116594fce9f98732a7eb4fbc6a383a3073e0ad416182bb1a9635cc6a7833d0e4e359c3b58d6b0b3a357a9f9c1610e614fbe1d083a327dd4fc66b787251ae54fbe15593a70d52348416b8d72a7db0e8c1d2930180b608ca539c1fd26011dde422877694d729cc25984a714d529ce53984a918dd4d463589350a7d73eac16b90b4a7d300e410a535581764d529f3c13f02d94f9610281c6a7c700bc2f182cd27c301cc9efc7c904354f76026803100e6485c1ea53db831e1d542b853d9817a02fc01353d7830205fc9eac07d00ee009a9e9c6ed06314f462bd842f094244929b9c1ff09524dca180c6dd026e0c029e7c5e507b12b9e2538ae6a79b07ec0bd857d25f34be42d34ef78346069477b53cb829214ba9e4c6d90e194f1e0bf81c08207041c08181f4a78b071c92d818104a94f0e994813d05be05ba9e0c33502d54efe0c1838503814ef61d0818303e94e3e0c18360994b32742548a8c9527094c33b938e950b2a1454984a919492a1625984a715094bfe33f80cd09394b2e96586bc85ff04dc17f483385664e9c8af4347840208fc1b4874302fa4bfc1a3883310794e569ca83d6a777191c129520fa41e09929aec38926b94ee610092fea623163c98853b7894212bc53553b5830649c2531c31d14c54ece35486d4a76305ec2c09238a3f3079496483608c6722b49af46318c6216ec31947f583ee1f843fa91f8a6db1e7c0ff936c8ff71fec06e53ada75a062415453af809a08aa9d6d1e105561ac42b853ab90ea228a9d4c8c70d0d4e9e07e82a8a74b052429653a3827e14b29d0c3cf079a15ba17fc6dd05fd113e227818d0ae548ce0fb809f24654e7e0c481f4a73b04fc90a539b851e0c529ccc1e50ae54e5e05587d910a14e5630b93938f6e212a03cc1c922c2071c073803f00f24d929a9c3a126a5498e01f9263004d4e468738fbf0a0243221f0c04107c14e3e3288814a71b1824204538b87f212629c4c13d02dd4e1e0c7835ea70b16f42e686d4a707080c0e253818cb60a329bfcf5f04be435a9bec5e90da94dee23c849aa6f3460c9a153779126227a9bac7f510854dce05a80dca6e31a0c145536fa66e0f629b6c667016a48ca9b5c42d09354da609f852ea6cf1ab4378536582fe060401353638d4e49ca3fdc7df0ff54d864498870a6bf22fc343535d830649729adc5f10da94d663738796a6af10bc9aac66d09194d4e3a7835f26a31ab43cb534f8cda09929a6c20724b54d2e30b93498f6e20129a3c69d10014d1642188a50b554d0e05980dca683191c128533f8be2463a8cac59923294cf60fe80a326014c960939324a67708fc1a353118e92061498851f1840247c2974d2e90d0d4ce60f291b0a66f20344285335a30616aa999d20d0fb54cc63a1842f0ab14cbe8c08316a65b02ec247532b8eaa15d297dc1fb0966027c91592fb114607543ef80dca65304f418a52f58cce4bd2980c3af26020372993c8910fdd4b860d692e101b94c960918026a64707740f5816ca643180c98fc05b23f94c760f5816ea3f347e40d6531b8bde0f7a98cc1850ae54c5e3068408a62b079407353138102039a988c4470ae54c3e040921ea61b111c97e52fb83f64bea985c18f0eaa15ca345c78b0a591a1634587730d094c260fc93078f420eba982c6a30da94c0e11f8264a6031f8442152ff8f460eba97ec49b050d4bee91592f9a40e06b297bc10d02d947c63d191f1075d4bd605a848ca2f3030c8bc52f38bd218ba978c8bd0d114bbe0bc81aca5db06b490385a8a5d71d242b948c9908a2322974d2e50b554b9e9318082a5cb229446342678cda099a971c60324f54b863ef87f2a5bf222c28a52dd83d605ca956d22b2306037a955c3d72533213c3fe5297915a2272942c7c1113949f60478097102946160ff84af014646142d4526380ae01640fa524f8bce18aa91ec4b3230a48aa91bc1d7115d48ce06e86870fc71f8c46452238ce61272910c5e1259d486e2f39290a42b0fd42965209816a037a8f9c00d003204b213bc3a504ed479e1e79284a3bb15ec8bb51d58db24aaa8dec539252d46e61d19262a327083c93e4bb383f64822476c3c12435) (q (ReplayFast.packedGroup 6 0x100c205805d08550a5e01e821c852b00d40178e4c84930b8c9d9424199e6090415d876919f509061248cfb0ed6345417585e5007a2f8c14a946b052e3434353824109de34440b0940119ee340c17c85fb00aa086c1158abda31a2012120c3a107462fc45fe829304810a5e27180f504810a5668a878903ce10b42b993ff1a1a138c5f64249852a09240b08d1109de2af2124d489007a179410e8803102e207c14a824919de50744078be30f12079c67b82f9052e0a6c34c86a11a1a49fc3b38572852f08445f1800701ea08ac68685f30bf20f3c3538d190bd2191c2eb424997c60d049228d0704920be467b81611a2213bc26e8d151a1a1a9c2ad927e84930a6414b85b70012092214ac03d0bca522410e880307822f8c1d083a3290e0d0414a8c2d05d20be467b4dbd8bca347601e821a8fff1ffc67f4ce78bc61a7410d829b103e200a3ffc7ff19ce335467982c11a3a36f2120cbe307420e8c1d28bf117fa09045f44d1d89fa140468a876b1a3936f62f2900c848309042f2803d078208846de4be581ea1a8426547ff8ffe33ea14acbe307420e8c1d28bf117fa2fa414a94448fff33540ef81e719fe33cc67381c1007a179415d9489043a200c405880d0fd61ffc17980ed17ca047c27e8abc97cb068c55ec7671a291ffe07683c1157a52345f283410ffe33ba5f2c3a116551ffe5f183a1074a0e7c14a836b17ca088c11087ff0f6218d40428256a91b03b408b548b87420e7c5cc8b9b06d62aaaa44c259290f5054677548586820e8458548dd908a23725f7c8dd108a0ec25f6c54918512af61d083a3073e2fb45f7836b15791eee3dd884ca903203c1144cd599aa179467f544b8b8e16fc3174cd599aa339ca25948119fd51860749460a90300f4165821b10161faca128d0d01de13ac08e544b99fe00f466a94251a1a339c67b944b29023472a25c2d72895520e0408b64a9030e841d186a905ba0aaaa25c21b247f13b4077923e99ab335467f54458446090c4004e2ba88a234a66ac3a307424e9c159916b284a3354671944b1c5613740af8e36a89713d4274815f1c4533561d183a1274e0acc8b5942517c6338c66a804d2895338e01e943a99ab33542748ce2a8ff0134039547d89d21c0c361547b89d60f62a3cc549088551b6027946ca8ef01c49338614a8eb46641f8547399fe096c6bd54718e12185aa37c429231d51b624083f097c72f8c9f6920b1ad551ae677941d1a0d51a62fb8614a8cf1f448cd8440a8cb00348c754638d4e49b28d4c5e92351501ea03821aa8c303bc1d083a3284a0ac43548e2a9bbb021c0448d7b283a3772a2fc2cd04354866018921907b1517642d87fca8b700c4a2cc8510f9e01caa2bc6cf0e6551562dd85c50cbd514e1d083a328a303f4158544f8d3a1b12a26c5012019511e01e94470435512e01e93e0a893013c9f05447900a1edca01543ba6de086aa09c3a1074637bca098d92a867021c0554d5b809e356aa0ec3a1074a505e328809704ad504601782c323a54d2e9a486149c7f00341f14e338c7e11026dec7b11ae7200c10d4d6f801a0f9a6a7c5db058a353a42cc87f10b1357e2ef934b23a5356e3e480729aaf1f2410c4d5381da0b04a084d4f8d3a50c26a3c7bd101535163068067047534866908d451c6e1c0c7194d458e121c1471f4d219b7236f43808dc099d7189c3984cc58bde0f9a5f1cd471a42353c6a98be300860f9c6a785ef1aa52f8e5f1803519d52f8e22d8d4f1aa60e841d285ef08ee33ac6ad8be3198a18d431f82511a892f8e6758d731a9e354c2f78be305660e941cf821d0bbe35bc34a828b2876482a662cd730112357c6a78d531006202c8cd87d7088202ac24080d71aae33148edc41107c935cea0a825b1a8935ae1d2839f0505353ea198d6b1a9e11a46af4d4f807a1794a198d6b1a8e34845f182b323b613ec6b982eb1a9e505ca0e51db807a17945f182b323b60f6aa22c80d043550ce5f182b3286651146a985e5007a0874405884f07ae51146a98d5f08d633aaa22cd471a42510e0219190a86f179401e941d843a501e405884f07ad359e0448d6390161f5c0564d479a8e358c6b985011aa617bc6a38d631ae613fc6b585011aa650dc40587cd09f2359c01c93ef19d63314a0383df081a355c6af804f01ae01c2a03cd471ac635cc2808d5309fe11ec6b54d639a8e358c01c810d17c60acc0f681df283a35ac27e84f31aa6359c2f893ef280e202c3f581170346353c173816aa83b358c01c8be3056650dc40587eb283a045aa20c519287f0174204543d811a18fc221543b883a0f92a1cc089015950dea198897280e35caa19d4170eda353a6a3c03917c60acca198d730bc6086ca198d731a8e178c5f182b3286b1eec40454339ac600e45f182b3247e501e5f182b3280e4fa2a18c70109f21b0aa17c80911661afaa16c1ed03be05aaa0ec7691a9e068c3b38d6a9a8f1a74a0e8d469ac703bc0768d63284a351aa15c039023950a620c94278bd60f7aa12c3a10746508e08486b30561508620e941f80820f8aa0ec3a107461a6434d82b10212358a96bc04325ad506e10a9419900e02aaa0bc2591a8a50561d083a526814b1e08e92c70d85504e35482aa9057021c05648078fa6201a180c82b0601504608e91b523a5503e2f7847b07bd50362f883e4a81700e4a02c11d236a) (ReplayFast.packedGroup 6 0x16640f0859b094e12cc635931314fd4bc602688ec90834bc442052419aae01d2772c5990b36346c2ee8ee51a264e4ca5692410e1233e401e83d910a21f3c0ae8cbf28f252c642887cf0f6549067728d13272652b468d85dd248152b626e943b1a1d524607f84d8a483490445c884f007a0f629c9cee51a26346c2ee877f0f1a33a401d84f707b2213445993931a3e1cc4380949105ae2cf2a48c70105661b1a9c9cce91a363b9468984f7007617741ec88510fda52d43b48cfd05a2047c0d194ac9dcb346c2ee939319fa3b94a488ce9007652c41ec884b0f6e490437994b2a96b16642cb80e901de03b46878cf50d661362a59c03b29620f6442887ed2966347c16a8b34a96717b436a87670d4e1aa468b8d0f19ea068c07782bd023d524668d9491007a50ec68785dd29121f3c42883d909c652b63b38d16a92350ec6878d1b0bba347c01e84e929220f62a1dc5990b2e529a772cee5006200ec65f815f19d13b961598d1b27261774772943b1a361774a5654b18a0213ac68f8d0f295f1a9c93c54ad8566166410d880b0f9a522467482ed09d613546874ee585664e4c2ee81e103d2165c10d880b109e0f5c22d93171dca058468b94ab83821652a53c0ff09a552963dd83d8a93b0f3c90e5393a72600f42ee83d710a22034a4e8ce90ed2347ca51c2d70435527601e85dd07ae524642887cf291150d6a1a8d04a91316642cd815f197e1ecca3cc0731a0a0134a1ad2c119d94e4e22d93171dca1db468b53178b2e166c98ac64508a14a3e02e8404a48317742cc859b28063414960918919d93b96231846f1a113aee040828c9d6b1d540c783609cef019c98b4e73a52a1c32573c38724e12b865738ae099831eac39c473b8f4e1cea5f2d3930c2922060ec931490c7176ca18482380aa08a23eac08908ce51e2221c08901de06842338549023e1f9c8cd887b088615862db84ca898f010425b84c70ac21f5423d923a8fab0104411856101de131c014800f0faa16c43508e9d0ffa3af4440886308ee3b4a440c25b1d1e191ca524863904601042b084c710c60684440487f8c02101a431c0891046010401487d50b6e131c22d80ad0fa2466c221854911011ff612f94888fab0104411856101de131c22d802910c63b4c04487fd1d7a0b4412f819f015a047c3f487d48ffb0104411887f1d1e218c769856101de131c0148011001e11ec5f28ee9034215243fe811e97cb0acc1608e9d06920abc441c5cd04a921fe020882310c63b4c2b084c708b600a412d887f110311ec774487f81de06842a4882b099621ec3e8486388ee131a411c56101de131c0208029001e1a6c23b847b05ae218c0d08823237e1f9c3f4881f1012225c12f825b1d6a3a243238255067e0d2414e8e9490c70b5c276869b01de047492087e704be096c40f8ebb1d1a191c12a833f06920a7474d482389da1a6c07781a10a9246fc3fec4cb10f61f9a2b0c4c708f6010c0208e79098e01040218e7509ca1a6c2f183dd08b600a4007800d078e12dc23b8e6f1cda02242a485611102110c431882310fe1ff426285f30a121024735848118d231cc24b87850ad9220634d86350c7e398412a833f0692398c16180f5053a2f9444088268ac3399c9478ee4898f010402184c70ac239e2423c4c9000e0fca2b0c041008617bc1ef80291106137c2728e731cea103420c8e6b1cee17dc2b08e610eda399c12f85e305a6087440287b70c8e52422b0c0430082137c739840d1cd6106473b85f709ca39d434d85e300520f1c2b088011006211c3b68e668ac30104021802909be39cc20c8e77081a39ac2fb84e51cea330c660800f001a18d431f8e6d08aa115c2b0847f25fe1d8c3b68e67108e200c8cc83f100aa397c93b91fc91071a6c02080431106398412d94351796010c0208e6f0eda11b473a549b896e15dca4e54358082010c73085e30052399c1699435108d220e02080430bc600a400784b70c8e526c73684570a8e528c441880d294e399ca54c2d304be0872a53c6470eda4f6c12a54a38c8e1a6c5f28e632946399ca52c34904a9528e2f194a2a9371a6c02080430bc600a4a4d8e6729470b4c12f94350439526e21684b70eba1db42b6949b1ce93b962f182d304be358c10e44c79dca131aa50c2d5033e46faa4fc7490ad952762b6949b8a92119c644549984b64902772c0291dc9525e34a94958c8e197a772cee505ae178c10d5493a37e1fac46886c4a90f09a49dd4ee58bc60b5c276869b2869131e0778041005212dc2638eeb290e48ec772948d10161fac3b68ebd05a2067c08b54918c2a523e341865ea90f01042638eeb0052003ca43548d8bbe0862a43c5df01de3b74a438edd0c8e19147478ed304b611845e55487a90e522475e8bcb08da1db4774548985a2067c8db821ca90f097c12d8ee51d7a3a3c7748255034211b41c48aeaa8d7191422a4ee584be1db475e44c7808203bc2f783df001e003425b8419081e3b9476e8ecb09c2142ca4384611da6191422a845708fe4bfc2a384c70be617eca355487985a321a309c7010c2551b63288456a8d747f474153cb84d247f29d9c16702aa07d29d7c1850ae939363ce92369a33001c0394d1585863e62686c5f7009e0fc2683c5f728d9340e181823899ef17e49d74cf38bee185a263c3ef10b2131a616c13f0a512fc637793ca97db)))) (q (q (ReplayFast.packedGroup 6 0x368e07e82ae9a7f13ec2ee85990b2e03fc26c86990d79130624284c08a97337c4618dfc898300d471e943b1c4e1a6c1ea85db1c1a02242a594b51bd613a423285990b2e166c6438c8919020f6c26084371baa21222a5c54b1c7928f60b087328a9750ec7138e0d03e607842cd854b1bd6010c2f7918f1c3628f471893ef081a039c6d14a3d89be34fa2a5c3d108f912fe6b692c11bf912161ea8e1f090a28f42a58deb08fa12fa6ead19b078a37fc22044bf88ca00dc1ea85dd295e389c04483c50b32165c2cd8dd5190e322464083db097e130421b88491bff1ec4400804707da37fa6eac465295e389c65185990b2e2f3c25c8bcc9947097c3b48dd48a9728f404494af0f0e119c23e8ca30bba00dc714854b07ae21443ec8587015a097c71dc7691b9d152e233854a9c53138ca4d4ca388ce52bc3c381e103d2165c6f385492936161c7148aec947b52bc7038e0d1bbe11bc271847d0a9707840f48597191215f47148aea890b17c4021918f295e12142a58ca31c62389c69f8e1b1c6207cc2cc81e10a6614e471d8dfd1186039c66f80d7147938ee3bf85990f1a166c1f48481085232840ae87389a7f386c04483c50b32166c71d8d3f1bf938ee70d81f30b3207842cb859b2582230c6b680e719be0134907802b01ae01c454487c709821ec2651d4af1946389471ac59d1c25328e96a85970b3615242cf84db1c2e38d406b8cdb118637ec24084b30cb6328a71ace1701124b5422d81f303c238d407388c31bf6120401a843f0b0e219c3ec80a89c6b161c71a459f8a92165c5c0454b9c16143e706859d1c0912162f88043231e52bc0f9859903c2166c9fc840d01ce390465d8e071c1a38146698df31c76035c2a6854b0af229f4543859f0b42120c242850f0a2248da720c1f303c24fe407385f10086463c20694af0b3639047138e1b1b47337c6d18dfc9c8307cc0f093f901ce17c4021918f081a52bc2cd8e3b0a92384c66b8df701ae12042bc8a7c9c7707840f485971c7639043b481c7157139062cb858717b138ee0f981e127f2039c2cb8e3b013e161c5444e3b83e607849fc80e703d2165c2cd8e350ed2071c57a84a904be373271ac1e103d2165c5168e298ed2071a70fd4af03e607840f485971a7a34cc0e18d370a92387c57d84e309b634bc69d93f9198634d407380d71459387e69e81a50ed234aa707c5df006a08726ffc5f3244a37f26f6c6a901fa0b8c15742978bca0a5a6ebd31300e136fe0f081e90b2e4b54a554da381ae120453f8a7c9a7f142c2408c969a3701542fd83f099c31a6ca494c258b32165c26992790032171c9124a7f8b32165c2cd8a7f09722a02028c0510f611f9644587e4951f017491248c38b32166c54743d587aa346a221c4a719550f561ea8e0f0b2e110c3b38e3b08ce230c6f694af1c521524271847d19112a3e02e84110809230e3b38e3b0bda0f5470781f303c2165c2cd8e1f295e38a42a484bd1a7e010c8c788c309b638d40af840d19c2039c6ff88d181ae120454044bd83c207a42cb810d0342070c2a484e715f5110e1ea8e0f01121dfc3c68e41088638ec468943b1c5212f4a218ded09d22a3c01b85e11ae20acc16688491b7e058471a873118492a3ea1d8e29288637b427483d51c1e178c01a8a8f1ae311941ed4a8f8bc650ec714869b0f7512f6a1d8e291c822a3c00384bd098235c40b0815f1b7e4f8c6704d718b2e1dfc3c68e350e6214dc6564c258b361664547850b1bfe4b046b8887b0d360f5470783c509961ec4023804d244a33842f9815d100236fc21b8705059a3092468ce4111a234fc01981e103d2165c6d18e291bae1fa442691c11bda11eca60c5950eda07026ebc03329421db46eb4da3a98216642cb83cf243a134c6d1801101d20b148c8811d1bda1fa442691c0a98316642cb850109da37b4714944fa322004426948d187aa383c2308e1e8887110c01980371a7e23446f644439c82110c46894c107aa383c7208ded09f615dc3c3847d293523461ea8e410bde010ca1d8e29231e1394461ce0f0a92165c2cd8c991c3e16742408e35081a37fa221c3d51c1e16642cb8d3f034213fc4618ded0792178c16b8443024238a43f5921d11a2513c6d148c389fe06841ea8e0f08ce230c8e08da310a252ec3f68e2901de0462a63c3db266e0a5a229c5990b2e166c2298451003e173426c43d58b32165c1ea8e290b36531c22c801f09a5531e1ea8e290b9a49e21eacd1b298e0f5469f54c98b2e166c6c4c0970ca211621eac5970b364c5c322847708b611e470f84591bda38ec0428097006e138c6c483d510a21f6412d80ab01ae33840af859d1c69531e0778033262e11dc22d84791bda38ec27581a102321fa442683d4a98b11d4a5f54c381ae28aa243c5110a1e12242439236a98350ec71454bf8b2e166c2298451001e16f41f354bd8ee616a205cc0b701721ec2a5dc5990b2e5272a5cc46f07b54d3e05d934ea96f105494754b58bde4b6aa59c479262d51e60fd8c7b0b51483e2cc859b192e12a45434a6f8b36166453784a918d52a3e907865b151d483ea3c94b2a3db1e8c8f680bb0cda483aa59c59916e151e698b8e0f1c3e118468d539380de02a4989c7d30f95210642083b0993f1e7c259922b18f74b943444a8f83e616640f0859b1c3e4e4c64f84a918f64c4c547539383e6) (ReplayFast.packedGroup 6 0x495a37ec7010deb05846e944c387aa177ca1d876d1b9e130c6d5466b8566474a2d0d44304be1db46e3419d816e0674069454d8c8e09520ced43b0339143e40682188983143c2608e0709d23842287cd7107b611ac70244c38d360b34a3e44c188ca0f5a0ced443033a0f5214fc2010f460ec48f792b8833b00d42ef85990b2e086458c8b171016213c0ce8e071bbe12e41ec419d8bbe00d410c880b109e1f5c2cb8b190b362c4c044842f015612a41eb8de281a702dc1ea859b1a660f0404480d3033a34bc2ee803708ca0f5c4249199103e466c69a848107e2346c2208007008e348c2db86350c7e349413488d504660cfc17b829f1a4e0d24695825f162512160f081e90b2e530221bc76b1b7d067669a8461090211ec69a85990b36320c62f819d1986106c69d8533190106760f981e10b3601ac06b80e714ed034e05b81ef03c234c40698d2f118617bc23d819d081a05b20cec5990b3638fc20241978f62130c40040d3816e34cc69883d508ca177401b83d710961edc1e0859b0b324b0469186170ece350c3808d3b296e34d466180d725e102de1ea859903c207a42cd8485016e34f469981c31a86176c0698d2f006e13eca5c88510f9e065c0ce8d31258252dc691947f198506766a18d3d1a5e13ec2ed8037297221248cd8467011207840f481c30a62067421f84811a6906761e084fb0bb600dca5c884d116621248cc83c5196616642cb85490a9e34dc1e7921d1a4e1a740ce86f50dfa200431b8437115e223426085130a2a014c1f844c18b32166c2be8af2878316642cd85f90bee348c9608d30833b1a7435e41979a8634f469784fb07aa1dfc3c685971a761cc438081971959034e6a183d50efe1e340698d3b0e621c042788dd5032f15f457f40d58afa2bba069c0d31a6e15240f981e10b2e34d406a81971a62230c66180e70339065e2cb859b090231b206acd3503e607842cb859b081a106c6988cc301ce2342069c089078a16642cb927909a6171c2df80e900324fbc9128cc31a6234d40158481009e1ed442a8d0c816f12140f981e10b2e166c26080b72876034c06a81970a1e103420d80e70782384c6fb8cd70902035c53e84918af22a021e0c485098202dc06980d5032e143c1e084e50921143e3bf878d147a4a7a248ce2103e60784206841b1c02039c672848101ae29fa1e0c4850982034c2a480d5241e065ea1d877f0f1a165c39881971c6a152426d8cac832f165c71c8e2509ca37fa06ac4c1090a02dc069943b01aa065a0cec0d714e1065e2cc8597032e38e471684db1c81065e1ea87011c4a13942cf40d58de650ec1ea81f30b3207842cb859b0a8a05840af840d01ce03547168ce51c4238042a488d081ab165c2cd87031b6e36d46d884e50a92120464c40d387aa384406a80d30e061c046d981611c1503563bf878d27e5034e708943b1c0e13940f981e10b36143c7058e0502be039c65240b7898212141ea8d3f28764c4c1e085dd006e11bc05b80d31c0e3844271869b07b6212440085990b3617e42fb8d5d258237ca069c46f006e0f542ee83c1287616642cd808901aa38b406984fb11be21443e787b31bee4b049ee8d6481ab11bc01b84e30faa217c1ed40d387aa1774a1d8e2d19ae13eca5b83db1bee21248cd84410902384a05bc4c1090a34fc98983d5287616cc05b8e071c5a022431b863b01a6057c66b40d3a876034c06b8e1281a711bc27d80d3006e17741ed88510fb2035442587b7197a02a40cb925724321bd437e804b246d034e2ee804901a502de2db84c1090a34fc989846f006e0f542ee84e307b6212443d94ab1c22533466980b70996001ca2d40d381a6486206ac46f006e067406a80a8816f11bc01b85dd09c60f6c42491990b32166c05b8d0d1be64b049ee8d5c816f32ec298866b0a9a1d0423780370bba138c1ed884d116621443ec884910f646642db86bd0dea1bf445688af113a21dc05b84910b42144442340b783a202dca6585aa8b4321dc0eb85a1091953360af8d3e908f16dc2d98846a99711bc01b857d299552de2cc859b296d532e25480a8a95713042428d3f262611bc01b83d50bba138c1ed884910f616dc2a484cb000e52aca65815f19c9532e42887cf006e01caa55c5b7090a130469f931309c611bc01b83d50bba0f6c424887b0a92132c003815f241e17741ed88510f9e1c0c0b0807319954cd625480b503fe4cd406f531387aa377c6f893130e0605846d7549b8b32166c2fc85f7292735549608ddaa923067406a9392a62737c4a1d8de709ca1524907c77f0f1a28f46ea4d3f898212141ea877f0f1a1cc469f8ddf1be237a438084f11baa1524714d43b1bcd37562cb8cac9a7f1e34242877f0e6213041ea85dd006e38a4a5c88492332375469f87030e0236ec907815d19b6013490c80d71c2d483e1ea91c11c16057466d8d0d0902385a8e0c5990b3635a49608dfa9bab0f5471c80370bba38a4a5c8e1110a21f3c3c6877f0e6234fc3848dc3238237542e3920f02ba1ecc672520f8b32166c5f68e00a38338e42cc85971c5a39062a48537194d38a627d84ef1c71387e2cc859b1aea4b047004d3f9a7e384471c84ef2876165c7168dff8a9232b26eac5990b2e524269fc0370bba1e1c3bf859709f652e442688b31a7e32b42be86bd0d8e2bfc34c869d0d360acc3b783891b36)) (q (ReplayFast.packedGroup 6 0x2f8616b82d11c3e1da45f04cad86060cf25f0c5990b3637522fac3c1021a07840f793f487832f842fa83c10ed237221e0ccad0782171c30885df016e32ec168803904be067c10e811790161fac08b4cbb8b32165c07480ef09b235da5f0c5f5295e18445f088df1aee03bc2cd85992582230c6aa94b7238213dc2ee803b0bea32b43fe87691aa12f862fa86110fcb04342cf45f5878217243bf85990f1a166c3088e1f0fca17d496094b711862f848e087311aaa1c0427a8d611973166c0408ca48fcb16642cb869b0d3a35dc90e804a8beb184469f8e1f0bb61dfc3c68611021a00e416b85f519761ccc3818b3d04360bc440494bb116632d46bb45f59ab2016c70f87e5103e0b5c77282330bb609a46bf8169238250c4469880d0bea096c65647e58bb6200c3f28a8f8072528a3f2c8b50bb6012430888df02ba32ec38186168beb35642ed83c10b8e184444b88df042e0b0c166804b19760c0c5a443c1951e356430885f5078234fa2fac6111a7e2a3c2fa804b0bbe52ec6bb80390436202c42787e528f6376a3f2c5f5009652ec6bb87e50072177c10d880b0fd632e48e086111a4932e607784e1023932d627686c28beb2a3c6ac805b03de1e3414785f5062a08e22faca8f1ab249ec98f85f500720b042ef82611ab232b41348d7f04b6021c10e8803102e207c12385b71dc917d63088df2809317cc2fc85f7009232f454785f51af11f965478e3e8beb17e42fb8049197a32e42f98d5907830b04165804b1bfe32ea024c0490a6201ac0f781e125ee35e2024c5f70bf218448e08d231b6617dc2fc80491992387a025c5990b36362a024c5f70bf24704691816107823344a4d8031196a17d42d685b5295e35dc27580ef07b22124428887b0fda1f3c26484cb023205ec03a807303ee012c02487e50a2d348e6bc806b1a45334665c85f70bf2334465d82cb1af317dc2fc86111a7d33463088db30be636fc65c82b30bee17e46648e1f0e4e17c436a86a90582365a664c2d7197317dc2fc861119a233248e08169197a36cc2fb85f91af2387c2f98cc9238232e4a4d8dbf1ab233442d685b50b32165c016821b1006202c40f87eb1dca37d46bb91d909a537d607784ed023936fe2cc859b081a100a6bcc5f71972526c2fc8cc923823344393929f081a37d49fc8d78997317dc2fc8e41197214042758dbf1c3d32e672085f70bf216b42cc859b19724b048068d4929764b4c6bb4cb99c8200ec2d68cd10bee17e465c8e1f07b2212440f85b50be63564772900d1b2e1aa416e82ad23b3006411c4ee585ee0c0c6cb80ed053532e672085ad0b6a00eca524cb58b32166c65c92c1196939062fb85f91992470466886111b67058446f4cc98bee17e46648e1f0e0214c43c686110efe1cc46d98b849c7f35646ffc05b1a0533262fb85f9199236fea578d76999336fc6d98dff0bf217dc65e85f11b6614c42d685f30c2200bc10d880b0fd61f340398cc9000e50ac46f804328dd37fe66885f70bf216d42f986111186356493d805b1a060bdc6cb80f50536209c3f5942b1be7057446f4dd59b924b046a84dbfa93636cc66885ad0c2214c496988df05d230340ae842a9b6717dc2fc8db31b7e387a6d9c5f70bf2184426f84f91b6635da6dfc5f70bf21844a578d7709c234fa668c5f70bf218446688d3e9b6750ec46f4d8b9b2e4b046a44cd183de0784668810d02dd35e620685f90bee32f401685ad0436341440580d70f9a01d26bbc5990b3635949608df69a9718442cf4cd18bf217dc3088cd11a7f02dc6564cd199a2348e086928299a33344a5d85f7296e37dc0af83c11a4600e407785ad0c2204743f4884d1a4a0f64a4d4d2588361dfc3c693f90e664a7a691c5f70bf213ac276949b27f2387a668ccd103de1e3418a85f70bf217cc94194b724f63562668c1ef0f1a0c542fc85f70b5a17cc0af8cbd005e086c40587cd19923564039804704713326912804700e532f62cc859b19a24b046634cbb8b32166c6d892c11a9932cea1d8d64995b16642cd94348b3f167c446c8df016e223468b459f816e167c4744c6d84c2089a5f0c5990b364a3a577c1ef0f1a45ac0ae83169137226c15a82c71b21226e6d582bb1b1d167e46f943b0bda02dc1ea804325aa11dc685918f1a12343c2cf8d4b081a32fc682802f009e120444d948915031f3c42e459f9a26136c2cf4a7f805e01349f04a3d82be1092474cee51a01237e05b8ce8886705a421044318b2e166c2198431184123460ff923c911b3b94a218d008cd709740d280ac8a1f1a6c36144c3809a23a205bc03507aa177c05b94c90b2e166c98b864508b611dc22c80850986096c12f8d251afa360c1eb88510fb2203428781930152035c664815d1af2177c6bb821b059a1da46c5450f87aa4c5c22d85df08ee53246be83d710a220342cb859b0c8a116400f800f0cd604b2261c0b7262e11dc22d803507aa177c287885107ae130c6f1450f806a0f542ef850e8e830ecc9c044c38b2e02dc2cd864508b2021498b8477296600d41ea85df1bd6130c2d0c7d723b1130e22d8035015a02ac259865b0b2e15f45f044c18902346a0cec5f9009a08a2069c6db115902de06980b7033a00d43b3825f0b420f542ef943b0982130c37ec76d1bb1130e42688b307aa130c3b6884b0f6e16642cd86fd280637249608d510bf2) (q (ReplayFast.packedGroup 6 0x12c1f48611084116e621d8de90096184446f943b1bce142c2ef8de900960fa42cc86110b72333c213802f18e214e493545b99bd21dfc2cc878d0c22057439c8daf0e122e2221dc6110b3e16e421d85df295e379c08980ef007234043fe87691b8d32b601c91b7043522ae1658b068b73352c455802d02264fe4a5785b91c2603bc2ef8d0b0ffa1da46e645b98226012c0f981e101ce32b42408d230b723422656c0490b36343453e9199096622d42ef8614986f150c36a48aba7f2184445580b7197d22aea5793f919ae32fc61b8437297e22aa61bc47b08ee32fc455ccdf097a334a42ac59b108f2de42538b828b73035c51d443b8876184442385b910aa10ec2ee811300760f64428880d0e0d21560af88de908f18442cf80310096177442345b98bba184465f80b700661c1c089936e887710ec2ee8611007a215467c80b7022603bc3fe85b890ab00f42ee861102c2237c08983d910a2203410d82d110aa05a43b48ccc90ab00f42ee804b0c22058446f8847822652c41ec443b8bba52bc00586111a1e02dc019811307b2214440688471b6e1c9c30880b7006610ea423c611016e00cc2ee811307b2214440680330e0f0b2c10d443b84360acc160843b1b3516e63b48daa8ac31e6c9e6443b8f0e07a43548303195a0ab415583b3003216e2180cc9b09522a2a005c611108e1c1c6b4804b0226353c0058d550bba00f41ec88510f9e2b541658d4d02d21ecc66340858a9215843ea400b86023594089810d0e0e35a402585970b36002c9fc8d61010a35742408c990a9234946b640859ac2331c08681f303c207a4a628d6d038633b407381a12985002e1808d6502261c1c6b4804b078601242cd8d750bb61a6c6b08d231aba1204634841b198e002c686863528b9002e016804b009e0c046b2869b0bb6353c08983c30092165c2cd8d0d1932217442a800b1156021421d84591ab90c06089810d0e0e35a402581ef0b321e342cb859b079e12dc90e8319196632ec6aa841b1ac249e426992830b9a007c18d84591aba120464b8c370dba04dc1808514997716642cb83cf243a35246a781130bba52bc6ba82c515a932ce08987071ad22bbc6aa85dd007a2bbc6aa85990b2e0f3c90e8d490a8a52bc93c86f31aea1a6416292ce95df16642cb927909a616fc008918e8e0f07bc0f086110a6233443838d55108e043465d816c908f02dc67647078096012430885dd007a1c1c46f8cb30786142c26e83d91092466443d884707e62004027869b0d42331c6ba8aef1a911c1e01e85dd19a2012c2cc811307b221344598d3f1aca142c6384483823214ec383817b03f6075c3e088af113a120c2d44d3f8b32165c69f4d4f8b32165c07780ed1aca52746a44d3f879e4874a578d491a9e35d2668ccd100960fa43088531084133466768cd10c2202dc0868d2588f61212668ccd11ad932ee02081130a621dfc3c68611267e1cc465d8c7699a316746b04cbd912e48a44534cbb9aea1c046b448db8f0e07a402d83031a060cf411985c705560ecc21c44318efe1e3430882b305ae0b4416582c1086235d46ec8dc31b520c0c0b48731104f0ecc19e4431859610c49fc882582d236ba218c431295e012c1688113104a142c71d48258b322dfa2dcc233087309a41b0443185a21da46e94113822610c421c82d10b7252bc27e84eb1c4e1dac6e745b9a95e379c6e384e70ed637aa21cc4310072177c089804b087216e4a248cce8b7352bc01c85df09d6512466b4439886252bc01c85df009601242cc859b087213dc2758e250436511c40588050de6213c3db854507ae1854040845b2422384a21cc431295e044c6f384e70ece37aa218c0390bbe044c02583c3009216642cb859b086235546f882d709da379c1e7921d09a649e46ca80e9003e00642e386990b9a11646ef8439199e49ec17b91fd053620942dc82690c7e35f2218c0390bbe044c086804b078601242cc85970b36140427e928d1c7a35d41e7921d09a649e46d480e9003e00642e386990b9a0b0422c8e1108620a6c17b82388873177c1e1804f0436200c8cc87b1100210e46864431904e209442785b907ae10c43b682f2910f1bcc93541138bde044c9f78041232232f2089c04b0b32165c65d944f022512ee00891908227044c66b84ed17c23392089c10d22aa53141e8804f0aee0f0c02485df0f6649ac3e387cf0f7e466445d88051a1a0fcc30a821b0a6a1b643cc82d705a20b2c089870d0f62236c44385030976200421c8e110ed6372a65dccd11976139c66b8e13005e013c03987c7233234342408e071a4711dca5f4cbb8092337c70d85df19761f1c3e7919911763434253861499a30f242cc85970b364874a5784d324f2007c2e684591a4613fc6728da91c2238842ef802f05821204668821a9a4738f466f8e1b1c1a3684240941119a3343442d880a997b32f4a578cd11c7a13e47184cd189fe13cc71c4cbd997a332627984e71c4932f671384e11c6132ee66f802d0f6517d60f781e102d9012e308804b1a7d0f062cc859b2925012e2cc859b0bea470402583c11aee13b427584e71c3e32ec9608d55081a17c4a3284049977376c6fe8be188f610da1e0c5990b2e52bc26992791c3e004400c85c709fe14049128dfd2322376a025c04b078232f401785df17c25012025c0ef01da32ec6bb86b30095) (ReplayFast.packedGroup 6 0xa9e1539386a9bb196c2ca54dba9b62aac1b58b98a9b70dd41b38aaea43b0d7490e835ea9b3062c129523982f20dbc91c54d783060e14150835ea9ab083c10983129163224c45854d38bfa18aaa68c5fd0c51533e320865e90a700bc4298dfe8cef19ec33b54cd8d7604540508efc828f14ac2938147080d264e10983cf0d66175a4c8c9911326175a989c32126250a8e15193289ce71e6c35d85851ce5532e2c78572a98f07eca635207a40e1692a63c5a5113e02943f884bca89314b4a248526a98b023c12954c3a4da15d29b0ce3f26c23902a60cbbf09422ef2739ce730b4552fe25c9138a633164498c54b986920942a58c79b0b5552ae0508ab2a947007c00c80ce8293052418c4d97895e365aa50c58901423d7aa4dc1370a2952262599488a9270cc43995489894e2922a3ec79b171d481e903843095032a04038547b86fe0ac4178546f9ec21c0c7b1545d80ba1262a2dc383071a0aba42dc85b1045513e25c90aca893050c26b544785422b9a3dac7bf0f694bbe0fd837125dd50d62b9856d031249b29efc79f0b4501b69ef806ca86317dc6af5267809e499ca344c7b8f3e31ec2d55241805e4902a15c10503e950861ba9356a82300bc6ff804f10a550160a48316957b2af44115403a902200a9fac03d27e903668c180d8904717ec41153c1820a4f029fad1df0171168601a85a128654fce2508b74839b1cbc31841b186920bc20d7c1af039a06c23fbc1150fed308e61184a914bd2986530831f14a54f8651f84a714714f760318238a79b0cec31853cb80ce47f29e1d21700e94e9603193a495072a0c2508a7aa7830d2c15753ab8f8e01c242dc81310b647429d2c30904714d161009344a73f0d3c12a53958db61c329b6c0fd05594d5e95c91ef1be94d163d193451be9499e9338070a52f1d0c94b533182061362989c6db0e1d4c2616d81c0a5ef105c02e887e97ab12a45ea52cfa52a16aa139c2730d014a3610281c0a5130174203523d8d3a03b414e522997ca0f5a004c11f001202b2912c01704a548760498252a43317749ca51e7a4f2479a120ccd5048110ee2bc843a8cd7021c3354ce78586339a3fec0350ff9354e01c8d52a41f1774a2351d989564db28eac32b278546de29b91d4a3274fb48c948eb874a23aa8cec4f51b1534fe2fe8d3e993f041464f4af383f62bca46dc5e511b512f62be84bc8e0f00e43834d71806e35c239dc3a10e7545f62c994b4a01b00cca504f9f806e52e2772c20b2781390605d93569c7f05f49984e3b8b024a2205cc5e5017138d61bb93089bff00bca464295807a0a526fac7a3075537ce06192229bab1ea48ce4dcb8b2e45f26dfc18306c5367e2f284fd11b5365e2548b6c9b1717841ec4d7f8ab6115a6bcc0f9025901e610280789aeb00fc2f88411231d34762ee8d1c9ad31bbc9d24d658bd21c8c20f929c9ac317f42ff87969abb1aa416e86d49ab3180c9e54d558bd650826a7c5a92756123a6a6c0650809352e0f181db0385352632484589a7f19042f385d69a2b1814203406180c207d2245c0b50952122a670c2d105763e72663c205017e07d265dc0ed195932de65b82c105ae41e265bcd151fd132ce659908505ae3e7a659c2c305823fea120c24119fd327e0f481e718f34d441574be18b36030c0fa4bd3841e0f2c30691fe95e715f42d3411d8a6e047233bc6770bad0e5e3d1839691c302d42558667091d158e04a856308ad236e01e94c6911f1e9439847ed841223849ea8597273d1f9610383bc8df3199c64f45b989c213e427b8cb31be112f60bd8430887714cc95393770b4910c60fd81ac823b1e6c9e441199152211496c410f80720b5c670400b83c207a42cb86110876002ca57810f1a26389405b810d17c2070c71881a10232047498b8e0a823b15242338aec8233184405b8e31097a11dc705410f801652bc087811917c2389a08cc6110fca1844025800b021e142c08c88df01de11ec30888df02260124025843b0016043c08c83d11a2e17d42188033023a1f9c23b91991c1a386c24083ee823316640f081e90b3610dc96a81c3023216e457984a11c3504662cc859b1906386c24081188b73345c2cc859b014a386c2508bd282334c5c706410f8096184408c84db0a1615dc2cc81e103d2043c57c81c3021a02dc1f9c59d1a15043e2be810e823352bc71a410f8b32165c28584db194d002e308800b0b3d02e601e83d6801716e42ee843b0016044c01d83d910a21fb44068cbb01720fcc0778119021e474a29dc2dd05590fce08985dd00760f6442587b7021a002c0258ad505660fcca014483894e2efa1f9c1ef03c2352a05cc04b07d2184421d88db084216e408985dd00760f64426888f10a21fb442483f315aa0fcc089804b058202e46cc43f381d2331c6a440b9996e21ec8cc83c3009216642cb94af1b36142c29d83ef07e631e426486f90172014c2ce873f0905236e08985b90bba10ec46d8d3f1b3d236e0058cbb0b72044c21d804b0bba00ec1ec884b0f6e52ec71280ef15aa0acc1658dbb11b61bcca014d4b8de6236c0b74d4981de03b46cd4d3f81da0b0456a41198242046415980e901da331c6cd86a9055a0b2c1818db699a30cbc0b74b7f8a6e2dfa663c5990b2e1a9c26c4cbb821a10ec2fa45b98b7232cea578de68b7316e4025843b1bd2142c089859918e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee48b78c04a29f453c886401b8b96006aad6c08300ae017424e55a980ba020aaadd55b04a956961c583350fc94d569a7935510ee2072005c00b07a955fe2f28ad4aadf03bca0541218c06016c20e804127f249ec041813d041205ba08dc1210006046aab2d3cd0519556e04981c6aa8f180420b862caa4f179c2e286430e5618aaa68c04d1a8f351c10a54798f3e51e2a48c3cb2b512b6e2c3857915b52c062c3857916012a962c38aa4a85745fc3f6541b841204a49eb81c0a36f15e48db42738c9609caa02c68d29a10a9e3aa82a6a65b19b4996519d806246729e5c02f23a50a8e37482a2a6331d2498c53b58dde501263ec60d279531c61c493b4832f0f1c0cb4bc5805652423c9cc712aca14cc63e45678ace2f14ad286d32a4e55bcab880d10f161a3cabf954723725664ac282b32a9642bc84d8f2d08d6506a2b3d5a50da6159a3c8c2ed0ed20bc2369c68d2ab5159eab786412b4a2f14ab887930f221e2ca93820902a6057c03b95ab01c61a3c142956303ea19f433f91b925121b4c2b3865f07ca11f22b3c78b012a35242b393688da716fc36982f505e20e1ca1555ab8eda1d9c17a55a98c0a175a2d3c79b0b4d44be8838f6d08ca44baa0dcf2d205e00d4a0d559d9e52096c8164c9388de11a479440d581aa324a5e2c68f1789559629c8c7198ee14dc638555196d212b45b04bc59baa55943c595a52b3a3754aad95510cc22f1268ac05d1a29569e0a881f4ab4b0204ab755a391ca402c27b84dd1fe140f679e825b2079316656c857d18b1568627884ef21f9567e92c847cab3b05a4ab7559b80824642accc5ef07c9565e02d95669eab118c7aa559584b640daa03c5e5007a501aac9d57d163556462768f44a29f453c2758ffaab1f096412f8f0cab1b178401d8501259b4b3436353f3a7e655ee256957aaadf1a3cab7558b8f3e56263e293deab0f1e7c8b9558596a62dac1908b40a483177c92055498e122e12a96c2a1254109ce3038272978b2dacaa4952c8907120c5e25583872e2d4aac0cb0d163a0c845844b4396ee2d541908b42aaff09b414253f3a7e62deaabec4a7162555ee2538b6caa672d8c2538b68a60f2d4c5878377153923264649306aa5f4d145864e33aa663192464c8c92a5d02360468e32aaf31384279914caaef13e427884df1fd92abe1a08aaeaaeb2ee455b836b17613bfe12f82591dfd40e679c825b207155ce961946aaadf3754ab74aa58af22a92ab8c20d071a49baab7c2852adb03048e555478c0e551c138820d05094dbe14b85e5007a4dba969c5e125a555ae7d28fb509d23eb256ac0ef09d62b52ab4c2f506060bca4b7c96f1296254e1908952aacf181c8fe55658cfe0a12ab1c60704e247f2761c5f91abd3b06760850109d642e2760d09f09da4262734cec11cd239c42748e789d833b0428084eb1dc53b0676184ed1d81558634d86c490bf217c220555f98ea129c6344ae7831e2b9aaaec2e902d9481e0fd9206aab717f4aacc5e70c59555e2ef84c2a6d34da42a2555586721cd2aa9d28b161954b65b58b5316d22d8c3ce82012a5931be2508c6eaaa31b3c447554f96ca161c54e554d98c214e4633554b96d6552629c8b64aa8f09c41428235071a0ca49375545809a01b6017806caa8745fc0b953c3918a00c49e15541807614049104a638d66298aa0dc08704b6506a03ac02f00e954fe027804d201d30f61908396959f2b3c56b8bb506e230f2644c53f24052eb62be8c88959f2b3c1bb836b17592b3e5598369159d4ba63cf92e8aa7b040c26952e9895a4ba2a9dcfed09d23f32627cc4f18a554e6407880323a554de2ef85a0aa6b1e841d853f58bca4fd2a99c4a718bd54c636782f4aa5f1e8434352e5a5ca1a12627c4a7189d54b625392e8aa571e7c974552984021e8c2d591ef2771549e3be878b28ad168612d85a0a9b30fa425b90caa4e34a84a6c9270a1a3076c0f580e6a1971b6428950c5a19611a422f90c4a197434422e90caaa4b0f2c1e48422a85750ac158552385620bcaa90c46521514b3e3cd8537259e0472a8fc1e303d602648bf52ed83fe02842c492ecaa3b0154115551b8d960bca46ec8dd279154661688fe8aa2f42cc38090b4aa2b42bc89f87032279414e7d182c120a54e7610085aa81b303642d44a678a7e4e72531c10909ad29865318a6114cd298e53183230642293a531ca631679544e9db8a68aa2304a493a54f1854253c41af4d579aae01ca4f8c9f113e5543e85a8fab05aa422a9a4d349042d54360bc9206a613060c984835ea8571e4c3c881012855542e15d9078aa13417416190daaa0f0e6494b55058c0a102aa81c6a9055954060618498a9fb16eca7e42bd857a416aa7fd0931f460b148294c35864630d2a68c5e729a153f62de868093e312844f84d979b2e28e42508a36a9f7192c12942ff85220bfaa7cc58916dd53de212842b0a7e102aa7ac09303e9538e8bf94e3004d4b7e45084b725bd39ce29c8e72a37714dc09b91baa9e7175426b54f183c60c52a77c9e30942279294bd29715e546ee2be817b237553b63258250a9d716245d94bed86ea4ec24bfcbed084125f64bf897d0bad53a61b38b0aa9cf21dc42154e58bfa18b200dc01b080d538e092816a85470cac15154e183fe12a42d5542186465082a6fc5c70b9a1a02458ce3f0e8622c29c3c4a11c81) (ReplayFast.packedGroup 6 0xd41e38d171a5a0b6c16f945305c636b46e286990b9a37bc12885e3042a35ec401880911662ab45d4944517292ea619086be955b0e8c1cf8ba906d604a45564d1787460acc5848d0387460e84a118de5078e2f8c66a80351bba03bc1d282151006337e3d882211609328e1d08b0b18d75054a394a6f868250546bd48c38066067c05647bd8bf218522a5c3a107460b6c15444cd8e464bca264c03f1af206d48e144bf8d9e133214dc5f905f2185c45a880f103e08ac003829a87b716642cd840f2c7104862408b6282271a54535404787b637ac0238d231c19011e25f8cdf07b637ac4618dfd0b32166c02385e30bbe38f41ea94af27f2107470d8e271c6212042858c6a808f345c04484bf19be0f6c6f588c31bfa0f0c01a854b0432202c3eb84c92a261ef402a8113008e048471e411382264fc41ea44c98112230c6fe8d3d016e4b5ca1d841d1aaa38c4713845b0a1602ac0688a6f1c350486a8982d72815011e401887b1016230c6fe83c3295e4fe47138e310a16328c08695130f7a132402380550d42002c6b68da10c06340c0904ca3a7e202da1edc4bf19be345c01a854b0bca0864405884f194635c41ed8e0c99471e342cd8ca31c7a52bc71384eb09ba02dc71892f7083e1c8c9b44ca38a0213a4b1e8d3c87b735cc1ed485fa72e231225fcca31c7a178c68b84bf006a152c10c880b0f9a217c0384ca3994612fe2cc859b009a013c25f4ca39a2e328c6b98e0d08c2386a6b9c45b262d328e68b878703d254d470694c91b0e021c6b98deb295e389c1e38ca301d2544c07a963b1a7954d668b854b078a02246b98deb1946544ca9a563b9b42010c6f682e3025a0e241b04ca3806a152c3dc87d3194554d62f8806b1a2e07cc0f0859b1a7a02dc021918f081e386c0738dfd01ae12045244d73806a152c2f288c510a21f64651c0ab10bf035c70d454b9a2e328c2a58d8704b6345a42ac45d10be02e22a5ce3d2a6a178ca648e0d2c76215416b8d170112152c6f585010f7635c22a5c64705ae00e4a8995350bc635cca648e0d078a207c3d8964111aa35b402a804d0a95590619f8349053a3682b1ed43b1c4d215671e8d3d2c7a0f5432385e70d2a197ca64847d2876389c96b8e3109be215470d563f8bc638acab0563d8c2202dc68b563b8f0e1dfc3b7551381de03b4a8955358d3a1a6ca89cda12976389aa01c4ad2a253e6ea018fa109d23e6aa01c50109d641f29d8d403043147be5f791ef2a694c9e2c093b1264e4a9a444c89311111d4619b87508cfb0e9433e8796a5f307ec97c56398c02100a0c6c53f249106260c68188ac6f196c5355635827e58ce101816cac630cc43f2562d831e4cac26a962cac5f063cb16c75506bd58ae19d962984160ef2b13c601287d4856371853d2429581e2109607085158962f883de880319ec200849cac471a9c9245621881e0f7a533c3f514ce1e2c24b41898312009a266c7a52aa9051e26686e7028d587e0f284950ae94dd6294852703d61e2c24e43ada6ea0eb2010c0210bad58763399223092e0244b0dc64508ad586624b84990f1607ac29756178e9215d29ccc49709321e149cc532b831e4caa3a8c38d07791d363a687510bad58563398814ac27178c27282d32ac15846061849cac1f010c8c7560d871a0a0ab05c5ff0dce175ab04c26918f9581e02083e690f321e442b56058d1e1e5aa20c4152881580e3d586e30e6101d606b8074ac03010420895a8a6e31c0c1668d5f23a616d49b855ff90161f3403a55fd84c20a1aafdc05b1ab157e600c926cabef19146bf800f07cd57d60208cc4abe71044ad855f181fe009aaf7c0430bde57b623b83e6abd71794a2cc03128b20f5aaf4c6a10535157e2af84d709a61b9c9d155e789c6236aaf2c07724c9578e0158070a8f3199c2c384a728f157862a095baaa271e7c2d4527d8ce649f49dd53b7aa264edc2548c5eabb70e8c3728796a8db025ca36462380ce576a30ec6230c3a175aaefc6e30e65455e8ab823a9f2f0b5c1618f96a957028ca5555dd85863c72aedc60d080d5766375852cabaf4d4415555d58d5e1aac3cb55d38dce1e5c357852e91bb180c11c43b18d4a1a8c3cb41fd83fa1e7446e83b09b771d2c1b143af83fa0da41d74c2186be042c3aa874f09a1099e05d8266983f16642cb859b183e308425c8c1c9b7336ec6dc81f4907b179c31443a98fe220f41d455d18dc21b7c2eb438b8f5a0cdc1c555cf8f564b1436f86c90e65573633384ab0d0d572e85b90bf09d2426aae4c3390c61570e19991b887170e2c3f255c18c4257028b2c7490e8a1e0c29e888f0d9a51241fd91fe97df1e7c8b2411d8f360c8c5f7811cab8318948ff516583fe12cc2d54d8d8cb6081406182811be657041e58673102a166c34a865322ca571c0af95c30f1e0e8c1d0815d024604a466082a92b92071c3b48d211b1a2cf2ae4c1bf0ece457c6908b3cab8f081494695c58eda070a010c02108ad570e8e193d70ba24592ae0c0c3040a039aadfc6c9111d56f682b82c3217d56ee371852cab7317ac8c744598c8a1162adbc6090f2d37066b086289b1b2cfc6e082c31b1956d692381c2ab6711f4ad8c5ef231d56be0938123074a4af40fa8181264945be2e28238980b083c13c4bb9827a05aa08bc039022e086a5d8cbb9180a2e8c1b38bb0980b0dcc1b48bfc9773)) (q (ReplayFast.packedGroup 6 0x4be635784d0a5db189c29e9602a5cb0ccc9c441b183620bd2963c19f1555494e10193bca46317b432f45658f2e159417152258ec61d6c3cb51df8c121bbca1f51bb865e4a6a866c1790b120dc405292f8a18b470c0e15095894e2d8a7f1d0f7227e14047f1500d8af62ce27e6c57b0b12161457d4f9f80fa50aa7cec6090dc650fa68ac6731a293e5e32086430f2d3d4e9e889669b3b17946ce4e4d9fea0b0c7ce4a2d896628b271bc539166932f689f8fe3224632f48224e31a18a435c717d0c708de3cda711c7a50e712f565ea8a4c9c2b12a45bd4e09859613dc4b94df98f161df439c4dd18d921b342eb4d9d807a36726cfc4af14bd36768ef83d89b0b4e446c28fb709ea3f126c2c4f709f24332062c3a5018a02540fa4b898a7214cc5c44d39a132137c84f4d119fa213c47e64ce397523d942748f7099b3193c1af4cd58c121b8c2054b9988d600dc1eb4b978dc614aa055c0890155030e06180bd08a92e4601b89838bba17e491449738bca338a44bc6732a091ff606196148fd304fc37185410a5519460fd857d0b5112ee0ff94b0872b04f49ee429b8d3a0ae414d41498dde05221bdc20b17710bf62fc947085f752ac52242e7812e194412942e3abaa135a14cc87b0995098e8cc8d0c84af156c26b424385860b4c16b8f94844b089416082d120c108967e282bb1f41088e37295c283e314d4387419b8f5a58aa078c0f11ba21da471b81f10446178ca0a8d8503360e941cf8257173e196c1448d1101a21682111c0f11ba2335471b81f10bc650546c2819b17c60e841d18577044a095c5cc8973172e15ec1218223174a085c9d68803268e3672112c19b282a36141d28225172107c60cd83a107463d4a078c1df03ce0d940788d39038207c40cf8d1083e3066c54c80f105a234e2078c0f10442098c2bb83a103360e8c9d38d9d05760d940ef81e703e2071ca454263a88638ba0cdc2b303363674a128e2304c638bc14c8dd105ce34e41718e372c26178c469880d03e2085a173c19b1b3a509471182631c5e139c14c8dd1034603bc1598039023e1fa440481f127d10a660cd8d9d284a098c7178e2305660b8416f8e371a72178c272956e84c7066c6ce81ed03be098c6e882df2375098e1318e3703363674a128e2301e2088468894431a7200cc80687e9101238c2131c19b1b3a03c411083a107461aa425d82b0815b02240d284670159066e7cf819b1ba252140f8c2591f3d066e5f181df03ce07b40f8819b05ca36e417c8f9704af50546c2822584b634420cdc0f104423444a0a8d8504b6066c1e28e0908ee260c3b68e1508da38ba0cdcd11282a361412d808701e208842f78d3901da00e41598be329a23364020819b05ce38dc44b85e310061ec411280550c7e37e4704841108ee0f8a0cdcbe303da07c40ef81e7074636e417c8b0881e3066c3b480f08337374407887671a2238bc12b8d9d057603c401e85e50f12079c12f846f043a579c6cf880b1c4634e43eb93ff0cd615cca0e8d8481e3095c6ce803d0bca2f8c1ca8e3705861a7468887fd1ba2097c71888031012205c40f88b3106e1afc7cf869d06820a649298245053a0df41bd82fb05fa18e431e826301e2066c7264f9fa82a36123fec2571b3a38dc161803d0bca50546c2825b043a202c42787fd19ab1db471747fd89f63e7a12bc3a10746425471b825705660b5c9d38d3884af509471190951c6e0f4466a83a107460e943fe93a705560aa469c85cd003e095ca4c8d848ffb509471190951c6e13a41e88cd50ffa0b7c6e8825f11b611ac70a47fda84a388c84a8e3709d20f4466a85e503da077c69c80ef0ffa37448ddc2d902dd4256a128e2307a233542f283a107461adc6f686a91a720aaca3084eb05c21ff46e84f9787462c22112c81f0d3a03b440087b1044a468a7a9c2d7058634e49d38d9c9e4f16649ac4895a6a20ac243ac58b2471156625588c883a310bc3a1817d1c7e156444a81d110ea1232760c69b01de4b1a71ec26f23f90d2e1a582b09c63178ca544e27a2d2458410193bd2ab5386e01f95f081c31044a0640db81b607440704e0d83be07b40b64e038af610bc2acc5a926ee15626fec86b26d611c26f7c79b237537ae25792ec9bcb08d411985c52449377625992e5245537163d696309b5b06142c881c69b431e6c2d44d93849e023ca7a42998d3a0d0414c4d878f3e2fbc25992309af715742684d739d8255aa6b6ca6317e1351e20d83e093c3278c4f080269a7b03d4af44d2d8bbe085a68bc0f519cd340e3818f5299ff11ac2328e0299bf337c7918f2908ba3c9a66fccdf212e118484a4cdf88d65482651c45908f931ae08394f326c930167cb906705823f425d4c4dd09ea3daa403c035043a201c0534b95a13642dc2758fae972717142de862a955b17242e0862a94df172c2e1862a927f084460243c7a6ca0702149c2f9165108861d18ca318d60f1c67f8ddd006a0a4c69682211b26504c16b8d03172d08865f183a3058224fc1108b96852733fc01a8ddd18d60f1c6518be307420e8c9d38d93127e2c24110c293052208844b98d46927f0e8c1d28b9105222e4a1e3c3a316120f1c6c98ca317c60a4c17c8dad14de371417282e71a5a1ffc6f780391bba225c401893f17c60e9466f4a6f94de328a1e3c2b319462f8c1d083a3074a0e7ca118cd51bca) (q (ReplayFast.packedGroup 6 0xe2c95c889d10de39048fb45c992261f1450183cb079a269c2ca8a1f0b9237cc9e88a0e8b9324ec4d38a1f02f64d840fd8a170f8a280c2c285d30b82173c2e48a21283a12b4a018bb3115204544228b3d1baa0e2c71a8990934f24ec3e28a0313ce174c2e085cf0b920f341e7932b13b63104a0e89a69883276c9b0893b03f6244c50b87c5140616144f383cb1be6283c250950d050231029b0c93b0f8a280c2e985c10b9e17240528990934f43344c8491392264e743e28a03095e285c2c289e703fe169445187df01464d0c4d3939726e6283a9aad41d0d0d1f169b0865b283a28844cb93550f894e762e985c10b9e17244c853558cb628842599354a6c3285c2888a1f0af2196ca0e8a2113ce2fbc2d193559226129c2468a0ea66712cc343531987920f3c87a850122713f6e1e583cd079e3f6c7f084811fa94a162748f62a3ef09fc4d3411982324e728d0c4a713c527d62e980250b9e0e0c93889f524dd41461bb94c695e71e6c57945618f362bcc44f87f103f615f40bd8561059206a27c2cf8505863e42812d025058641428b9c3b31f8942e61e583cf137e2fc450348fd87960f3c47e499587960f3c4ca8bf11341252e1e583cf12ca2fc44a54a1994322fc44e149e78a62279c4b2853312c5156633385589a7334e427a84dd217144be350808a9e8f080c0e081e302dd35c63308496985b0f241e586950841267e9cb899e93eb0cbc15649eda066096c79949eb93aa4cac50c49e98bca35c24f3c3cb079e30b24f2c25f04b23c424f0c1e90f2d277e6718f4690331b94189429d85f234f4410918d1201022e07a8341053a20649224051811601424ecc7d123361f524e3c2d305a23fd24ddd12f137643c42338f469377118c2378f56935b54944ab499b8cd2199c4cd939713ed265e3348667141e4e5c4d349258f061de439a49018bf65472449c3a7051921d67fa84eb229121b601185cf04a64d721cec57b26c10e2e4368025003a008c00a89df091a0e744f08871124a07ec1c548718a22008c1e4859319450e2e00e8015004a008c4ef886d091a0e744f0851113d627944f3857907151f0676a88ed21e914462c789ee891b0f2c1e69500873b116c4368243132e0e741e683cf13ca53bc33680bb10e227ac9958dcb13de25ec4e389250aee279c0bb81d903f6224c2d288a1113a227c442886f0f821fc4247848d10ea26b49f489e90a2204dc4dd8081234204340d484650a09224e4bd81e313ce0f2c1e785310a66504a438c45b29de279412189970af610bc720936110e221bc4e38893113a2404492935d047a4d52480d1f70ee21942436c2430516009400e8023002a21b432d89e090db2404436497b879a0f3cb0b49418a62568a480c901128207fc1218997079a0f3c4bd80a326864ccc3ed823f10de271c72093a0939707fc06e4941896612a44f6886d866e2792434c1ff0966561a19bc3cb079a4da2121c24304f6090c436833713d627bc2c78868866f0cdc492857d03f64e5c4f28243071621a4436c27f13d921a62e085cf291d0e2e32d917313d90cde121827f0b82173c1e483cd0cbe164c23e424390d221b419b827d12820e2a112c243044925062e085cf12810e2e13e838b0aee4e5c49789390956199c8ba49b9861608e24a0c5930cbd24461e683cf13964cac4fa433790d221b41c5857704fa24444a081f7272e0f341e7809f263228349b992850fba1f7c3f888a325de16a44ec941d26560cdc50e89b906f212f298cc09f272e257c9b99183245524463d4876d2c510e2e1c5827d12210e2e1c588f103f64e5c484857722e7199c3cf84a722e537161c1819a91fb23f45f8890c8e7b07641de438ba72e24242bb85d3004a081c6e288fd07360e2c489879b0db609f44888667094e240c44e88ad0e7a4c6447f838103060d7c156930926ed240e3cd85a30a6e240c9f4890ca6330f341e7873d0e864ebc487438b84fa15dc6e2838b0ba60094156939712120f3448886670f3e129c2c98c712632241c47f81d1121d37162e980252856244c1c583310dca37141c082af265150ae1e583cf17e224349cb89090a6e09f44888667094e562aa0ec79b0f3e28829bbc207071e49ba436c86d10d14a1625484b3141921b61e683c908fa21b2556d5dd1ee927be1e683cf293d278e333952a90db17042e7827d0cbd21a64348675155921a61e783cd10d227ac99589c70732165c9bb8577120207fc9cb89e5283a278c2528aad016a0e943d38dcb0e9224943cb89e702f221b44f7879b0a7243344bd486dabb61b8c4dd89e90a6604dc94285a490d34ddc2bb890103fe4e5c4f2941d13c6129405a842f10d211c4051897a90d321a4436886f114652f42465377a72e2794a0e890113c612941e693d113d64ddca508924a83b196c55654138a5227a29f4c3cb079e4f7609f853f0a512ab69ee89df07920f2ca9284250a862ab29eec9ed12024e5c4f284ab016a01ac9ee89eb03fe037c3ef88a3245615e44f353dd879a0f3c98c8749124a15b42bb858f13c64eb605088d0a72f19fc9cb53a1a65627aa9cbc3cb079a033424f5391a28e441c2749150a6ef06149d0536b8b82173c32f53698ce6125a999d37326664d3a9a3c3cb079a02cc05a9346a34b03348d25359840604a40e25347940a46944cf414586621b941d18315062607bc0a295630f2d) (ReplayFast.packedGroup 6 0x116c4f887f912c60f341e7912b09724fa450347f98b0a258a217c42f12c60f241e683cf21de44843fc84e322521d9c89247f987920f341e790ef09d24482217c9630b0a02ec2e489e7079a0f3c217854726561e6c2d188a30fbe1fe44bd89d111fa119448883af11ed23f61e780bb1b9617243cd89e70b46227c43583cf079a4cac4908979014a11ca47bd37311fd10be4368337085d1fe619b886c885f258c22d80bb0b92279c2e985c10f36168c45088d7085e274450587f90b2a03643a588f70d6e1b54a6b89bf11f31b6c190870c91ef0e24101818311ee1aec4d88129038123de1e789f327d252fc50347f98176274443689630b92174c01285c1079200541e7874b0f4e1fe436a89b10ede1aec1c4812d15b91fe64f38dd5070e0e2c4c49051125e060c9ac442f8b921e6c4f385a31142235c43689630176174c2e0842f1322275c47c89c30ff21d2c3d388f70ede1adc36a870d1baa254a47bc99107060e1c47b47f9938602ec4eb85c908b6279c2ca87f901b123e621788f9120617243cd89e70b46228c3ef88fd121d23de47b838a920702ec4eb89630b92240c2e4899112c6116c1e483cb0b2a24d44848081084a43e430884e911cd242605d891092071d2c4c894d701b223de47b89b691f310bc1e583cf0b9226443cd89e70b46228446b886d08b602ec1e489111206243c0409135084a1654308828111f21c3a481c9e7085e17243cd85a311461f7c47ec98b11f7028c9b948f98716172418d832312de251c09e9510915b02ec2e483650fee22b247bc3231ce522c63c1876e915b25e41c3897490db116c9b540d9848621b2069c3990f32034a05dc0bb0a2227bc2bb80d9115a4dac4f3828107160dac94548ad81b202ec4bd83cf1b96249c1d7c0811101036605d83cf1b96245c05d851113de15dc2e489e701b20ebc3cd81fb2526227c3f89239135e37544cb486f895e128448443af8b921e6c1d7838b06d602ec4bd81771bd623d21d7c0d9017600541e78dcb12f605dc2e485d3004a17046ea86d5025a0ebc47d836f0fed0ebe6ea89e7299a43344ba40d9817627bc2bb897b03ca078c0bb85110b9227e448593470f3607ec6f584af014203641b5836f176601ac1c589b3021a3b920e8c3c9079a0f3c8799101085e12e4503417d9e864a147ad40d38cce22c205dc5c90176034c508898b02fa196c4fe417d8f36279c2c2817d121e12bc0ff87c50b56268c4548243108a0eba0bec3cb1be60a04505838b09420da48f840d38176034c0e8838b0502172405d80d303a2090c4b191b702fa1d0c437879b130a23dc25781ff1c060cdc4c4486f92b621bc4d093e9133121be4f388f50f8b12bc0ff84bb01464de20e8c66d13ce4ae444e88910f8a38fc19b81d08f8b19b42e489e707960f3c4fc91b713f62fc43fc89bc8cdb15e42bd89f883a317244f38a05236e21ba069c65b017717241e583cd079e507406980bb142a28748db857914362fc44e281d10f8a090c4d2866d2c3228323e2c9e706424d5c1b4898e83a30f2c1e791b714362fc44e286db0732279c1e692971272586443840bb81a650744f381d10176282c9cb848d1346361c48740bb8f8a483425386670176279c100952a8177090c4d180bb2606262a3e2c4a70cce4d7a21dc4b929350746a0e85c913ce074421d848d0f8a199c3348a05133a46dc2bc824310df42e43fcc321053d1f164b1941d03a210ec3e284a70e860e642e489e7236e15e42d1889d115a1b6c4a547c5891a0e642e489e7140a46dc85c86db252e21c4497443b8e860e642e483cb079a0f3c48591b70af2243447e86db087622b444e8903094e5864484443b8cce19a4484939711f107460be8743073217244f381ff09662fbc44e81d10db210ec3e241d183a217223e2c8ad0cce19a44cf8a0483a3279c5f7889d03a21f1436d88ad0cce19a4503939713411f164f38bef114622f4259886f0d0d07464f38bef115222740ff83cb079e074443788ad0dae14bc09787f9016602d43e2486f8cce19a43e2d0b9272e26520e8c9e717de22740ff86db115a199c33481d104860c848f741d187960f341e796191339034ea0e83990b920f2c1e7891303a227e4500899b13fa241c8db85790e8648ac06989fa83a317241e583cd079e07443e2886f142a28748db9619143521be0e887c5272e21bc3a19397283a0e642e489e707960f342bd84ad0b46229449d8d71115d24ee36c86db132a477447e486f9422268c487858522ed0746a0e886f048624ec33384a303a22844487858522e9265e95b838a927728744d2839d89420e72489c48d0f8a24ec48989970cce19b44d24997a83a279c0e88a11143a1614250958893230f2c1e786d90db6286249dd41d073217244f383cb079e27e4500899b13fa46dc2bc84a70e8627ec06993de922750741cc85c907960f3c121891313f228044cd89fd236e08042bc874313f6238c069cbf1113a034c4de4913848612343e2886fa83a279c43781d1143a080497441d18af612840e8486f8eea199c50e8201094205f470147c5a83a0e642e489e7140a283450589f7236e12b42bc87432172168c36d88a5115e19a44ce8c3d048517264f387c51406172451084ad142e16149ef88a3117a265c9aa45c98b920f3c4378dcb143d21be3e28a030796244c6f98a0f0942285c2c289e70502)))) (q (q (ReplayFast.packedGroup 6 0x7946dd47c18d8a25722acc1ff0d8a084c3e091f10ab2273c1b18a090afa31c449647c186ca1c2c4a647b984be47623a9c39126b11cfe105926e8e7b084c1088dbe8e1f1c3c48c836b12ed1c3e1b48377123d1c2e109821106b60d740f28785127d1b16066867f127d1ae644492a68cdb080446445d3ab2a3cda2e7c5d50b8630da1b1c18f06c5172633c82788b8317242e084dd09c23e922e4c5d907ce2e522e0d0b71f5a13dc84c4561802a082409393d901cd14563c1877b06fe1cf41af4513802a506a288c5191ced0b2610084a70cce0b22283c26905091416389871f0f2d140e29c8b7e891b17e42ef8616887712cc52d43ed8f161df439843eb896612b452343cf8dc2183a1e6d00b11ca250443a43cb8082020a1e4c0150e9e1d4c30e43bf89ea137c880438b89e213bc26d910487033cdc86b81a11f790d8e10982110eaa0d8a19bc01503d6031c06581731c3605ba164c7a11081090e19d828c83fb16141cb41f18f5633aa08cc7a30231074636e843a8353161c91c41358eda11f2099c877270d00560998957002a04d42a18c2c826b00542a189ad050e090c1d38eba8267255c00a80810a8626b208ec7a528ad0366416880481771e143b7409b8f5a1eac14440238dca0c5a00ec3810fc900564b1801500460474100895701360f2c1e48081084a18449f485c90f36123443885110176279c00e81332572228444f88d70fe24c4c06c886d126627045f6813d136a0e1c150952d0656356418840d98136144400a8957091a21c40998023023a08041e583c90102109430885c90db203648de411d8412090c47b838a81b3172404d8511002a123443881330f361aec08e80d912d104764f392b925260e2c6ea891c81b312e42e486b90db2026c288801512ae1234438813307960f2404084250c2203440e889e7079e228444e888b110a235c44885130a2a1c3c09781d3026a0c6c9528555021a14144768ed50902257a011c01512ae026c246887101a214440e880bb0b92279c1e483cb079e274c49089d7035227443cd929327d20204450889d13aa109444588910db218442898e3b11ce0fb424086b90f81005604d851112ae02ec2e489e70046173c1e483cb079a0f3c00a859312c604744eb88ff035209543cd857903fe4fa4895911b2202413447189d50c7e228444e86d91116224428a81d30aae1cfc06c86bb0a0226ac0948fec839f1aec19181fc823b026c00a8593023a011c2e7935d0712389a08ec09b002a164c01185cf26ba094c121820103060e244b1851112ae02ec2e4857927d24d6443689b70d76047200ac09b0a2200540998a110afa24c2099c5790b0e24d200ac09b0a22172400a813313ce1e6c471929303fe23c2099c5c913ce28445798930802b00544b1402584160cbc0e740158266005425c8024839f1ea41c183bc826704cc4ab41a9813614444ab80bb13a6275c25c93e913a9005605d8015129d036646b888503a217244f383bf01b100564ab801502674fa44b240d98e16141c28185f701b1005600a8025813614444b4401582660b2445089e71116172436c851503a6227444885550aae18ec2b085010d721e6c09a8137039e04bc289889f0fe2235c4ab83c90796009400a81f10c2228f41f540158b921c0c00a402593ce0f3c899848110aa02247b2401592ae0f3c00a841f02be3fba00ac31b03a2009400a83cf035204b419b94591da90cde24088f507960f34259895f066e12644e281e5288d06a61e583cd079e3f847ed8e7102d623b40ee80d7093206a449745618d6e17243cd89e711161b6428a812f0a26235c442895707920f2c1e683cf21fe1414086931909020fac38791030636107c0b581dd0932257a1f5c6b707920f2c1e786110e0610940b48d728593227444889e71142222c2e486d90a2a074c2ab873f0aaa18ec28988d707920f3c4858931059243d425984a9142a0cdc50242c98b921e6c36c81d113ce0efc2f083d3109221348cd8801116617dc1f586c50e1e110404485608267227444889e71142222c2e486d90a2a074c2ab873f0aaa18ec3cd851311ae07441df870b0bee04cc16485dd25320f4a164c3c9079e44143b391008267279c2e486d91142235c3cd888b0a261c2c2fb889d112214540e985570e7e155431d888503a20efc283850301b300ec2ee92aa8137255c0e880bb0b92279c1df83c9079a0f3c4e689f90ff24cac33693e913f621bc36c80d9120e07fc47188a1111622141648515125616540e98133026a44047b38037013e026c3dc87b1115a1f4c42490df07ae230c2f0850681b3255c0e893e910de27ec3fc866d017627344f388fd0592228495c80d88593074405d89cd03060e242e486d90ff219b43cd89f913ce174c2e083cf1116221446b843b137a511c36a89af0d76438438682c90a0d23f64ab81d1010203442e493e913f61b6443787f90cda1e6c1e783cd0176273499589e707920f2c495859515e6446c8808edf1142013c47688d70bc2177438548f79baa27d2437c1d113f2458c3fc486d879a0f3c4f547f983a202ec1e683cf139a4cac4fe442f81ae4e4a0e8c86d085e0cdc22d80bb079a0f3c0e887f9265616549ae886f0046173c13f82528ff312844e841d193de10bc3fc886d066e258c22d89f10942282c47b845d27d2074247bc9ef10da10bc19b84a11416) (q (ReplayFast.packedGroup 6 0x237c6a184e509f634dc697841915dd25f62788d3a91d31a6434d869d24f2366a1f9c129287604344c080b7131623a44be85ef131a0fcc68948e98aee23a24c6c5970b3632640f981e127de342c07384a91511262ea1d810d016e343c2cb857909b613942718d131a3e340400585f102c2087c67c88f316720ad467a498193020e3c3b4869503e607844c5828d01ce3aec318498b8d2a07cc3bf81e10f1a0a34073815f02ba1cd24bec0b712fa25bc2bb80b711d211dc684498989f6379a4c3c723016d261645187df139526062bb81e103d2071a221c5970b36110c64c408b84b2022a4bec5491a1d25be2cb896f16de15e45b948e983c207a40e188e912f7043405b497985ae38b24bbc9771a860b0c693497785ae0b046d4497592ea161c5d6497595da15e457549718b9a16fc32f496fa62e25bc233845f1a1525be702846d1a11012e026804f009525a634d869d1bce52ec6ca49678a724a4a4b2c3330dca088c39c8603263e47f40b8916723e5255e18b831906560aba3fcceff1ffa096c781451586521454a7883150ef21fe24a9c6972c0924be32a865d1231245604981632b4d23ce124822322d5230e31f89d9015921361678ec08a53179401e84e92949050e49781430a51206e0c787551d6a0d7c17391e126551ee613287752675007600e88c31289007640d801d0636254c39e831f12da1a5439b854312a90076479881b12a60a441b187a7109a0ecc00e893d0f72255a479c95306c60984148821311e624f448a8283013e0ecc4b1cf3305863c5a4afc2d71f25256e37187348e7b084c107873c92af084c108901d058640ca344c79f0d11254e3b48290929f239c0b6406180ca01824a6c0a10fe9252e81082b5076640b24a4c9210385251e10192870381250e157915e927f087c93b8603001524ee065802692730cac9c44937872206142c89358926b0ddc8f849338406078c0e0493198fa126c311474d896607fc956449388ee19142f78601081e0f8c006800f080e102422b849312461d3434987970f4a18a2497c5271ad21b9c15644cb81de132a496c78b0efa1cca30dc2c7042d158609185608c33186c2d686188d7300b403946058c0a56da0e8c6b903a1005600a8f9e925700546e84929802a31aa493c0151c35008600a80208e9b00543a64923802a582a0c4c01503110f1e00a83c6924300549b2491f802a570248ec01522c9246e00a95ce92330054ae84917802a56ba489c015265d187600a861c92230054aa1490f802a547a486c01529c519de00a86768fdb00543f64079802a01e2485c0151a7d242600a93d4920f00549eb4905802a4f62481c015264923fe00a925491fb005493148f7802a4b12337c0150cdd233e00a88ce91eb005491341cb802a072a478c01523fd23be00a918091cf00548bf4027802a009a2ebc0150bad239623c931491870a441b182612c1922b63b4873691130204a0f488583ce27820d4c1fb03510efe27883be828b1eb40a241478b8e051a43ac20123dd21c62ef945e8d5f1abc6bd434b820a0d2a437c74929950dee197837a90c3177c3834841827657923a8c7ad0ea120062f596208f831b7cadf454b81fa152a387c01504c20d8c95e470b870a4c222eac4f92af10ebe0fc8bec852317543e083630e1e24f411f8211075e40dc4ac84a111e60a443858d8d12b91f061b1870f127a08fc10883af206e12bc4ac85d58cb60a46400870f075e1c2c1b1821304221ea43e0893d047e407c1488860875f210438583af10de164c9f281c9110221c42ea815d26ed21c61098211254227222eac3af0baa0da44ee43af875e21be2ea821104264a84437894d06d22542437c86f10820a044b584ad12b10ebe38583af1081175643885d50b8617442e5897c90e32104385887113020ebe2c983af27c921c6385886f108212b4250898d1b1a261a437c93d042221b612f82591e1d07f625781fc90830d8c420870b10361e9c387893d06da2186ad289448e171c2c49e481babfa0d8a385c70b06c608fc387470b927a1c2c387c21304224a844a6470b922a0dc4385836304c20844387828512a24ee41a3883b12ce48349a7895d22f225640528f0a8e1f245438787c18f822522387c21106e2084c80f82911baa2512385c21304224a841b1870f10c2248c477881b126e21b46ea870a90db0844785865b014624a240dc6690f3e48bc40d933290c30d8c130821106e23c2c04f80a5120a196c143470f84260844950836304c20e9c3878f0b0512196c81b8861013e02944824861925212bc477485590c20232426c36310830984141482d827a0c62400c36304c20a123fcc1db07791f06109820f23751ee611f894c8e7b4a6c4a4470b8e161cf44bb8379123d1cf61b6836f12311c2e4b889a906e2246a2acc13f2bc10d8e4a183630ab21f0425488f28ab31b1413f895d094e25aa1b1c9430ab21ee4479827f018224fc49e895112d619843c2820106c625341b488c886c70d8c385873d12ce0d9448a857d23e11ee613d88f28ab3250c2ac87f90d8a25744a8827d127a1ee44b547f98ab2250c362821112ba254405a827d127a25ac3cf86670ff20e3c81b825b23b11fe649e9233122915662ac89430ff21a0c1d380d105191fe63e080b512d61e8c49e8369267a196c4ac455992861564109820f042225ac33a894d04f2) (ReplayFast.packedGroup 6 0x934667804b00d907be0f981e103de039c14784591bd2385c66d808b008e344c21b94b31c1510de06b8489049a022c023859b08f610dc53b8e390902178caa291c08913344c04580470b2e166c23088e51c15116670b8cdb049a0f442f2842307d24704aa280d71a250a3e66d828f07aa166c70b811303e60784073428f849a166c024804b2796177c036880501a21edc30a8683091107be005828f08b233940f7824d0de61c941ea80491abe263401e8cc30f7e333a0f7c1ef03c255742fa445983de078422c816c8f7f022ca2180468b3f00f42cf44598116011ca1d8cd70d3609342949443199d0a3e005828f08b117d61268b3d0a7209342cc8537184d0c0e2df862a851f1bcc126828f0e4a00bc2fa85b90606178c3df89691c561b0a3dfc6f30e4a0c0c2f1802f049a4b32181c24d1be24dbc18188c71bb116e62dc87bf1be2350c26e943b1c591efe2dc84f509be38a469746fd849a387c6f885e514fd17d60458047288617d2147c6f3127d07a60178d5e816f14dc59e400b83de0784005810d02d5002e665802f03e607bc0f081e91a521bf46dc80b71b5e25dc6e1800b0a9e36c46da804f051e01bc06b8cf8851f09343df88051b79002e12683d500160a3c9e540b79a524b5c05b8cf892ef50ec6db869b049a14a249fc02f049a0f540248d5e9137178444d4877849a34d47108e1325a6378a3cacce519ae13a4667478783de07840b946fd83de07842988172885f166c2cb808b008e23946ef808908b610bc6f146f58c02108a343c5c70da9167e1268ccf2442339221cc5990e5e10642a2424d918e09321edc02f279e485c343428f8f921a1a126c96f0116011c2cf828f1bb20b446a1824d1c720c0c1ed94431be10f6e26e8d9c8607097c68f424d9a860584126428f849a0b4c16b8d2b0dea0b4c16b8d2b049a05742cf84df05a610e40f9859903c233341478dc707b6372467e8dcd01ce142c06b8a86851f0b4c16b8d2b087233348ce88510f9e0a3c6c8824d05661e1c0f4868706063542343c02f28fd10e616b80b719f90c0e181926108724e9a2cfc59f1c5a0b4c6e7459f896e52bca1d859e849b1bf41268dc3118e0b4c6d543f3808604b2126c6fd051e363c045804703de1e34126800b043e0c5c8b58876849b09340f781e107e509362f486fd051e363c35482130566022c02387950f0e07bc3bf81e90f1a1dac8b58ded049a0c5a147c28f118e25bc34344598b322e2422c424d849224fc2eb83610e4609344b246fd92de1bf243bc76b10ed25be0458767008d1bf60458047059a0b1c37e48c9807e04b2463c08b0eda011a44dc2c5289902168cd887b010921de43b8d29058e34aa43bc2cb05a236aa42cc50b0d4221649fd46878d0e376415d8da890bf0e3c14648318c0618b2309c0490c251b7634a924e8d43142c8e8468785860b4c6c8466d81ae217a2cfc5970b3225dca4e89791a6d153e2cc859b082658e2286cddf299235f2244ca6b1c2d110e6de85e5266e0f4a1f9c98b02dd022e04583f30b2e110a22cc5990a062e12221caa30afa2e020ebd3f90be207bc2cc81e1231e1514021872702d5022e1f9854f03ae52bc4b781f303c2166c2f6865b0116110c6f384771a1e381c70984811bee0f6c8ed80b701ce33242068a6a8887075c3b494af0116373c2f683f30f0e1dfc0f081e909fa13bc69b8e2502c20ef4221835f0492261c68744438b2e15e42c38adb15720da4569408b92de19540eb876907e6153c3c381e909ce136c271844308b2004400f898f01fa0d7c12a84891b8e377c6f48d951afa058444d86a10115122624480b707b646a47058e17090237ea22cc4e709c6110c26d83f30a9e075c22c8489016e0f6c2868d351a661204698450da7e207bc0f0804325ae04b417481728913344c67492d70b3d1166271896f0cb60fcc2a785971bc6129c580444383ae1da41f9878703d2532469183611afa371c6978d011bda09740d28aaf1b29075e2cc85970b36075c22c8d23003e134c22184891c5a138c6f8448989ca2622221c96f03ae532432d85970a1a2f6422184888a1b0fcc4b7865b03ae53242be859b15e22bf455b84a70913360c12d8d0a83af0fcc0eb84890a1a153c240866d0af2161c2cb8ae48a9f153c2c086868a1b3844272850c8d0f165c2cd858715e919b633684e509b6138c7008e39081a37c2286ce0728761432336c66d09e213ec286943b1c4a37dc2068de68cdb38b46128e008a9f165c2cd857915e912262448e1328763884286c4ff12f912262728e2083af0fcc4b785770f0e1dfc2cb859b0ede196c1b2899503ae2bc457d8afd0a9e154425386670cda31641c18ad10732166c5788667094e1e7c2cc8af903de1e343438633117e1b6436e883115fe2b2c1a283312735075e3c3877f0aee0fcc3b7836512de196c2cc85970b3615f40fd8ca71932110c655879f0cce232462c838318920e640bc887709124ea445281d70a1a16aa43bc5970b3632644cb88c710ee23849968a8904f62faa4cbc5970b363264333879f0d0d26564b7865b132a15f42218e04932b25bc32d83f30b362bf457884a71c09264633384a70f3e4bd49009332930330a42be8ac487e715dc0f481e107e6070a4bec98112f9263e46f84e509b6138c6a18d3b235234ba4c6c0391abd262e0f781e10e464a7c20f816a9303))) (q (ReplayFast.packedGroup 6 0x245694d88fda76a135229ed3630d4e14f436a48f58a5a56ec98248e98dc6150439a48e5863a37d246fc8df11ca3fc427d8fc891cb138c2728fd091bf54ec7fc48db8e960e0c3b748d98ce6205424d94c491a7033491148cd812607d2463c6e52925226e2f182c12812234c4068706912b1b8c29e873880c32cfc59493f71679002e00580608c0b002c302488d80162452249c00b092521de00589528a0b002c28248258016575a062c00b0189201e00590c48f7f002c7cb456580161592171c00b05c51ed600592528f2f002c9124795801646ba3c6c00b27651e1e0058d928eff002c44a467d801619f2264c00b09911cee005953c8e57002cae946fd801631e2349c00b1b81184e00589168beb002caea43b180160ec22dcc00b22ad167e00592e68b37002ca9345998016576a2cbc00b1af1153e00591c28a53002c663450d8016358225fc00b0e7512e600593508913002c9de41038016040a242c00b11f91166005935284ef002c13b44538016236221cc00b24ed10de0059192885f002c39543d5801623d21d7c00b23650eb600586928753002c8f4439d801646b207cc00b01f10a3e005879683eb002c0fa424d97122e120fcc1f906d60eb40d541f383f20dd41d483ae83af080c6a5816e832b002caea93308223246439a40eb96c62d845908b4b073a2d9a045c49b1525012e005820f0eae1d7c32a92770bad01260758195023d011e3009440806f16cc220400b83ae002c024804b08d600dc126808b008e179408883d710a2203414b825f0eda34aa088c8c70092012c005846b049a044446d825f12de50ec6e7806f1bb104460458047287601242f2804b001611ac01b824d02220f5c428880d052e097c0f9876b1ba613746e741f38222022c023804907a216e43b68dd28017075c024800b03e633a4a56815f1a2507ce0eb804b0092002c04580470b2e166c2f288e5111a342497b845d1a0a0f4c24088492332466c260808d19da57ec67841d78b36165c045804711ca0934024804b12e6501c280845d0ece3842088c15f0015012e0888e170092012c005841f07aa17740af8436809704442cc804b0a8a385a025c1110016012c0b48e16809701241e8800b0efe1e34025873502be075c25b8d3509d621da0ebc00b0f1a1dfc025873502be1bcc2cc859703ae134434c8d3500920934aa08e2083af01241268e2d2b1a34da025c1110092002c3bf878d00960f5439c85dd02be0a3c46f404ba95e09342cc85970e4638940258c0f182212e46064111822201241268972822301241e885b909ba52bc709404b8f1a12fa024c00b0116011cacd808b08723404025845b085e002c0888de9296e376c6f181f31bbe12040eb896f1be2093422983d5111a176c019845901a212146e3848904b635f4323804904a20dfc1424489a832383a242c19f04be201a024c049022225bc6f8824d0116166c13d898d0e060a7c5ab44599bc610bc00581111bd252dc6ed81f31bbe12042cd8b7b096628e2229c00b022237a4a5b8ddb1bc607cc6ef84810b36107c5b14439801604446f494b71bb6378c0f98ddf090234042cd800b0116011c2308c5f083e22340868484885f022c0238695111a043432d8484878305a417a41f3811652cc02341d7801604446f494b71bb6093404580470b3607cc20f8c0b03ae378a0f9c1f31bc6002c0888de9296e376c04581d7008d07ce1ea81111bd225bc6f8800b03e61c0c41241f3849a0f540248c1f1bce50ec4c68d2e83df171c2df862c83c314dc607411192de16e42988df112d2002c035824d01161dfc2cc878d0b3604441ea87310bb61c043618c9d0f26233404087b722da184c05a874c8223378c2cd800b25ee25bc04580471bb616e408881d7890252cc6ef41118a62002c126877f0b321e342cd8c1d192e31a429b95551971012e04480870a19002e0258111197e04440058ccf12de0934a03897308b611943ca845319a5002e0eb811100160c6c2cc8545197e10644bd928283af25bc0eb86f30222002c18d824d0efe1e3467287330832333c0f0943b2976330c474954083c3044467281e119ad075e379811100160c6c941943b19ae075c39192d719ca078666787950d36167a0ebc6f30222002c18d824d0efe1e341ea87330092075c6af803d199d0446005831b0116011c2cb81110b2a07848be928283c325bc017824d03c236f440587cd03de1ecc37e41ef849a25cc0378501049a36f440587cd0bca00bc53f87b31aee50ec6128d3083c3012c4b7800b005e09346f889690bc6086c40588090f9a22cc35f870303c10446126845b280e04446f1824d08b6501c088896f1be2178c0f780d71a0107be126806d2a8a013c1e041e187aa153c3d98dda8223022c23d804680df1a6c294404b80160c6c3c3400b83de002c126808b008e012c0b0940708b61212025c1ef0016012c6d9843902c234ba025c1ef021a11642448d010b36165c045804711ca377c04483c5005e07cc0f084851bc6039c06b804b07aa153c6ed804f090229f4217806f02221ed2025c5df009511662fa810d08b2333c244c08b1a4a011a22cc5f5197e0934045804708b21224428880d052e097c3b68ccc8beb07bc005816119851226045804713d252cc66944598a0213ac67294af19ad10de69a828f849a2b5470994af2976388444d8d988097) (q (ReplayFast.packedGroup 6 0x1ffa078c46f08d6386204cc07d0d2a09fc140868f0d2e039407187fd1ae2243c03b823301021db43ae80990dce03c42a246e783ce0e842b980ea81e3195c3298c410e5635642eb40998eda1d7403e827f0502039407187fd1ae201dc04080990f2626ec5b04099921e1b9c8ca80990f1e088407880270a5632fc67f954c8dcf195c32986970d1e079c3738d738e5657642eb4d71810201f4a0a89991ac7561466f8b609ac340c412d8f309ab31bac3074d518dd62be2649cc93216211ac79746e78d2e1a3c0f388850c0a23dc373840a9a9740ac12d8f2298170e8c34b868f0ca6302a6a1cf6304b6412a69fc3a103e90196032813f081534ee2ef89e69a6f53148e54d2ba1a20cf4104816d1a56039a69ac25301264652698ce451a623c32699c03d130534be2ef8d2e9a6300c44f34d2f805e499a695c125008624124ccc21100ee05440fa878701262662694c0812b092136129809313c100b6016884c9a4f0b344b94d258bca4bc225ac4c1090212d243fd46510fd03e6473802701f205ba601c29f1805348e5aa8b6d23da2c8a68fd52916a5344e08c8b529a1f2d4c4c78b4a9a172cbc5a9831d168131ae1d0835318d53426108814d01f2010c0fa80690126009a682d52916a915a60f1852f0ad2135a327c2510b8a193c682828e86ab0d541774d0584a21e1c2e6813f0de10d661ac88849a0317fc3784cfd80d2248267cc3b109720bca67ac6530cae23c45f64cf18f561d7432b871b193933b620c847c99d70b2c1668fe899d32abc18a4ce5955e4ca266dc0432b612ee6049939e8b734a1c5dc85b899af024c12a4cd38bce197a4e4c9c9249d333e28691fa999b0ec436a4ccb956e3fe22dcc6030b712436095890c9993191c3b489190eca1cd2663c5e70eca1d743494cc38f161df439a4cbf924e1ffc081474f87420a3c1d4874e99731e3c0f6852c943b28743c34ca7a12e1c0c87e4c9d92321cc264cc05d18831e9c620828e98f311747ac4c3d8c9e30f2635c1f518b304044d74c49a776191ca62888c912b1eb444a4c418c0a102437388f6987b0d441284c2f8bea49b2616c44b1029309e3ae84068a4b149424a81f49593027c56448c78f5a231a281c00b08110936281824c984b018c11941c3840a070a60fc7a718221d7421b4c118cea09841b183a5181f194c3d38c0b8cae1d745f6caaf051d2fae2b38392865b1b94196811c97cb1e942cc4bd98cea09841b183a50f5624641474bc386564ca25d9c43904712eb61478439155e08e25c4c30b051d050e8f0814296ff13f446f4aff91be140456e474f8e9e175a57dcf270dd6175a57cc3fb0c1d2bd633a826106c60e9432b89f295e70e94302921294fb129c53e4af19e9a1c0c7a544eb89d614047b54aef8bea2bb6081926c95b73bc477e84e91de92b5679687011e612b4e56984fd09fe427a569d09d0a02430a565c4fb1f612ae628084ff220d2ade27b84f909e6442a203c605080d2abe37686e90bad2a4e1308363074a092c1a788e703e92a3e3ac828e951306242b94a878a3e4b02541d21115051936326828e950712bc5414a458e2a1c8414748078406201a51ec6470bad28e61618f18944f12e45a44a21869e287e049854c943b0d3c0fa472d8eba1d94147471b8e361cb41474a1b985e0c7c62a4a1983ba07ac4bd816a8a4b019429240cf811e033a505ca0b143243ac38290e494331c0c38490e6942f080c0e04a1592321cca508c0a50146289a507c14f02b607d2506d46f1e51282e84990910e02423214dc7030bb60a6a504c60f11e1281e04a946a9373182c4dc4a05a06e118481a4a03843e2f8c25c830d0f7e175a477c239124223bc0fa4a0183ca07740e249fd8f061de439945ad806201342d649fb8f9e1ae221dc43b185516b603888ed0f8e16b4a4048798d0651a225ac879096927e62f486a9177527de101919493eb424c16b8fa2936726cc86d49f392320f524f8c75f076127be2ee922893d7058c0a881f493d317745f28b9893cf01342fc947693c3054c0b281f4875b1eac3a5865712320a3c1d689dd8ce2246a4edccc10e6e27662f6891893af24840fa49d581fa009a4e9c05728b927460f281eb0215273e1908b3c9387270c52249cd831215c24e4c75d0a1927169d1899c801300cc3f587d7001108566b18214938712a45df49c18bc62a3a4dfd3db282d26f632394b8815700d405549b78f1e1e0439a41e183c22cf24dac0950122153a4d9c2d71f7926c616b90e6935f12e4156462fa372088c2ff862e935b1a44a7249ab8ad222124d4d13320e6411486a912f22451f9e1d083c9051d047e07781a1006602143f3811e934f038c0fa49a59c9a0b5c16090809347268c16582b51f31268e7d582c120a9268616082cb20ad267e60984a7181526765e385371785266e0c58999830e009a4cbc7350dbe0ab2292c5252719265604a845692530614494498f86d254a24c6c90501cd262e1028989a1a205b24c3c3a3027a07d24b2c3330dca150c3d28e230e6a1884312892b07aa19e44b2497d9d6a298a4bdc12502561c3a4bcc209018207d24bbd6112b5900560718097002a36224b7cb69146a584484a49698656544228ac2a106fe14524a9c18903e90f4e2f283d2927f1c3c13c491784d20b9a031c06300be07d2336c03108d619b226cc5db231105069e9814109b1) (ReplayFast.packedGroup 6 0x271629889c493171d5c4fe4267843e31f41338df316251c664c38095121117061d085c0823b1a5438c811c91132abc30745178836566208ec65b023a14c414080151622554c2c483911529047632d8889023a03c4140801513162c3c21483e9161a2c7458493b90db620fc44582091912499458b812f0a6e145a4c5c08107c1222632d811d01e200543d385670eba1da4444842b04124994921920303da2674281898a91131e9c32b8653002a24f4444887715f6020464c899d13170a0400a8df32982561450248899a422c7208ec69502391b86868816a823b005449e80f112361b8408e4719802a24f4605443997c610e2078c0f102c205a44c5831b0502196c329876d0eba32fa078c98b002a24f4140871901e22a8a3fec5390fcf14dc5eb40f186560b942b38281002a24f44c5871904121e9c18d865b0ca6195c3b6875d157e03c414787fd15f637cc4ce87e681e3383444480f08ffb1d7400a893d19321ff46204abf8502020465f471986720e4c1d087190d1e194c3b48cf09317005449e82810722262c551cc0b0679262e4c585431b1a0a0400a865b0a620c6c3f34a05a68a2ed24c5c015127a262c483815d2b8d262e2b0898a875317142e686f10751140e30285028fcf5304a9747198f561a4438c87e680cb10a4032816c9333176c4f3490d987e0dc456c484da1f249347a447f993e64aa200ac65b002917064cd89e0868f0a440e381c9007e2482102c25f04b23c4a08fc4e7023d0396846825f1e59030e2b0928c813322040e2401581ca4c6c00a888101ca17bc06183a30d2e1a3c34a827f01320a0414882050ca633d45578d77097e21dc3cb93410eae1d2498a83470ff252d4ab485c106e60db41bc8acc8b8317041ae87ff86e22b023fcc60f15f210340f8824d13c90d1e5ad81e0840b0a44102807928860702072c09904fe1a3c32980c30522195c55784bf074621dc3a48281068e005486880990d2a09fc347865301860a4432b8aaf097e4d041d1879710ee1d2434b8cf505021a0c06884251aee31f498a87f9062e0c6c0728e312b1e097c12c85e51a623c52072cb23169a08fc69140c38412194c072801504fe0264140888101ce4b24061925d16c22d2c5a98b21047e0da45028f0a868f2d2c5a98b21068e2d9a327c2f307ff13541e640e5802a482c00a864f15460264148864f0482005432b8695050210ac21285310ffe1d243ad88f11aee0ffc98a842b0a62082414890d101ca039c9518061017a24323ffc29104821a5c347828f0c0a23dc35683b10ede457c1778577165a018414f464f8cae005404c82810522193c3ff833d109a1d5c695816105e60f9c00892be909b02641408291002a193c3ff833d0636195c32982090d2e1a3c1478afb109a05846c183e71102039c2e38011251a030ca618595197d213604c8281052234aa3ffc2090a8652d44c4464f8636005434b868f0d2a02641408d7108561094968833d0a62360c6bb86090c0a1e5c3a4931501c917065ff8bf927a22fea1aec36906ee2afa120c6570ca61a5c34a8919142a1d5c43b422186c2061c4d7835c83c340ec12d8f3a81cb0a4403c8b56802b1a5c347827f01320a4407280e300ee01f404082410ca6195c4cc8015074604f44c38cf5155e33943f685c7239212fc43b91b9193e1d5c63e82f502be51243ff401581020f8404c8015282a08846ac8cfb04b233ba00ac9990ca6090404083e100fa038c07286970d1e09fc04c82810522078493e8015109a193c69a927106a631ac2a795ab1a524c2c66f81950b8231820f0c27f26022664329824101020f8403e807718b21a5404c828105221a0c0f08d7d1a52337c6b041e18102038c07286970d1e026414081f524ba27848ca854f027227943bf82ed03c22cfc56790529333038c072827f1b0e01f4a0a89989b0f05a404c89e501020904aa54d838cae1a5c347829111e223dc14786ad2a351ffe04c879313c9090604083e10d2e1a3c34a827f01320a443298657123233fc25f875726820a3c1108d5904821ffa6c0c755298535863fc8d611a66352a4f2c9e52071281612d8a049afb06244ca4c5981c6039434b868f01320a4403b807d0102144c48383c7130e071c0ae876718b22cba6bdc01f28d53166419915f074231642444d7985e64efc15840998cb602626bbc3f71be535c604085430855117e236845f08d23d026b1cf4304b641026accd5908d62d826acc25b1b0102663b6875d0cae194c04c82091ab2039c0ba920b1102030c43b8573123225647a9895c9ab3195c329876901321eac34a808119fe255448c4cff8e662f0e0b4888e8133196c04c40eb85422f0a04cc28104120264075876d0eba194c44080e702ea302c061895912ba15cc7a940eb8eda1d74329809901d62a8c18d833d07220b9465fc20921a22204073817502da030c298857316ad2d6e7e6897496af243c14f8b5516ae4f445ad4aa3a1a252d495149bb84b6411a487c90f153e1614551490f8b0e53e23fec881001503ae34a87a704fe1db43ae865304120264905888101ce05d405f80c30ae61b9c6b1833d070e03aa373c4250c0a53da04cc0990102255460540998cb602044aa808107c2026403b80e301ca1a5c34782810eda1d743738c411be651ac98a801f012a4b0c8ca8c2e8dcf0f84078c2212b0a2d840788c9302ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53940784da9813e12f26ccc7ad1b313676300862c9b3717fc3964d998f560a326cac7af0fc9364e84682d3217d364647282ae9b1f279493e93b71eba324e12f90d4905320a464990968cef19dc24b4d8d89662902142c3a505070a141414d899f0a0b0416b90268c931b9432444e39f963fac2718ff289df13bc55b4d87a4b2126a324c8ff0c91360e14f8c509aff4afc3b74cfb83420022237d05d05823ef222fc2d32a310eae1d5845f08de33ea6bec5e70c4227ca6bbc5ef2c0d35ce03790d29a7f3bbc2308fba8c9334fc1ea40218c9200841fb89aa850b00541424d7189be3d12673d06521fe43c4897904281eb03d401a8ce69ac31d7c3ab8bec9ab319fca8249c9a8da126a237c46f1ea915560bd8554837b126c96041b7837a06dc0fa49b78eca27223c0c7590a190a5e16882968e631e3c3c0873091cb040447248df9aa223c2307c6710c1d144e28988df09fe26da69fc22f079d26ae32484508233046460042579afe173412b4437935610da69ad5030d5234c608281011a7e0aaa695c7a50e6534a6aa392fe84cf1ea4133464da9be0ec2324c6490c99348e1ff89a49a4347ec3d487570a19344651984b316751abe357810a99f73d0c23390ee99e312bc2568a3e89572db45ba84ab146d308e61184b3094e2962677cb33094e2cea675c599176533a63e088ff026533861ea872d0521332e60d84b314ad1a2e3458d72998330d41734bd1807a2f4265fc7a51429327661f8cd299331e943b74bed87462fb2573d0d71ebe067c7f242a185422b9a63ccf6d033e3fca62cc591039131562cd8cd2987f17142de862c986b4bfc8d54bd1806a00e477841878522025c0c392588ef31e0c3bc873087d70fac5e846b58f161e1435a86768607171c1814c2189c6452257bd4372191061e0c3802682671e940994a2f95ee12a45174bffa7c2385425993e097f719dc24e4bf980aa4ec25efcb75096628da57ac5ed0ebe1efc32f4ab9a1ce3efc27f90e292cb159c396495785a650da461c3a312c9012e32e804a805b13b401643c3827a255a0e7c535039d097612e88c2866f077419b4051878601421e3c291078d184e101861286bb0d74a6d427f8ef609fa1aec37306b9247e27c8ab88093194c57a40338066012248ec91f1239030e35880c28a771aa429d4979874a25e246dc7a911b5259e3cd896697bb00f49e74bd7882e589a5dbc55b08ea16f422b801f0b7e135a5bfc6570ca6005400e85d68873087c21c4b5789da3b020c3c18718412cfe1cd8dee8abf0dbc9934107820e157a596c2032b69166e320859a9647291c5db8bc90952046257fd0af1e5a11848554afb85a20b4c7da44ef89de2bea55bcaff156e344257fd107221213fc7e54af995f23e942709098911b023c4464afb89ea332a57cc4dd09ee3eb256ecceb27d52b6686d90c70a023ef2560d0971f56140485a4abf85e20d2c17a4aa38522240c50b4a1b99d2083c18844659c5e11b42348f3488bf0eac8928f5f08ca43e21d5c45f075526de2738b7f220925a62e2801723f9244ea6a89129213286c18e8c349053324c414846d1e4523e64f9892b136d23de495873491cb04140fa48a585222412426c7ab0e6520ee09f93a30f1e35ca414cc93213907e63ce81f88ffb33847df82c120bd158662a853918a1090612092488a272b7457f92b111bd10de08182e2875721349268c78872b156409f854125ee05ca1b3c6570f4e23dc4788f26869b2bec1474281872a0824031897923f909fe1078783155e10da120c78315f504ce48c8c9d01e31d5c14740c3869a0aaa04cc7fd02dd01e603191fc802b005413f828100f20d94586809901862a541b5837516162c1c329856081870d9449e882901862c1c0c194e88133005403c8281161a2c2449e80f1152a0dac1ba8b0b160e0e840998b1d06421e8c96c8843114a0262099c339048103c600a807905022c34584827f160a0d946c68b1301e22c1c1b3831d16164b6492f881b10862c440998b1881e324f40948513075624cc93a853106360a7c2bb80f0818708244c380e3018520a609e851312d11fa61d8937c8ac30a8493843f3978214e45e343ab8412144c094893302d9099e3a4828e81e322049f2409992ce2c5203cc015161e026400a8267163a20a41408b0d0f3a03c449e9553277215dc42188a5162a259c03c8a9484cf00541338627161d099e00a8b0f002a02642a18aa281331a5418d801505022c341f98b1d075620ec9068267108622943ce820911f203c406885612aa615dc4848161162a02644b38a948ac32c7429c8b1487e70ce41998015161e00541408b0d160e2c24472883b241a099c10488f901e224f40688d710a86242455f8b170fd24f9c07f856107e52afe00a85331629242675c90e52aae401a47cc01501022c3a3fec72305e90eae3ce83aa8fcf1f9c3fe853317bd1f9e3f38bdc825704ac092802685ff040c26b411d830e2422078c0f1002a0bfc58e8829023a2c1c49e88f918162c2247cc01505022c34191879d075620fc46b88f90d762c52414c209002a14c429b8b17161e020490142ff802a04745838281161a03c49dc883b241a099c1118b0905fe1a5455142ff961a0c749dc883f105214c42a09553162a2c5c2c382ff152a0e245854aa3927a33043c7824084cf005413f8267160928164c393c12535) (ReplayFast.packedGroup 6 0xeb632983ac89530dfc0cd437b9a1e2c3a124c249002a00749bb8a110cae194c62180610cb61a542548249128e04ec9bb8dab06f5251e1248203250e57144a34a1184920e4409489468dd31c3c14144eb963e2cc21bdc2a705050d5656d84eb2b223d32153c123024e06d43878a0e84930a9c1bd8249002a007432b865318865612153c65b0cae0d541538015003a194c621837b04921a3c5a183ab00c20e1c92c8a1886ab005400e86570ca6310c1bd824900c20a9c00a801d0cae194c621865b06f609245a183ab0d2a109434787a71b560a0c5e48a110ede0d5492c42a7802a007432b865318860dec12480610eda196c1bd86950b2a1ba4339842507ee0a0c5bf8a1109360a9c92c46e98cb604ec2ca837b0a7e1d6c3b687a70d2a0a946d582830d1e284437380170a990a9675a82a72356063cb1782a51b010dee12487a70d2a00541cf8df31baa0e0c32d837b1c022b4c487868f0eda1da44128c0a86f74a6c8dc86e91b7e0dea2b1c04d0bf22eba124cdef0d2a36ac141865b179a19d43d384a91bc6337c32b86530f2e23ac2b18cc10c1209226f7c6951be6196c6f14bcd802a1a0c5e64de38eda12a26eccad31621077e0ef8b0e979b2c445698bcc9b9b36ac507472b827e1caa167cdcd059e0ae47ca4dcd9f8a0adc8304d8f811e283a3c0c781099934e65868b1d06462c1a621caaf237107e656f81f9188532861d08c2f2655233604788cc94330a0c508ca1904f10bee17d9250805b1c0c2ed802c8a3f147c6e742fb94220bea2b2c51b0ac9325e3ac850493bb005400e89dc988f0be478c4c0b9e3a3c247b9829b1ee912a641484a895a7378c54f809f146d2b2e5698fa515963ed25e6cbcd1e612e4604884568953005434184a9172228da58fcb3d14661f1458f4b9198162f3406b8ea1172239ea5e6ce491e4600c45e68f0098173abc06b8f30979f02440fa4bcd8bf22f325aacb55153e0ddc5884bcd9e6227bc7914bc993e21d5c3028b7e952f2a5c11f8a9a895342cc84b900317223ca216acbc90952291a15fc2bf05aa3e4a5ddc53102752ebe93486149683539c9964b258b4a460c4e5937301662c92575cb55153e2dcc2be8396956b2bac62b836b188d2a4669c95ca94572cf429a8b3693ef3ac416b8e64915b0f9c00882e2915317d426845238a4645b2422c2cd056a3a72420c2ef28a20bd222cc4a908b214e42998ca08a4714e42998a9088b332942548537192d109e26e90ac864300646e64317948e2f3455a8bcf17962e7c5d781f70abd09265dd845924b1036619380d90435090612080a5014628aa120caeb013e29e20efca35013e2a7203cc43900f1073e2918aec8357188c18b414791ca0ab209dc13b028e22b40d58841002a04ec0a387370bda492c6fc8b4103be0a4409987a50c8e37ba0d5c13b028e1cdc2f68df91682077c00e81330ca60a320a3cb410276051c5868b1d03560344932813d027e2c2458b83210a6e3aac92090bc8357051c51881ab028e2c745a08b0d03be37ec0b8924313ee04a458b8b15039e2c1a0d5c147163a2d045868171021a490c54a8b150a72161c4b39421113e22a458387f1108a06ac58592d90642511c58441479c062d0414681470eca1d7400e8b410276077c0b886530cae196ca5a8c0b003a1a3c1a68240828f2d040ef8dfb02e2490c0a3916713ee04a4126806101c9051e5a0828d084e04f400e813b03be05c432986570cb62abc50d94b5237209240a3824d085627941348d8e884f2d041468427003a2d0409d81df02e2196ca5a81470483093421595851bb1051e32d94b50f4e195c32982410f0a19cc337876f0856051c2ca4241869a09043a2874924fd109e5a0813b03be05c4213828c8a2b04fc1a6868b0f16588ca4844278bda1d5c3af801d0ca6196ca5a868f07620d3436a8b7f049a373c1598439084e14526d7cdaf20a9364e5bf828c96834ddc39f813b115a05c439f920523d6082c09d81df1bf637543b4824d0b2e010c2158b6b16822cbc18f8d929c0f010c2cb4df384161ebc1de4d1f8d764b3a664d3071a3d04ee34a8df31bf6472c09d48dd955a096c812413b8bce37ec00e828d050e082c8f5819b02e61da4664813b1986237413c4e0584220f520efc1df03da05ca6f9c6951be60a34701c2091bf6039a4dbcdab041626da700cb1d16120c7c5834dfb83ba4b7205bc0b7166d33d634b8cf49bef1cb49374df58d2a0a326f9c20b1b561a544dbc9b724dd37c63d28def99d6371a21bc43703e937a697f8bfe9a9b14342eb4317a76a100c6a68609062d379e9dd89e49bcb5254a6782789bc702940518a229bbf19fc4b44ddb96c212bc51a4dd99d5642bc7968dd381ae28d228ac0150d0628d454e809f1ede3c1c28a8e5692d3033413c45158bbe4f2c2fc934a84a309a46e882830a2a09444b4824e9ba309a46f24dcf851e18143784dcd802e06440314dc984d607d26e3c283051a030413c4dc3a5fe0a1a37ac6f5249d17260ee85c89b8313d427b8fb48d8f23f4a1146c1842233222d8c6c70b621b022aac42d0aa92386ae6920111c136fe07e945a95ab2b547994dbd83b649bc1464db9a6ee0a326dbc5ed12e21b526dacb9319a5364e85f8d932b7a0b5c1c193a71f5d36ce15a82cd210136c613694fa9b5f0b0c85a43d58e220f526d5c39f050903c62f4871d0e22)) (q (ReplayFast.packedGroup 6 0xa346b18335077605a40b0828704160e7c29f806508f2164c3ad858f093606f46f786e7163e109400b80190016134c0c88d731af20d4c1128a25166935e65ff85d29ae728bc22f8b069ac71cfc1464bd597aa3cfa67ec57d171932f69a681c70302153253ec9e5145e32f2180c301096629f2616c8db26810fe633f83f9185931669858749089e15325eac25b207d2c06384870504be3dda57bc9e515ed2b464fa936d22bd06f690d81bc87f30fe47194a2fa9122f521b4c36915a128a651784b31451068e52681a503463bb2514ca29145d28b658085870af228b25facef91eea13b47b3499392fa191c4c94215806a08525e7c19d005e54e25d7d01510b644525d3c36f16152e8649081c6959b0de41ae836d15992b9e1cf865501761ea4386438187022b9a52dc65524e129367d1908f03423c82525c0fd26da3084154406580ca278e6ea828c92d351b44b449c98142292a378c64724e24d022c5c0a11621147e9e38d7889af27246ef43eb87d612bc2568a4c81a71d8c3ad851f0f2d01960328db5051a52d4968873e80cb034c2c586f109ae0a341cf820b065e0194143435595322c1c1b88b2a80cb36d4a2a83550bde197ca4a83e70c8a2ebc03f806486ab28644b8835500d63c321aacb3d27ce02dc1aa46f192e208944fa828d073e082c1978287020a09ac0a3458b81a651544b885310a7e278c59e8a19051a0e7c3d4820b0e7e0cbc37887bf0cbe17bc1aaca99160e2cc45198b3515a6162c3cd85a306aa02bc57649e3a8aa25c411289f51d42055414687a9065e1bc44f14a259c0639a226bcdbd02de082c14644d18ba62c1a081ca6309a2135c0a4826f0205278e1cf8287077219fc0668e2090db191c9a094c5028e49c2082c2ad0556041492e45d390da174a3ffc35d17ea1ffc5cd4941813e2e7a499c0a3144909d613a94c48f8b26545e7961a840b1f1452d40d381a652d46da828d25a24dda069ce2712661ed450b81810a9a080c9e38971055e31640e484d7132a15dc1468287044a4ddc59e8a19065e2ebc06982050bde0f9c32f8de5001a45ba102c20510da358c6b990da840b2e8c5d38ba11282278a0f0c20503c11f1660b87c517d12bee8b0916919fa071a26cc70309b125a698a961b0cfe25a400b823893eb329c57d89f49e2701fc03d802698871dec6214f0baa2a3c2ca8b4f0d966228cc59d8a990b124eb2785c7050e124512581c5890af62c0a784ca8315b9329e16582c7059a3f12515cca721f50b3e16794fe83a328ac0e84f019fbe118477e49c791ca0aa24d8c9c713613bfe72984c71da93bc600880432a453b067e082d721d1088632183a1234e08841d183070f7d07b638681ed284a14aa4d8c9b11f7d306629b8c188cf7205424c867b081138467088c129c7f38fc27f84e51fc13a86541845e9cf7016c1e54e73a1aa436438090da9c57126c63e8e2a9c9b138427c90e094b300e401a8ef2870329641c04e419c7e44d42768fe49c7f3fa489c84e7228538ee7f9915109da451a416d13b227e1394899451d905a0cf221bc51d0a3610da71cc207068d38ce49d849c9c330e841544c2d804e24ec6164ccf8c124d9a10bd42f042d132626481c098c71d6c3b1834d0c0a25fa572c0d70b41248e49193a294bb0aa4358836094b3068c0d28ef294a31d5c3af8cce949f0e843b18595097258ba237c46f05a20aec7cc40d3949e29645288a5f14ae034c52e4adf840e0f1a4c2c3f70849237e70c84ad22b5168e4c285a28e1b237c1a645838f361c322bfc57f15be31842c08c628aff15fc639858315c515fe2bf858b15c908b6116833c9c6336141128c0c837b06f421241418b8e52740a04e2f89aa0efc1794c87991a14dc6434c6f9c6612b46374e2d8ebe193436a482d955e20b2715c499092e032cab34e298a321352541ca830955389e0f281dd0381389618283071c430d5c44281f481a71b6c0694cf1946a12cc5b44bdf99e22f7a70fd43d04c9383e707828e9277031c49d4e1b80be127270cd15d18c9278e0ff89e29b47117c6d18d0e9c2f1274063961a9c2b14dc5b840bb8efa02ea673c8e50efd22c63bd88b095ef2bdca1b8ce69453129c514482d905a0cf2709d573262935ee268926d1af650d2295cc430a5538462598a549b3b362c2f092ca9a1f343ca8441bb8bce36720dac1bb036a07d2707c4390d0138362ff87968ac30e5c2b046f58dea10aa705d17b046e2fb2701ca7f1ef937be286924e98431ac49c7435783ea0d5c6c84b298a3222a258fc5e50bc6177c88648df8f0a237a0e8cb2916622cac59b8b390afe07421dfc5f524e50e2e1df838b184213ec58f4c21871630848844de3827e14ac6dfc77b1b7d137610f917b17c614b43bd868a877f4e441df910b09ba45326dfc7830f160d326cfcb49055a04e40b64d8190d611ca698c2ab29be209212ec2bb1e36408c836907f20f600d412e4d0f85a6542a665cccb05a60aec8404ccba1ce0b0c82f4c438f061e2c3c7834c932b19144ca4c0b9a620ab25e6d2ff22f6377a5d7cddf22f6469258fc4e521fd25f64be942295b718142eb4a199432332a4d9c45b2c3616541d5445f88be26ca50cc4ad1b3d28469c0859493bb4b8c8bd8420850b240c93a4249802a007412487ab0d2a277448d86570ca60f3c50a87691792066c1424947a29e4abc7f784e91f9d) (q (ReplayFast.packedGroup 6 0x1e1c40d85950eb619548fc80e693a3264c1dd83b304f60cbc6d5816104120054440817524ba34c41128b0719de174a4d9c99304f60cec6d589b3139f00542f6921f1c5926ce4c9827b041226cc07380bd277526ce4c983bb07660cbc6d58161041200540ba89af1366089467749b38176236c41249af8ba60e0422f8aaa9327082430f488384e22e221a9c09306a6220c6c8497f8d520412326c64d26b51ab6197929b23721dec3568a0507790dce1b98ab306ea2ed24a9cb0f06f22a721b9c37306f22b5a191c31d064630ea49bc9cf17e5225ea6f81469113038c4f0486d8eda0eaa33dc67b012e2f32413c3930506047413083628f8b1d742b647c197560dbc55847bb96ee385468247798bc21eea398ca9516122c5c58e8b3f16311c8656687fe8e2b1cdcaa58b2f0deb36ccade46ed87660a0a36fcfcd15d5046665b81188c3f039c06082828a3b29746cf418b8bde525208ec18b023911a66c0889e81ab2c0c06a410b83d6042c49d43ed87da300a219d1e5060e58ba1f6cc1916790f0e0ff8b24828735a40a142d98cae194c4448832840b11ac2348aac83db35ec70941879ec60b5c77941479c3226ba010c021028e189c146833b0041051e010801d028e17b439387210e2a1d5c3e084211b561efc56d41478042150c39883ed0ef20ccc19d833925a210ac21089dd02c6054403d807f051a0a0c3d592ed03e20b6457982790dbe33540a388151526061a0a0c29f1735034e14f8a528043034c010875f0eae05046b58dee8283034c2f687570ebe00840a0801d051a36ac143807b02d20cd421086d50b9a0ec428a8d588283034c010814115360a320a0c0d30bda008437a8d5d02c21da46d5828d050e0cd436a89f10cfe05045ff846e828310941f48b3d167628cc6a98b3281a70084069814100fe057410285e7249e486c181841729a617fc6d5828d050e1e5c1dd832f04ce236c8f381ec840b00840a0816902ba01fc03d80d3003a10846d5828d050e0ecc1dd832f04c201948bd86550cba081480d83f515ce378c3868479132609b453e82251a41081632e8421003a356410288f112fe4dec3b74205a2f6182430282670e964be40f6c8251e1a27420a0c0210dea0a341d981bc81a70084022c3350519008634786950d2e36ac01085ed0cb62f24b038169084900863478045003a36ac01083b3181e0cf2010c6951b56034c022865b0cae194c3d3801d02821c34219841500ba3be40b1807f078e008419e82830a3a2fb475083ff0e9226cc5b7402181a6196c00e87a70ca6195c0228695028210cc20a8ef902c6017403f83c702a236ac386827d065e31240f6876f1162236c3a28749104a0084454822507561bb20f6c75b0f2e318c2ca8dcf0d56587c4a941418d2a36ac069865700b626e443b8bd30865034e34780d30eba011432b86530f4e00745f6882681a70074069868f0ca6195c62187a71b561a5443b842517a61c32069c68f0cb6195c32987a7063600746d5869508561094298816702c2034c1978aaf17da20cc25f87450e922f4c0a083c300424f1c50f40d3808a1a54215816102ce14c42128b1f1b56196c3d3833d22f609f40698b7f097217d41128b07167a289410240d3884a10ac298865b0f4e171c30f860901a621b425f8267020a22a411281ed0a26081459e41ed960e365c6d140458d2a011432b86530f4e0074210842b065627740f68387071a1d7416c868f0c9f36ac1a642d980ba225c6d582831e1a2bcc13c41ed808a10ac19589dd25a2195c32987a7003a0bcc16c868f03d90b6602292d108560bcc195842100ba196c44b864f199e12fc6d58f0d0f2e21dc0e48749162a2d6c0f0404582d21a543478dab0cb6194c3d384250a7e058419a832b050645ec3e283870eba0b6439680451c6e373c35589d08f8b1094195917b066a05840aa81670a7e24dc3e28b290a620c6c50f81c919f2034a50fcb5b0b2a1dbc28983ab0e96315c55a9356926f0cac3a489371b9e1dbc5798a4f04f2287c3c64f0d911a153277cc69525a13a8600f888d127d38de51091710f1913ae2758b0695ef17d46e746ed816e2bda33ec6ed0cf9354e3cc88e09a4338dc59e4a9b873e34821b6c37906da2a6a4a7c07b129d26167f291411aa641d230fc61f130939a649589190cf9380e7018f388783057c1e0425d84ba4352568d0e721ba13b47df49d184f2274449f49db8d2a276a325c64b15a2457c1d084b89c6702445fd4e219f863e247338eef0bbe2b92701cf1b1e223d948978f569b7b474c2ef934a9a331f3468c4d798bbe4d2430b4cf5905e0c9243fc40d10fd20ce1d18cf48b734c842dc464b906627d2277c53109dd0a9e1d282a68197032c9c54267873e099a13ac64b04e9275610989d4947b084451e49ff803a00544ff4a13803a0054509496b803a00544b54d0982ba34223fcc6d30ff123be10788ee81330ce404c4cff83ee4b822b4c7830ad11c6610487188b7350b42dc4c49a82a3122501c21314051b9e3d28cfe8a4b1e3c29243ad87420eb20dec065037a11ec20684770176125c146873f02c20cd40e486e708be35ce1c08a988dcf28bc1808a29150a308c35d8379022a3f12269d0b11db2450c8a091151ebe00ac38185e324d506f629f828d073e358c0b08335065e0eec0de80bb1162236c13388a9104a144c1128b34837b) (ReplayFast.packedGroup 6 0x5408382a302062fc404080150f26252a083c3712b0a337c0fc847d020e1d9c54844e38272127c13d8209090601dc060807d013207cc130836301f2007c040816f127204fc2e0958509c614545b2449f8412120c03b8139018201f404c81f304c20d8c07c8081002a165c0b7813f027a19ec13d849e89c7518c27143c182de04fc1e084d509c504e609c8dd50505170636787368a2b0ffc1784139890607cc0408099041214540b7813903d604f41f2940d0b7e15fe60587148a2b120c03e820901c6165a09cc483010207cc04c820902de078c0f5813f027a04e46fc924b0e6e34d414187ad0a0600540688b2f12de268a271c51516c904e604c820902de04f409f813903d602041418b2f0f262d9469194631a6a49bc3b589a109c5145657c8b9483f33134633857f03f10f065978b652b7a3704602439b99ae09e20f9c483010207cc19c833507810dc65e08ae318ea31dc6198c5118e631146348e350f420e6c36d87430cce1dda17fc335050507ce241815105fe25e4130836300fa01dc0c4831b010209ec0f942ff85fe0cec14142ff890605440ae808100fa026410485c103ca0a0c1dd86ed12aa0cbc08e8787138e2c3c4f287932b620bfc2f687570daa173428a42ff844a38c4561837117ed006e04092890b7602049479289003617142e382ff1bc51706241820902a2269a241c0990276120c19a83390b820f0654e8b652a964c1c1e044838c5a170404c82090c3e039c8688881065e0cec13d84830ad60d6c3408a05153a05e45a5462d8412172e1d9861e8b8302642158209002a187c0ba80e721a2220419a832f067609ec1d983bb26463094241856b0c9a10ac148856f2b26279412694b5288617bc573456f9a1e13422b5d4c519b21e1a24fcb6916c6129c24f452f827e0bfc5cb451d99c635c2269c6310e2217a438e94e5151d127e685849e88131814204449faa9e560a0a4c14927a6102a241d3231b3e03f42e694c50a390f069598b5286f73e9c85384ed21450cb624f8281812a15ac44240998502038c04c42398b96170c3164099813208e42a08281010201f403b80151b5624f44f085c1065a1c8c38b8bd706f609ec26986d312ed0dee14080991b560dec4b28826865b0a046d58239013224f403e80770b82057c0b4832d0e3e1eb40408209002a24b446387330ade3e74583961109062b721bdc15f02d214c41e089f514f9026614080e3050236ac11c8081002a255404c819b06f61c5c0f7890b0e590dee11c809904120a046d5815304f61eb42a08531010225543f6873b06f601f403b85c102be05a400a95b10e3e251c49688c70e66339c2b786d719662fa46158ac517fa30a43cf86692a0d026610482811b5608e42a081530102255403e80770b8227840af8169002a0a0c19693f10e461c5c5eb92ff0a5e07bc04c89f50e4236444cf92bb15b2264a297cbeb0e590cb6140808112aa01f403b85c106590dee1408dab13c208e42a0815300fa01dc10485c10fda1cec297837a8adf24b467382f08a5f0a0403e808102d208e4ad8815f0e3e55c43d6819b0c22020400a892d0dce327c7ce96110eda144c4978b5b18de26121bdc28100fa01dc2e08611065b0a046d589e10472057c0b48081065a54c40af81690a621c7c2b7432d8f4a36ac104882717d61b3c178832d19cd08e6140808102d2054c2a2823906f62c3a11cc0e327da083c03b87ed0e3208e48bd85c70c160bfc2974719a7da083c0408209239e254c472871912610dee140808112aa0a041bd80e31b5627840b48081143e057c0a9807d00ee08242e08a9b14360204104827b0f0e05dc6ea89c706aa2cbc6c48a970fee2daa54dd4830501286e3b4926e86f70a0407181690102287c03e80770a620054141826106c617044e78b6506f6313c95a8ae086f714c41bd49cf9b0e2f3217fc2090fda0bfa4c9cabf1669254e6b691ce929754cc66448dd89ca44da0f9cb2f16a62a745b281f316cd225ea3d82f48adf27d42b7436d967246dc59b429b853639f20e8c1d116690d561aa836d174e2a52423c5f12c1d1a064a98b2e8adf2b0c5ce8c01256a3032140c2810412039c06081752416264c00a85e709a60a0c92794d31b3649ba269c5e70e2e1ca43df84d30bfa0a0c396819a89a71a046704311912e0ab2140c20901ce030405e93bb0412039c06080bf017a264c86892a302ea482c4408283143614fc6ea84d30bde010c18889d50501134e21294f72a0a18246fb4311a1a24a8c29f85430412039c05f80bd081a57bca21804313aa0c4410480e7017a434495180bf13aa03040ba920b110200544e79187153615bc46d884709a6174a423c84719de2a9446e44d389a6252c59a85871531252e4a58daf152e33f42be831f1689286e10481750a62005454e8b6916c607ec8d0421f8eca087a140c209184a0a042e28a1a95372c5454a8b1d162e2c1cac98e0103f6347a53ec7ff17462aac9598b9a94bb53f4a724a53812a115210fc21f17c61efc5124a4f8e4618c238fc5ed1b561c7c38987690eae1efc148819b1cd20a0a2b5c56b08ad28963b2875d0e5a09c47074a1fa76a088c2a24a05965e2d945b587f71539159e00a8dd50ace371a4e8cdab1baa37c2343c5bb0d0d26ce3a49434932708244c983350c3d264e4d987671366264c1d9827b065e36ac0aa820913a2)))) (q (q (ReplayFast.packedGroup 6 0x18e430a8d790f321bec384863321022e6420d90668b2f096c78f4553a0b600fc78f8fa105e2096c45543518bbe0a160278284869f083c141834f1d3a4c7c98085bb0b8a0cbc672434f8aa6421463e906b069e37fca08880501a2165a1a7c2831e3e369c12f825b0b824184813834f06a20ed41db80788b2f1edc2cb45c184b64d0481345978aa642142ef8c7d20d621e4143457f8dca34aa2b5cd191015159e00d828686630cc414145538c0608d436e88cf028a0a0a204c089010e1024837452f841e0a1c13889f28107006c0414409922e409a1e3c15f21010a5e9f890668237102400d83c702ba05a48408fa102361bb483c89c325fe580483384f71781046e78f8fa120c20bcc112819f1556072408d906708f60f8208dc4f7052e46d408d440982c6054478f8da704be096c83090270a5e1bb21e3c16302ba01ec0a8801b00421044835841d210a01046d38f1f08120a3414183c704be096c83090270a5f28846e443c7850609847d080390bbe17dc1e3852f17f24002297cc1f05050f1e78f8fa120c20bcc11283c7258d102678f8fa1066a0ecc830822515be067c12f8aaa812b02544f0422b8bf221748cc87c3101a22d4115821b063e1232167c34d08110afe1478505270a072a15ec2cf057e0af47da4529927e0a1a28ec29115f506ae0d58bf08a2b00d46b3821889c7178c166942f0435134e1dc81f4899727245e5411d823a277a253c25b2061127e936838a873707940c1839a8913389460540e38392038c54a44838f4e17a43ab86530d1a27c46a64445ac0e0f7a03ec48900f9108e34183e580360a321e6c29f18a50f06322923086e31e7ca3e435d8b3627ca1a9ccc329a50d1e14186ed26ed0ca63d2892f0caa23da10bc5e3042d0c668b98fb485ff02bc24e42c98bce27cc41e42c585be219210cc03504310a160178d56845b0844473822c8473049c0918211004e24846c7422d84aa094c38787b4842729d404f8ae88413191c46c41f98c76154c265887d088907ce47e897c83870b1491e41b7803601120bacd451c3608ea0a4c329029105ce0088019010505266bf82f28217079408541399dbe131c72c411d975214747a6410780c626e2081cccb1739039e52d8ace81c7038c77b8c7881c73efc79c81a121c503063b2875d0caa0d3205fce3f1c8102f6182835303e902061ae87210f821ffa03ecd91063101de2fc822a803736ac00d80bf018200540408239120e01dc071807d017a153cae340bd803608240f580bd0133240c0b7407d803600540608081047202fc483807d0c6208240ae81512b920ccc50b81c303ea25e45f0890514ba4bdc21785590131038e00d80150182020411c80bf120e222205fc0150182020411c801b0412434407388810a5202f405f81cd0509020606086110036082400a8081261e434407388810a52038c05f817314de0c6c19d896b12ba0b244a840e380360204440820901ce02f455190d1002a150c53785cb050902fe00d80bd017e240c99140c386064df2060c0c100fa01dc00d82090206052c09180c3068e06cc071854e8207030403e8077003608241e383910182082400d81030102041c1f2940d0b7e170c48380e313c2261c2bf4107818201dc104801b00fa0f1c0818107023a1dac4a4411d86c609849bb8282820f030407180770412006c03e83c702060204083937702de04f439b80610781041e060807d00ee006c0a989e1036e241c494851312c1040e06082090036054404080e303ea255448340f1845a0a0a060c0c10036082407390d1017a02fc0788955050903c600d820901ce02f444080bf0b962a8a062d54b13c9030e0df88a503690306060854308520fa400d85430186048c093820902ea039c4c68dfb06c60c6c19d896b12ba254496c84a71681030e10489888183006c06180c10252049c091820902ea039c4c68dfb0e7a25842e7894512d625b44ae86bb063e129c85a40c18182030e00d80c3025205840a68127024610a400d820902ea039c440898d017a02fc551820f04260ecc0a4833c8187006c10480e70b96389a060c2090dc1026606186ae803736ac104801500360314060810300fa020431880f10b2e1b3c06280c10412040c03e8077013209841b180f102ba03e42a785970126006c00a80810c62330c49289d081e3031400d8103013203041308363002a020431881ef0a5e2f5c1048aed27e201f403b92e525c6047407c80f1003e4b9497f8cc3079a09e412582b105e2041a08ec01b0206026400a80810c62082497292e3018a03041308363187e05444bc811d19ae1b4c13c4103aada031600d8209002a031403e8081264218c4081814b0506066c0718a1d0ace165a081c01b018a040c04c820902de04fc00a808100fa07ac990863104460a0c0cd8dd517ae07bc576863127e2302c2698cc3079a25dc083cc0d2abe268a081c01b018a00540408102818b026409d801b018a005410493cd0c3d040e9e68282818b026409d801b0132082400a82ff018a17ac207828307761bb4197833b05220c0c5c994d31076367c68090d102da381c05781e50ad6099c12689e50e61031604c842300361804141833b0db9006e241807d010256c404c81f3093e170404c848309c6052c09c80c1041201dc03e81f304c20d8c07c80c50936006c040854f023a1fb4086849f04f6) (q (ReplayFast.packedGroup 6 0x486a0a2cf831fd205142508fd10bbe00bc77e8f0101ae279c3418350828b00bc7f48f830bf2177c0268efd01ae279ca9b885300e21a0c7c8825f0f8e191c7e2880f04520984a5c81448943095c77e4485809a177c0178813101e1f3442788b500e2231425887bc87e30ad405343c986a2103c7ef84c11fb10eb62f394051c1a18a21d0c5f91b7905d621c8174873f035c4cc439387260e7c396435ba39e280c9da4037a33646640278481006e0fc2189d2c106250c463bd87830f160afa16ac24b0fca36543be852884970a34141867504f108e60a184d48383080c00d801d142e4f1c7899246837f066c14640cf85aa12bc2508a48811f080c0e08123024e023c19d814d0dd21ed2047d35d04060e840c182390246049c0df80cf011e201c09d41bf803600742428910819f04a409182390306006c00e81bf0336033c188835b075a06fc09381290246060c1d0820300360074387824b099224421d6c01b05110d6e0c18a4b06b5033e09381230472060c1d08203003600741119167130e018c387893b019e4c84925938e86231eac188835f22d6265a188c3c9249508e60c183a1003600742fd8161024604a40938a0f0e1e24ec63887a526ba0eb411c805f04460c421c4c3df049107060c18389038109d624b8275093117ee0c18389142d173e7e984ed2231079e0f181e7143908363d4820c8b973ac41618e908b870be468b420d841a0ef22e0cd350ff9122625c84888577097c15d94368b2f00d412d943286a319141a8455393ea2cf2293c01516350c1e3bd8307028d13866f9828689271a6c65a421da49637e467540ad88da097c01a8481011202b43e887d72336202c22085af0439102653684af18c10f6e70b931487b311dc98d43d39b7e149a1e3c1dd26390d766f48286869f57fc430430b8bc600bca2f411b82360a1a0a2c1450de22f520a2c5df00d6029c14380d12a8a0ad408d86ed13d9046e3238d36814f029c8009079028a42142ef801b02363a74017804d1e3e035caf1885313ce1f1c12d825f0d06203c8139061033a1db41308297985a0a2208dc11b006a3c7a08dcf1f028a421405390010bf2177c6d382970c2a22ec406948d04b6097c81390610236191c5dc92c920b61c1c2a78fa0852f1a0c08d905b052e0c2c8378645069e419c1a8c5ef08ee197a1a7c0a72002051484285f90bbe41e45cc846b27ea2124425825b101e1edc813925705ce0c7c636430ba0f2046c82d829705963e848af8da708c20c2c833834f27e90c2e0a290850236416c14b82cb1f42457c6d385ef061652341a7c25b204e191c5dc92c90a9d0c2e83c80a72002200c8cc84c123b641aa14bc11b20b6029c8008145210a17e42ef907923a6357c4058709109e42045cc851720cd05160a2829720d5095e23580d71a490516053900104ae3a74026802f028a41e41859067069e01c43e39199098257bc837434f84ae3a7483c80d71e3d0c2e12b83511d390a5e053900104ae3a740268297069e419a14bc1450bd6103cb074257852e051400d825701722124407803f014e4004164906b1046098434a82868593006c20b95a884af0c2c83c4145a0f2029c8008fa1028a095c74e801b27e2419c2f284f71f36420420f8169008e416c178906b05961c1c2fd805514aa200ca0384a528e9095e0539001009a095c22d82c92bd6419a164c257059211ec84142c99f42095c23b906f08b6029c800804d007241e478f80d7011206849c94257828a3e84164906f06a2419c2f5942707ce10640078011210213cc270908304ae41f21a8c0a7200201341a7d0792bd60c2e2358f1e8593029c800804d20f20b24833845d2bd50b260539001009a3e8483c880120d613044fd885c828b3e8483c80a7200205141a7906f06a23a74026835d20ce17ac1648f1f01ae1184185825b292e409a164c40f20de180478f845b014e400402690791b4e035c185825b204e1a541088647059236c400795b086a3051420b81bb8d2a06ea1a7c1451f420d4422d83c71d3a006cb0090670bca0d3a1e3c35106ba11dc8334351828a369c1a88e9d06ba419c2f5840f07c6004c249435d814e0f6c80043519f4241e46aa90670bca3c7c235834f87a6214440687070236416a185c0391bae02aa0a2c69520d60514833906b27e23a7483c80a7200201547d086b90f8e46642608d1b20de11fc23b93f2828b3e8401c80a7200217941ec8851101a1c1c82d80390bca0f64424880f104625cc13086ed0449029e05390850c060d3c138820f1b4e0514123c6950bce0d7436e4145848e3a74053908525c6006c30186950dba0a344678144848f029c8428603069e09c46d3806b02761b744678794814f0d3c13490270b2e0f1c74e834f04d2409c1308dff1006205c40287b710161f34053905b0bbe369478f8409048e16cc31e86390c2e18543cc86fb00ea18ca053cf1f078e3a7401785df069e09a4813827104c2369c204825b0432200c4058805102e1f5c3db82470b662c3c30b86150de61a0c1a8906b22f60c2c396879720c2420c0d2866b014e116c0688064878f177c1a78269204e098408d905b0aa60b2c7d08f1f0812096c10c8803100a205c3db82470b66185c38483c68aa7016c1a78269204e046c82d85530106177c1308da51e3e102412d82191006202c4028817109e1edc12385b30c7a) (ReplayFast.packedGroup 6 0x3bbc0dd86d31f7a091c6e941cd9b561b8434a81cd14a236145b2473b8036104401045a180360bea1b9ceef05963c820f3c373173a30041bb8ac280f336ac1348c3d05060ed41db81e700f1132e6d585a088d302842c484690b49090612084cb1529124e40488b309251b6eb0785bf28011ac623a86b08b071aec36d85828a0b17b44ed866f0a091cc628c94628e430d44911946a8bab24ec24c44e78a6e169a113c2270baa13fc27391488e3f2adc48f84ef09fa4542279cab909f213cc874471980364eda38ac5010d3a1bea383cdab019a1e3237dc7791b151ba67778fc31f7a0e7c7bd46e79a7e3ef2370c01b00411b5ea36962f24b100de02780368d632edcafb46af809e4f8a2b5c039138215aca0546ad85ee33d22a5c54b144d0f2e3b483ca83cf07940f341078f1e041a1abc20b0d59076e3c48356839f076c0e746938bd621fa183c78b060d017e02f8e3c8d1b0f445e846498c8e4b221eac5e907a90e8e1d18648874b0e94674468b82b23422344c5e70ff119061038cbc844319041104681841e382a26ec20f09b915962b28c2e8cf70acc6d1464d8ec21e0222cc0d108b118f62f88ccc8c7332e434546338b1e31621abc6b106ad18b63d38bc8839f07ac0e746298bd2381230fc5ed1ac1185e00d8a308c2b1da43b38fc08ba312bc2568a55002a304a2d0c8cd04a5162e1488203174114be0219186845708ac5ce452995a62a542c58a3088a3115c71984508a0f1a546f744e180364e02269cbf509a6046c2738f6a89a7139427f8ef489931394738445da4b211742a643298cba1a4c28683288983282c1098f20890b3cdc79e8f031e6a392c242819c83471e5490d419f83462934797819f1f61117600795b2879750544f886a9079309b4378420d841a0a0a18bc5e707921a544b8945523ea334c6da9495299e174432187a517ca36ac14787950dc604ec5eb801b24f619dc146828726ee09e454181dd24de1d443b68383286a2d6c142831687931a541c3cdab18a90d36163940686631974478834c861336ac9648269290e374414180930612134a142c9bb1ebd037e06f87e30d1108d62ef85e521f508ae52a809f1585089e2ea8e3a828b0bc40d8942282430e343b2875d07220e1c1468beb0f2a37ba08dc2351fd2046c11581208237046c7e88fe90bca39e40a28fb5044e501c4fa82b5014e3bf406b82570b423e0c7c8823784d226f2113c11b09923f420a2ce79063605147fd82371df9051611a811b1fa23fa42f28d41044e3e0c62a804d08b623b4068802119e1046e11a811b08ba39e40a2840f1fd23f640278285044e3e0c77e80d72bc61f1c8cc83c88633106409d42858236051420c845d0275091e068896e828b08d47f4801b19e1046e08d84c11cf1046e11a811b06a23f7a08dcffb023637fc40587d7028a3bf421685291fd1046e7fd81451dfa01ac11a825b1f2209a408d4037811200ac06b8037275508de2ef8145046a14bc7ec828504b6097c7c883190a0d08d677e86951ff608d473c8683028a3fa406b8d2f1fb2183411b4235846a01747ec84c1048d08d611582351fb2185412342358456005411a833107963f42198c68308ba3fec69986171f0508d619882351fa10cc622d83e0846b08d477e42479fa200f422e8ffb0bbe005434185f728d227bc45d880d291a08ac2708a34846b11ac7f442278d2a08d490d8603044d08d6138860304c20d8c6a08246844f0cc411a4121aaa204841138fde8a5f183429746178c1a3bf4297cfe9046f08dc2978ffa8c2b010404142379a82117434a88cf243608dc2fdc795085e04ea297c52f04b658247c8452f8bbe086440587d7109e2e647e8852f0a533f7c78085290156035c73c452f8bde083c478864506a21a5c70540558bbe0152090c42d045614bc041805d13a604847ec452f9dfa08ac587825f1f8a10b402081348a533f7c115805b1c56020c498800f1fb2521c77e84811f22096c5df422789823f4422d80b910961edc424880f280e4fd4159845d1ff63bf412d825f1f223f1404b82e724b2521c13083491f06029c2fc848d056a089c3798fb506320bdc19e44c1ab3208ae1158fd108363fd400d845d1ff613047da87370e1229047fa8fe90b3a12bc7fc847b16ed13061158fd11fd2104400d835d063617ec13e8319098214bc7c144c18a5222ec40688b5233208ac7e884111fb23fa422e8ffb0bbe13047ef82e71f223bf412c82188bf714a445a880f04563f442088fd9050609842fd88231f0517ee03d822b1fa20a0c20d8ff5137209a40f88f911dfa096c02d841b082226e49d187e68a5f09f419793008a5311747fd822b1fa210447ec8fe90036177c297422b803611747fd85df045610547f48fd90a5214bea34868306b914a67f4845d1ff6177c45c884f17323bf2115c45d1ff60f4400d80211f6a3fd439b8709163a290411588b9109e02e4270c0a31df908ae22e8ffb07a2006c0108fb50e6e3fd438486191b1a3fa202ac05504561302250c4e10505117622e801b0bce1a54694828688bb4fc47e885e5007a3fa497b8fd909423f7c22e848107ae21248cc919b098202347c195fb1f2112869f88fd11fd21284264c46b1df912869f88fd125ee3f6401e85e507ae21444068849101e006c6a086451dfa12847c18823238a09841738f9089431a542f386030a5e))) (q (ReplayFast.packedGroup 6 0x1db43ae8657002a0074322872d1232193c3e887e30ae2384c9ed89cf0c0a45ec376888900ba50fc03f81889113005400e813b049210341f1800d059d0d2e48c864f08a6333c26a834b0ae21142282c7570a0922162448224910717a41d885d69103103499f43af8eae0eba43fc7230a0f1d7c3ab850690fb17b43af86550c0a175a43cc5bf0a7e49ca36dc40d0db521de34a84448abb153c1df927f0a361574147431592b649ca04ac5b5116d0246048809483b71e0c0ed831490cb06ec7268ad089e713cc0dd485d8a9a174a267c00d002e253a0e0c2c1134a552465940c7942e06040e040998406006c00e81eb00ae031c04c4253a70a007c129810486ef009c26789cc86d30e9caba837706d11e5e14787490f2d1a46686804f15010836061869101861e9c10640e3938a038a429cb150b022c62413cfa71f5600dc7d44227904e089cabb811a909b096c45342c1909a046c16080a6909b0b0c4af434582f20d1241ec9ed05ae3e1c41dc25b1dd9132691d811b099239d2413c2271c76046c2728fea904b4f2c0178d5a866336ac19845079b56141a0d1cdab03450ca66d583288a0b36ac28248079b5627aa188cdab06210eb66d583ac900336ac4da40959b5602523ffcdab11990afe6d582be859f36ac167407d9b5601f2241cdab09050f4e6d583d2843b36ac10e40c19b5603023fccdab115902f66d580bc891336ac24447f79b5628923f6cdab1c0d1fa66d588828fcb36ac4e347e39b562bda3e8cdab181d10de6d584368f8f36ac6f747c39b5629421dfcdab077d1f066d58e2e836b36ac0da47bf9b56378a3decdab19cd15966d585648e1b36ac386472b9b561caa3dacdab115118b66d5862c8c9b36ac32641cf9b56073a31ecdab0c791eb66d58dce87ab36ac1ea47a19b5630ba190cdab064118a66d586288f3336ac47247979b5626aa3cacdab19d51e3e6d58d7c8f1b36ac57a43679b560d9a396cdab0e591a2e6d5868a826736ac09947899b5633e2281cdab0a0503e66d580f88f0f36ac61347819b5627823bfcdab198d1df66d58c40880f36ac20347799b562eca3bbcdab14891c6e6d5871a8ea336ac4f847439b5627ca031cdab00c51cce6d588ee832b36ac0ca404b9b56012a005cdab001518166d586048dfb36ac44646e99b5621da368cdab10491a266d587be85c736ac17146819b561e5a30ecdab0f2917d66d5878c8b7336ac3c3459f9b561dfa2cdcdab0df9153e6d585f4876336ac1d8450d9b56167a27ecdab0b35134e6d5854e897336ac28644539b5612e2217cdab085d0ebe6d583ae873b36ac1ce428f9b560a3a0facdab03e90e8e1389596866736ac57742e19b562eb216fcbd30d01073627e81cc8487027c2694223859a046a090c01b0242090c69541218036090c6d5801b1c4604840dfc01b003a1b3436488ff0acd048664b81be81d70ccc37282df1a561b3495d86a90036007407588c30446388c2a08e77074604840cd828285bf36ac00d801d01d6230c11186e50c060b7c229868885bf04840cd83e4854706ec01f8864824336ac07586e5003600743b4872d11861b4c199857e81d736ac11192bb06661b94075820b0336475417082df118e16e413e812081d7088c075822f050503ae37492bb07ca088c07595690f56006c00e82a30da219bc50140eb9b561b9419983e50f564aec07582a3003600746f687330f7e1872374d2bb05c21b94199801b051a1a5442646e782523d1a2fdcdab0bf518566d588cd01f116b66d5820313ad13ee1f490ca89ef2e8c2c38579152a372c5d244f1808257ca261ca8d096632ba1ebc4f509ee046a1e5d2ff05ce09d21aec06b027508366d587e8839b13ec08d41bb839a399c10680410376116c662420d9f6e06ec777846b1f7906ee6d581bb1f86177c7778035041a0f2c1ae8fb70dc20f5c9fa94071f46212412d89f5056a203c7c485ed0eae3e54354875f147a012c261435d839a399c1e5801b041a10447de865b06b90f2e0e68e672b32006c1e58fb71dde00d40dd8fc30d063ef44f493f5130617dc12d8f7b1f7258247c443cb839a399c1e58fa302d20a347df819b2a950f2e6d58fb7041a3bbc01a81bb1f86177c14883d727ea501c424825b194e203c7c485ed0eae191c1e585d700961d7c261c5f31ef6181490c8fb9063e2402106c20d03923bbc00d8dd8841b0734733820d1f462d8412bd5f50dc108360e68e67041a566c7db420da80e1d9c65341cd9dde07342f781bb1f86177c0358fbd01ae08347c48e2104b611b4373941109863f0432283511f723dec34b875b0d010836106811b03760734015825708b61b9c0c582e70d0609a4374425780361924106811b1f7a035c0e685ef04ae3eec01b8fb90b5a525423d80bb1f8220545358301081a13c47df45ad837600ac34196090dd1095e00d8477146d08367de80d703763f0c0e685ef0bbe00ac03582571c4208347dc9267006e1a0c1a88fba84af3ef42368614841b36ac3ab83cb0ebe181451e41cd83763f0c2ef806b1f6e3ef406b825708d623b47bd8e21009e58247dc41bb9f7a3bbc0dd8fb708d61cf473380d71b5606ec0e68e671f6e1a5409d820d04c216b47bd88cf04e2068a106c20d050d1cf634a85e7048f006caa3835c83774fc473381bb081e3ee47778fbd0d2a0d447dd8d3f006d06ee9f88e670d2a) (q (ReplayFast.packedGroup 6 0x50dc1f58a2f067e0dbc855819305661124846827f0725039612380ab2136473400d90af051a0a1c9fa8bff1bbe126c072838324b1091e79686830156426c8e68247217a34cc80284a1205e096c13a865b177909d6055909b239a0d747558247217a1a0c69990050d1e006c00e89dd0842183441940ab8156196c13a801b1b2e42ba13ac5d906ba3aac05582750ce612d424e95ef078d12d62ec835d23b63aaa13ad1db26d102ae2ec835d1d5601048c7801b215e09d451780ab1e5a027c5148491a6ee0f9213ac35d1d56104410cd2ff0acd02ae12390bd0b2e426c2ef84b506a242ac7968aff04ea02ac3eb880b043109d61ae8eab0b2e426c02085d9231e12d42ec835d1d5642bc00d859721363cb412d902f292a039451083510eda21bc85d90ab0822429413a83010902124225ac885112a42ac341835d1d56165c84d90af0bb23cb457f825b205e128425a9004912b165c84d88ab01c922161ae8eab0b2e426c02085d92bda196c00d8aff148d12d68ed84b52149165e8e68f2d048e02e4428880d0fb242f42ee83d10bb2165c81784a1200a34cc10c94070d060394a4a87690eda56f41a4959e848f42bc1ae8eab0bb21a541234319a7e20c620dcc1b3037207d2431c44714cd212e0ff8c7a904f0aa461082ac805b3f9485891351db2450401691428fa70acc44289f48f973b4c2408eca88d307ec234474f881a4c6a2ddd41f0b7650fa1b4c369121919b63ab875f076221f21f8c2cd07e118ce59e8701094e2b52186c30d181512361598942873f439c80390e51e720e7c75c446b8ece1db403244639aa2310c3a742bb89aa0bca06fc1ff01bd02a62a0926c810f3eac77682bb08c63ecc34a80d700d6021c7d283511f52118418c869506a23ea404485eb005620c47bc804d2bc61f2c3e980ab0b2e02a412f8f871f46006ca4a86330eda29c42be8fb0852f126c14b446388d6021c7d280d7005617bc2318fa91a5e34ec322896b1f4e3de48bd860d155e2252235c0871f4a1a0c23183511f51118e0438fa501ae01ac2168461104e006c4318a34810f021c77642bb891a3992043c48d1cca0aec7c380870bca096c33642bb891a399406b884b1f6611ac1e88d250172118c7bc88511f46180c3ec825f0576255c0558f93023627e47d4484b891a39942ee80d708d64f0a41ec01b25c61a54990921b119e09c46cc8598838f1d943ae8779038e0c34138872c90771d5c3af828e8e7b1d9c23e44a1803601e413484a0891b3eac2468f87115a3e9441e883b27e912364568fa51f5620f42468fa327ea097c776448d9f561cf403c8f79115a3e947d5883d0c92288405c884b0f6e3ecc24688b70f023eba456c5ef0082566420d83e71f5e3eac23d88ac916f1c0408d8767115b16747d8483d88d63bb2231c6951f4a20f422d91f50eda3ea42318fb0907b3e94456876927ea20f4a0348ad8d2a1da47d285e7292a1db422d959f280e0d2416048ab86a211dc42bc69702d52156683848110aa215a454c1610449229611189f68e6718340338732912b17bc1a888f10dd10c4e8e7840b0c120c4a3f1c7e3116122263d387491f021f8c14747b982f208fc3dc467d8cea1e9c33e883290c7103409d45059236194c32b85c70a0a32fa395c9190d010e56105813f067648541ca88948d4b321c29c8533192119c65538aa1144619360ff91a08c5f082c09e8cd085af1c0401c82d71382357c40485b51166218a13bc4e50a1d08ee2e386a504ee08ea2f9c01b003a04fc901924902de01748e389268b5f0ad414e459b8e5615121c2c2f1070a167a28ac03905ae58fa111c2cb044513366b2841f02d2005439185e902be1334a2581730ce217fc343862f0c9a12fc15882ec863b022428a94390b5e519a0c6c5f30b36007c0c68798849f09240e3c43923f90636135824e80d31d5c3af87e3051e1ba42b3867f04e21da400d82031b5a1d9c2f694cf0d120a440df81c922d2458492d93c5038e4ffc18e8ded030235244448847031a01ec034840d04ba28bc1808a850a72279212ec5d30fce09744d448898406071c0c08ca28fc722243f1888d8036278a444c6a30bda06fc36a47e38d461dde5bf87690ece06fc3438129039106fe36687570ed20a440df865312321ba20dfc01b037d1d66a5a81c8837f1d5c0df87771b7119be00a801d0cdd1c7e8c5801128c513be00e84ee8d1b09841b188fe8be709b4a7644ef8cde0a22275c14d0296053c09d44838eae1d7c24187c6892b053430943e38ec21d64147422d84061ffc116434b87220bd218ec1270b590b0e69c8b0701d62c3418e8b08840b58dc9db41d1a1860b0c82c41cd89de2adc38f81cd1fe507064fe879482d71a3c3b6875d0cae191400a801d0e5a193c48c81c102d60f8c97f849d0dda07945c88495236105ae00a801d0c8a195c3ae876d0fa21cb41a581d10a62070448c864f0ed21a0c34a83e325fe127414186ed03ca07740f58b91071a46c42a7927316fe05ac2f98d4709d632cc56e8c05040a1a344f74495803a151419b43e38cae005400e86450eba193c3b684551c26007c3d0424b87c609220e8c1c10cae1a54b0341c18cae005400e86450e5a24643ae864f0fa21da43b6917b0c0a1f8c6678e13092a1a54446946d12d2115c4ca824b0dda003c6dd838d111256b4af9841510020e2c0e081d0911b) (ReplayFast.packedGroup 6 0x136c42c40d5a7e2566420d8411004e010412685f1052208e406a83510cee126435386a90215035602093f12b32009c20d824d047210440dd81f121aa035410c424d85ea097211cc65b2315086686c90cf21160b2c01c943083e3006c5ff4027804e066cacc83e500f6066c208841b27e21eac1418675043226e43ca875703e1086633a83cf0091009e013821900820574179918b0cb606dc10c402784320cac159959908364fc402082db05ba06ec03d802710ca08e486e90e521ce03bc2ed940a84730864acc8041065601ec013841127ba0932013c29112fa042437e802684330574acc81510822106c11c85f111ea357410c824d0ff9086611c85f12b32104420d815111ea01048c5801b016e435432d8219184508e6acc815d0822106c00d93f1008209c473982390bde196c1f342398472089421d919109e508e611c88651b860c02138cb3d044a26c422f81430472148c43284c3194a12bc2ce9369191a11d4760425d94161cdc2a941c7892627020d1d3f91e6a068c23287671e75068ea03815f06e506562668a4e8323207c40782f92346001c03b40e583760b2c82940d5a1161c2486c40b9859a1c0ca18406386d255d2025c01b041e1ea414382710096016c03186550cba0b8412e88f080c7012c02d8287107a09bc13887a928aa49ec197937701ca1cfc3b4838d0eda1d7439683b5038e0c3c37781f5140e018c1f083ab16c1018e02d820f150601fc544819500c6057c78580d5167a0fc48584063817202fc1208a0c80971ea413d804b0b7a19543448191137235bc03141918f5209ec02586890caa190c143827102764ddc29881a3150e1cfc3b4838d03220f44a5a8a831e122a645988469146509ee12e82868097012c669865f0bda17bc031819100ce45ec311831301ca071c0324191850e25c4137827104d206441c6876d0e5a0ed4186842516c220a41f88b2e83232a0c2e98425161d018e0108b61161e28d45b48b6301464762025c28704e209a410787a90cba012c16f87430bae23c4315845305c2005c00c827b07660ee43b792a10322018a13dc7a9050e09c42a7804b02764ddc07388db0ede0ed4190949f06a210942cd404b8762012a12ec6070c161a043d4843904ce20ec2e287f70c0618342e3822f04d209eca2a8299053e3754082825d238e39ec651425d84ba2f0c4fe425d837a27749d1847725f2097214fcdd5020a308c8af815d04490a66303860b0b8a1fdc41d827b0c06183414c8a6b0852150c0de42999baa181c305883b0f5210e43a585c50fee171c33d826909a106462c7859303210a2603d807f133509fe34492c90ffe1534136835903e9027604e8c9304be0e7a123c01b296a0082122c0a101462a520a0c68f1065039e3b680d38e7e138201dc09f0ff5000e03782470eda000c23d803b0e7e034c75d842a81a71db43b38763048e000c32a82910cba285403780d30077006c3b38763048e000c32a876d0522197450a859308f201bc3ad85770e7e00ec2988545079a193c330829f10d2299201dc291142a02ac1f98793027e193c3df863929221acc26080e7093629ac2b0400380de091c3b380030e6e00ec0a0801b05f62b5453a8c7f18ce12c479441418ece091c001873700de1db413f403b80de1242001c01b00064ddc037828c80071db40a082471e621d9c00194430a2e1d3c72489f5104a3c92001c76702823ccc1238f310bb60914037876d1e4600ec795869b09d2006c03286f30d7a36742ca88cb0006151c14c403b82823c8c122806f048e1db43b18767007609fe00d806480773ccc49695df0aba13540438f17057a00ec38a4245828201bc00d88df1e51050603782470eda1d8c3b381412bbe09fc3b38763048e0504aef801b26ee14c4037876d0ece15dc03288df0512503c6c182a715810506037876d0ece0504379834b0036150c2b388df281e0a9c122434b8282006c2a182fa828301bc0a0427f8036019417d41418eda1d9c2a280d3803606f2037c2470eda0a443ad80150cb6195c28286530dd2310c037814101a602aa0a0c7e70d4a028c29140d384fe4ddc03786530cae1db4148875b0dd2310c557868f0ece091c282865b002a1d8c2bb85310696192c1f681410146034a15dca9f12662a5213fc06f0cb60054294406f8ca6195c3b682910eb61ba4621868f0ece1d8c13f839300de3cac2ae82ba80df0acc799806f05ea510c7914393802a1db43b3875b1e523c84799827f0a62194c32b82910dd2310c12385050cb615dc169873f01a612bc1f6434b8ece04a41a5427f84fe194c32b876d05221d6c3748c43155e1a3c3b382470a0a196c3b1839326ee1644b0387b5199e31c40558f331e421b9c79584df17610e4e13f86530cae1db4148875b0dd2310c5578767048e141432d8f2115aa581c2ca8ccf0e7e58bc55d427f8ca6195c3b682910eb61ba462182470a0a09fc3c980aa84ff194c32b876d05221d6c3748c43048e09d62828544848f1a543b1875b0972493c3b1875b0972179c3b682910ece091c66188f90b32191c09d927b00360a3414385c924dd091e2a187630eb612e434a9558848b021c85a90972a1e5632072c6e50f1a15fa05cccb705e22cf2055cf2d0156426c8e6835d1d5602e442887d91092205c123801b050e098407284a1205e00f41d190af0bb2096c122884d1056))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc56e953325fe033433f89cf23be076c14742438236029c15b82c0833f05a43b4819f03db006c6b1419f83da196c0cf41ed803607b211fd34b10c107b602d87570ebe1de421c8769052217b40b4873f1b26068e2e686a919c9067e3b4801b02d2067c6b1868f0ea1067e0cf8769052208fc3ab875f0bda358c329866f0c9e15120cfc769052208fc241875700d21d7c3b385ed1a8e105400d80210a52068c12186cb033e0f04a4a867707562c4425585d2833f0a44329866f0e1a37540cf81ed07562d52121c2910bda4e1436a82bf1b6e0d543548675243908fe3b482910e4e1c8c38985050f19080600a801d0a09063e00a80310a52376c50640918cae0244a3582010c8a195c04884570e9251ac2a6818f071102460078091049508066ef81fd8cae09ec39f8282831f063c3c080cd298a09ec1b0419785be135a0c0c3b31e5d03261f889628163250452b40a5857609140528a4280632c740188aa9048602c45c780311552006c5208d8d01924bea058c015148200c45548b1d0cb62ddc2578589126a2d7c0588181171a0054520865b16ee12bc58e80311552162449a8b5f129a207441a8dd504fa2c9c05987b916a20e0c012881a83030054520865b16ee12bc58e80311552162449a8b5f013e05ec0c08cff01660a120c0c03115520054520865b16ee12bc58e8589019324d45af80b186f2375459e403180622e3c00a8a41016212bc32d8b76816300c45c781fd040100c6211801b01922ddc58e8181171e12b41c78207148236b40ff80a3047e2e34ac3940311a237743ba86650cc6227444f88a3112221ac3ef847308e2272c92b85dd006210d40ea80b1116a065c2ab40c981922e3c0c0c1fd26ed032600d838f0b261f8c9bb87a90d06081c58e82871b5a2e340648181030608241b981e0841309b412a8747051d03264b681c5073a032424a4201a6ee2d7c10087a3163a099400d8a41051a0e7c2d5898f11462d443ef935d0cb651b41048b7711f62df21cfd37700360a345208265171a2c745af87a30a6204ec03583730cb646145bb43738af22e12132c01b26ee0a0c5af820114820a3433a888906ca4ee48f89529108608fc29887e116ee04ec988806b24122df211fc585170907f618d80151482196c5bb823f16be07f45c2423f802a290432d8b77095e07fc103827d07662c7459380a301664d0c3ed87df241a228c6d68b8d0af616a43b98265047a08fc9ae8b50850b09f459342438b0e2e120cfc7a70506234c20a82df049104ce6e18a82813b0a1434189ff2636027434786950bde194c2a18132813b090c1428015013a02fc1cf868313fe1a5c3478695296a0b641b983b10ece1ddc54f819f1be62d0a1b9c9f505ea2cc2121c09d296a17bc1f38011073e0a1400a868313fe1a5c34783730eb61d2c3a487450eae1d6424687f905ea2a7c52b8c1704862e7a05fc74f2c0204ea04ec2850d0627fc34b85ef017e02743068c7d22f623c43f4409da63602fc3a78285002a58041cf868313fe1a5c34786950bde194c316870d16221a9451b809d1cae3ce47b78f071ee200bc16983a0817f0a1434a85ef017e1112067c68f0d2a282437440bf873e02fc14280150d1e17bc1f3800d001e0e8c4dc94870dd21a043ac874907b64da45ad81e1019d0e8e2f783e70022003ca5a8d47073e0a1434189ff0d2e1a3c34a83a31982191422b856511d61c8416c8eb5050607940f5859f23623b943b388a916610e8e05f83a305090e7e05f82850bde09ec1cf874f07474da400a8d96873f0a142f78695073e0e8c09d439f850a02fc00a85ef073d0e8e2788444873f09ec37683938936365a1b9c6970d1e17bc3298d6f05c102fe142868313fe1a5c34785ef017e194c1b983650eba0ecc376864f17b21eea1b9c39306e617bc43b828487270a1434785ef0d2e1a0c4ff865307262fb432786e90d2a0dcc099862d0f5a333c3b78d0f1662510c3c44393850a1a0c4ff85ef0ca61a3c34a837302664c6c34b874b0e920e4c3868b7716e22d345b991b716dd0e4e1b982850ca64c6c34b86950bde0b7cb034373850a194c34189ff0d2a17bc3a794b506e61e0c478874b0eb6183c46a838d870207242e98a9486e70a1405f837304fa0d2c32493bb012617d21b9c0bf050a1a3c38d85ef0d2e1a0c4ff865317da193c3a7853106360054141833d25fe0f9c0b3800f00222c8ca35885d19421c2c57543698d0627fc28286530eba1da43278add06ca2cc41c687ba817f0a1498d868313fe1a5c34786950bde52d41f3800f0022010409d874f16222dbc3298505017e174c42e9487277633042318ca105b209f45b887a116e62d0ca2740bf8eba1db43b4864f0f4202fa1acc1c9135d0d2e2e98b10864711ac98d4285803625642f7945511e20d440c58287051a126c0258de503ca2c4425585d30eda0e3c2b9897505090c8614687a9071e01a445880bb2502280413f8278862715dc23e430f89660c3c6188c07063e3172187c323126d0c363668e68857b0fc46d742a7807a00d47a1412b900204aa14fc7a5125e0a3a14cc01d02ba330c40a849d100201747ce8bd7124e49220e8c3f103a109ee32288570cbd09c6147924b0c521cd212ec8df26d24eda11cc6750ce6528a06ad03d04b2097c78a40d3892e175407e86b4804f009c06a80d32969086639f93808217) (ReplayFast.packedGroup 6 0x7dc1b885872842040c5ae831f004a2d1a118c13f170e2e0c2998231056e2cec25482ab16b90ade1188b83027e2e1c29985871b8a0ada118cb83027e2e1c2998587003628fc0fb8b4f04622cec91c855f0fe22e2c44f85a517be4c345ff4231969e2e0c09f8b870a6606066ea92b716b904fe00d8a3f03ee2e0c2c38181167604fc118803106e2238c35d94211142227c5ae88d70fe21ea41059239169e0e0c01283bd168e0c6c9ca4231803628fc0fb8b830b0e04fc0c08b3b0a821b8c15d820b04610aee5c18587056f2d741ba928a827f04fc5c1801b147e25ac29c8b69006248541ca891d0f4a1b8c2ac8b7b17fe2d7414783e9016a1e8c3308d4e83032e0c15b853900620ce40c042b79baa2d741558b8283af00840eb41c990be0722155d2b516350a862de85cd0c8a19da0f9c1f321e907e615481f90fc90a160109632806f118401b4275803611642914111850a150c09d807f01d600749f892e30c4a189c6ef82a1198624fc6e3819b003e3664088865528d61db413a42a18c420074495867907a90a162a18d99003a1ce439b89d90ed2150c09d819b0ca63aea13cc26106c6185413c40a7853a029a140c841055509d61d5847d062d099620184050b8e57e20d1c1a3186d090e07e8021025908c62ac8395067617ca116c0030edd06063d286cf11d102c62c484af06de05e479d87f51bd6060441a8771056a0d12052c2bb014a02c20e7c1cf0841082616082cd0485081e1a8849b0acd073e03784248383003c00f812d03820d64049809707022a549bf857925d62b1a0e0c00f003e04b41c08ac48293070401081c1039e0e3c1038577038a05fc500937704121ea403480bb0fa6052480641cf838216142bd81cf170107d60109382839f006c51d84af1b9606143a48b590f460a341418b150f4e19d40518889051e0d940e78a73015e080c0fa4209840e061401081c48383116c48741af838206bc0da858f162106d625784ad0a4e28c20d7c1c1152a07ec2bb81af161a1e8c8f8839706d616a41b2831b05862c2c44f858f054221ac58895810f4a1b3c00d88e90a5211c4216962c835f070454a81fb0aee006c518858f162214a458a81b5035e03740ea80b329d62c143cf827d163506be3ee87df0fe2228c0d7896706ca066c01841c18c2e15dc2ca94dd16361e7c91584b3114622f423c922d2b9a2c1424d8b12836b04546ea8b068367242c30e412980420722093c9bf28d9048e091913f05a64352091ced7227e20b4899802f2c7d040e29b93c9252a139a078c01b003a133a062c20904f101267858030804313ac09181270406012401081b303ea1c3c1a3404989d6048c09386470459008627581290246049c101801b003a031407881610092066c1978827077601a46d680210ace1c3c24a839d036a1f8c05d876f0d1224fc91a8067009623c432e81c080430074347865b0ca6195c17194b50a5600843c9810280930124078c0c509d6048c09381290406006c00e82312b621cfc1618283051a1c3c309826503ea06d400b8733030a20a497f8ca31779031607880c5046313ac09181270406006c00e873f05060a3438786130d2a099400b807b0e6610949c094b481e3031409181270036012401094432bde1d642c580cb0cb601a405d804b127e159a062c0f103361cfc0b080c481e30a0c02481272b6213ac091820300360074387861303ea06d400b818505aa174c39992ff19461c62024c123024e04a400d801d05060a3424a826501e208c402442658cea24fa12acd031ea1092e8458e9f211240a48488855210d08e63d2830c834716fc0d1419185720642110c4e50a29026604c8dfa8403191c1844195883e06520fec4110b7507e600a8238839f1aac0e741db8036007209cc65506610106020813883830794196419f98d61ef20c7c69f03f1030632e80c08313191c11041538d8a0fe2037c15f031e10540fe81db033e0a0c4698683083e006c20d816900d614c40a985430a7e00c4100818900de2b2a0c4c189122a1354178806083132c7c4a38f7d0e0617e411f811a82a7063c0fe819f03b61a3c0b4805b0d2e107c0e08031050609bc20a88d30036007420d806b0a6205940a9807f0a7e1e0419985ad031208045088512840328ec5ac8b790f3a4cd20c7c1db031e06ae00d8df4831f076c0fe81ab0496057c0b4819f04021a5c00a81730d1e4e0400a8ddb031e2b740e48385165d06ae0d58169143d092e0fe81db050609841b181690eb609d40fe86e90d1e076c141826106c61bac1b341ab83fa00540ed828304de1e04347816900b61a5c0cf81c1238e521c0b28173049615140d5849b25fe2f34200864523be0d6c32c82808357188c0d5859b0ad21de2125c4370a8907f61f281db82d2067c00d815f03b6105420d841f03fa0a1c13092ff049609545ff8add2032451488c90fd157a347212ac1db082a006c0fe828725fe012a125c1db082a006c0fe828725fe150c20f841b02be067c0358531049600c41b88bff145614045bc93351475092e043803117fe1c0c7f341fd83b61cfc1db827d0d1e196c20f841b082a006c0af86570eda07f41d584971b2e0da20edc1db0d2a006c00e850503b61a3c39f83b7003600742a286570ca61d7432741db8e7e054c0b2815f0036067c6ea81da848b1dfc36987170e59076e1db8383050e)) (q (ReplayFast.packedGroup 6 0x10bc3e341058f860e1c00d86d30dc211ec14683b3017502ce00d81050dc202cc34a838708f61f0c09287410175049600d810501661a54370840f0f86081c2f78419083a13f41c3847b01be28a41808a2f06a200743c7862b25220c0c2ff872d124626cc8f38227024a4b24345412583c227942c08cb08167006c0828125050e02cc1414125803604143708133024a103497f8d96824b041400d81330dc217bc092827b0725049609581050852006c09981250d2e19d437085ef003a194c1d282df0e1a0e4c475925928da1b5c25f8433199d04ce32d81248257041439d806f024a1b842f7865b2c0d04961f2801b020a1b8413e835109362ffa082c1250cb60412092c01b14d64bf400d810508ee1b8400e8a6b050e0a3424d80cd25fe19fc1dd83b3023311e4322844b018b197433682df1162236c06241059bb60054aa841038cae194c39540df80422cb2067c8830e3a4bca005c00b0186006c00e87a70cb6195c32981050672037c1b2816b0eba1db406782050d1e038e32785290f7605247af40df8f4e0414195810301860a0c347878916fe037c97f89cf0e96181206fc7a70cb61a5408281030036030c005832b0d1e1e245bf82830672194c32b868301be080416f826f0872182c3ab875b0e960bcc3de820502ce174c07140df80360f7c06f41058ca6195c32d87a70186006c00e82830d1e041c08281190e92065c97f41198ca6195c32d800b01860c6c00d801d0506041c3a4875b0e96020410286df21ad041e33e8bd9067904160c087d10679037e17d80de819f126c141400b8016196c082820301860c6c034828325fe1c6406787530aee560a067c6950d1e030c14186530cae006c00e810705b2033c48c833c820f09bc08389870bea223c19e41058cb6002c08180c30636006c923817f030606144ca853104ba1e9c034868f020a327c08c410587220cac17987890561002e08180c305061a5c34786570ca60b7c1cd800b0e0e0412005c20300161e1c203875b03e904161019323050a58d4b0a849d0a4a140c340875d2501040e0b08695003600840a680c30d0600743d3865b0cae194c17d91e305061a3c1d2810312f60acc19582e905b60b941ce80df04a213745e687c10f26294c4f28e0281bf4c1c06f4103850609840f3833d02823044117848481bf0a547258f3d1e6a3c0c2f285628187030c19787af0d1e152c00d80b304fa0ecc0818b0e8187030c059827d0766037c00d81038de2196c6ed85d281bf040c13e83b3066a0cbc19d853b0d52094a061c33b065e0cd40598b9d02060ecc10580df133a030c0f581550b81030e19d80b301be26741978335173a040c13e83b30f5e082c061897f0a8a1ff206fc0df020704940aa80b3066a0ecc197820b165e1ebc112810304fa1a3c0c4845309960412092c33501660ecc19d812b066a02cc1d987af04161a3c09293230fa62cba092c0b307660cec00d91c7024904ae5ce83f3136104960b4827d2a96379a08ac65b2635037e34783350676006c00e868706cd02ce32d824701661b82061c5b90752132a059c6950cb6030c13e83b30f5e0cd4197801b003a17bc34780b3001a003c00882332776051c08a840d019e0c4406f4115803610a431680df8ade089409f40c38cb6095a059ccc50dc10166240843e80af039c011c46b0759006600c8d5500363274370828d23ea21b439f4019803604cc5b780190bd206a40b282c90036007401180571726248c352405780ae1b3c00c4057804600640d482c91aaa030c3928559037e1b2454f8b31022a015c043909724e6109a02bc2c70ed20a8c8ac4023803206a40b2801b0c22008c06187250e2202ac5ba8a371662212c163866107c64352011c2b3035205946aa940721ed00660d482c9003601ac308805900422a7c00c8b75146e07ec5b7890f18f651e43a6866105fe2db200cc059003206a40b282c91aaa006c30880232b4202cc02b807b0c620a6462f8c650df229a2059c05900422a7c00c812503520b2400d801d0c2204ac2ea80b314ee51e453d40b380b2006c00e801903520b24092812b0baa3554ad086110a6614e405986f9191e156464a40b3990615646424023824a00740358c8b14f23184011807b190204ac2ea4059803206dc00d828d035205941e3801905ea0bc41db83b50f3218bc17a837f05e2225c2cf85bf06a500660d482c9003601ac30880190166037c97f828b0766057422f8c1b14ae2f9c334805881bf057460a81650592355465b814307fe3202059c019035205941648d55003601ac308815d016632dc0a183ff1916008c53c40b39836008c52b40598166037a011c0b50cce037a00cc1a90032008c00f805915ba2cc202cc0211191008e59882bd13aa2b7200cc07b00b6016400c81ef0c62008c15682bd1811059600d841f032a05a40af816503de18c48e3850d01062b7438b805b12262afc59841a980fe3272099c8df082e04ca0c0c6570ca62464396413f946612bc598410383f21b42012c01b004a2a9c42f83e51706040c5c58579003628fc0ff819b0062238c29c88a111ae1cfc6ea831b065e2cec2c18b468207006c0128aa7040600840c2859110be0712012cb83003628fc0fb813f170e08c40188535004a2d3c2c388e3113e1fc40d481811675009611880311706223459d86bb027e2e1c29a801b147e) (q (ReplayFast.packedGroup 6 0x4ce42284073aa7e01ca050c49f071603fc0e6409f9986249414f403b8196036c57e809f007602c40508b6e81b7048c065c0cb18b5031e01080c68197006c449403b813e31d4058801b1516041c04f820b01ba312c00d8a8b0196326c05a803b195e05e41cc814703ee284c3fd8cff139604bc2be87dd0fbe32ac3f888a30e92069c25d844f021a14c429b816d01e20494654403b82f20e646ea801b151607dc50988c3072a30e46548b1b026e00ea065c01b0196036c65740cb841603746258147013e1bcc3cd80eb19561d244318447019615b46549399111612dc29b84fa81d7006c5458651113e1fc46d48bda81bb0e0c005926e813f027c09f8afc813f006c63a830101b6027c2bb859d0afa04ac655409f963603ac00d8c750602036c65780dd013d03ae1bc8140813f006c545809f25de312c2578b6f060207dc2188da903a605dc65587550232111c65485750db2139c29b92de81bb1fc444f87ef1122006c54581f7095e0c045b78c7501b632bc2d384e70a6232a41fa93750232299c25b85551955036e105833b0a86066c075828702762f3406689cf00fe2a4a058cb1b1baa30ac1bc80b116de006c545809f0b1e32ac25e87f1113e1fcc3ef817b0aee481c06d81290a6201ac657833b027502c62bb8b1b1baa30ac1bc801b1516027c0fb84af016207540bc80dd18961f7c6e288a31b4232ba058c01b151612bc58d809f03ee06b49038deb0fe614c43cd87df195e036c19d835c81432c6c6ea8c2b06f2006c54580a10b123cec1c180b11895051e1b5836f18b605066ea8c2a8233006c08c8300827f006c09cc123051904ce00d885e8257006c5458c75095e2dbc1808caf0196218c2239399111632a4a6c949e82531e6c00d8a8b03fe16a4328857715fa00840e440cb995e1e6c450887300362a2c50980cb085a111c2268c9b29c2122c298853707d232a49d1865d1885049603f83768197163c3a48caf0f36228400d8a8b14260494a708c751936032c54483dd08f9049643781d90b1e527c3a4844f195e21cc41f801b1516284c298853718ea32a44318c9b060202d409283e907fa148424783770cc201fc1338c8918b60c6c96c4125a03621bc0f1852d0ef61e2c09c412380164dda08cc86318e9041e04f8bda820b002c09d41039c8639541108e5c81c7391c12d8e8481bf32b408780ed1d3103160e5883a818705643f640bd80420b1205bc0210a5d02ce80c9145179e3b72057c51904c901f651c8f6280f70f5c7f14065a1f640240ce8ebe808b0224220843f0b6615241148e7e804b11ec191400b804a0804005801b050e0a341978bcd00950096005801b008a01bc012828d076601f403d833b00c901f6005801b008a009414683b301660cd40ae845f165d009600d800b01660a341d983b9050e17b4022806f004a01ec0b98335065e05743b39503064211bc6b940258016009400d80b3051a0ecc143804500d652546f285d3015e2c4451881490e99011600580b3003602dc02285ed292a0a1c1e087570ed237943b3806903ca14a42b9834b1f9a3d7a022c00b016e030c00d828d07660ee41dd8025050e25c4022807d16622c1c51980a3018901f600d800b051a0ecc1dc83bb016619ec68781890e96236c5a480fd060e47e405e830500fa174c0d740c5966228cc0a491d910d22ccc330849b019a377c24486d68187006c005828d07660094059845f050e01145988b0714660524051922b23b2227c6fe8b32808b006c0058044816f030c05b85310166002c00d86e107ba103423d828d050e0ee41d992ff0a3a19c40b08380818702dc298800b004a1e7c00d8a3501662fbc45188bd245a2c8418d887516a607fc00e83bb07664684a958b630cc2030c97f40b780f602dc062847b00160094059801b051a0ecc14392ff146a2c3c5b185d323b219040ef40c58016009400d8a35050e4bfc5b18667132221a42168312816f01ec005801b003a0a341dd83b3050e02dc33f80c38936033408c40b7801600941f4801b146a030c5b1407b8dc211ec05b807a81871e7c47040b78016009427883e906a2006c059828709360a341d983b9077611ec00e833b01be0cbc19a8371016e174c30b88e1162502de23d864704da4b240cf866d018a1fb423781c080f7006c00580b3051a0ecc05b801d085201ec0ae8e3907022a542e986470dfa4b242a68289100d002e32d868f01860a0c005869701c6040c010820302521a0437085ef0036007432980690eb62abc08387890a3d040e071800b0166030c14186e10d2e040c08294b516b60e049bf8a94820b194c34785ef003600743a486e90c9e1dbc31686a30e3e26cc97f92c308a9040e00d800b01c6194c34780c305061b842f78697003a1a043ad81030ece4b6c5578c43020e0bcc3c48ccf25fe0f9c2ca82a51de1038e00580b301861a5c37085ef020a1d741b2868f0036007432981810eda038a082c6e10bde1d740618283003600743298391020d002e06180b30636002c19c954b1a25002e06180b30506006c00e800b0f06194c32b810680171a3c34b800b02c605440ae827f10761cb43408358816f1a5405b810509fa006c00e878f2ac902de0598105024a1f0c1c384fd0bce006c00e86310c560c0c3708419081e10742ff892306a211ec14689b311b60cd48f3867b016e048a092c7650eba) (ReplayFast.packedGroup 6 0x13c21f84c501e618ec37f8bc5090d003e40587cd100600ac01b80d7223a447c03880070109002600285e30006116c0048fef1fc200dc5728fd51f1a00b43494009800a00acb1f40058bde4fbc001847b08ee116c0058005002622948aa8009001e178c10d880b00820144744825b008901468aa85e30436200c8cd840d00a22c3c12d8e8d034213fc08f8cbb1d1638a474240519cea3984046863f08fe1f540198e70808b3b3c73684ff19f5010600d80030026455400588a5000a002400785e3043620143db88091166103423d802d0c4600cc26495611daa3aa473f802909b23b82019c40d015d00b6323801b08f611dc46c8296801f1034001847b08ee116c774811b1da6068408f8089042a3b8c12d85191d1e56c41328649001e022a004c0030026455400588a5000a11ec23b845b00123ac47748ecb1dba046c3e58ed30342047c056831d1dc63af412d8e8f0422006c1e58a2100523bac2ef85f7047e01543418e8304e621bc3b280c10f6900a620c81128013000c0099155000a11ec23b800900523b3c27f8e6c8053132400588a50bc6086c401919b103e116c044802909fe3b1c76c806109020234220843f1d1a18d42a388d514c60cfc0e18e9a80530224264800b114a178c10d88032336116c7378e6b0902023421f8e610a8e0f2c53182f116650026001801322aa002c45285e30436200c8cd800508f611dc22d8029005a02240048e751ce239bc735854900b1002604483c50bc6086c40587eb1006466c407800b006600247568cdd1d8e3b6476f848101de46fc0e3818f08821ec402881990dee1bfc31b8053246d00262f181a1023e32b400480df1daa3b14003825f04b6120475b8e8b137a09841348044805b3b3c73682211d9900a6001801322aa002c45285e30436202c002847b08ee116c0148ecf1cda068465d80091d2a096c5318e892616191c46a86c68053455400588a50bc6086c401919b101e0224016804100c200a40438e6f1cbe12040568823120202340dd826105f239844de8e6280c3466c4078ead1db23a042408901087e0be42a38a631d3501067638e6b0342085465d825f04b63a4c7598e8706921b1a016c0890bc6002c452802d1d8e39ac0d082151976097c12d8e931d6608dc743402d811212dc8aa88a50bc6086c40488b310161fac401919b005a3ab466e8e751db200cc2408441087e16dc31b863b0aae1b0c41c86f70dfe22ba016d155114a178c10d8803233600a47378481015a02340dd80791cc100a60449155114a178c10d880b1132068410a8cbb0052298c2a3858c805322941788e9701c612041e58c1c804b10345b240138bde583c20692d7000a000c23d847708b6002c01a80131d463abc7568ea51d4e17dc0448481004a474c401919923360fbc21f85090a8e1524a538ea8804b010c15982430b95004e00280350bde583c20692d70086000c23d847708b6004c7758ecb1dba3b4c02a8e83004a219c40691d30566090c4224025800611dc76985ef2c1e103476e87cb08b6023474794870c92024c6e64013806a178c166821b101222cc0098ec90e06357c2da86be802700d416685e30436200c8cd919901723b447738edb01121204220843f0b66151c2a483ef1dc21424a534005800611dc2f7800b1ca639747248e510bc6004c96b960f1cb610343818e4f0902001405c40138016000c724847b1cba11dc8aa80132b6233b420680408027000c72e85e3001639241669155043620244598803233611ec72c81031c8613fc23b8e511ca6116c00683dd0026396c9fe8e4f0902023472280250de64aa4a028603092e287c0a28c1c804b0b342f1889b0d86391c2db8a630a8e10f2009c5e326e1000e005874f296a351c0018025232250a401481291dfe0184007809d0026118406a4025805a009206ac4c71d9900b60018d47296a02743a7800b28524554016846d00c3397472480419cb602e4727402d8bde0f9c0018129008100960018d47013a052476c4013803617bc00586b12c3609ecad58dcb13ea0292001c129004a52d404e942900062c540da806080071d3ca5a8025285217bc1f3800f002600b400180eb04f60352030d145226e13b47f340038016062c2a694871b624eec28281b105b209f40308003218103aea5a802528520274092876d01a900b62f7809d001615dc091827b01d60bd44fa80d509ed00960938129005e52d404e874f0016006c0878683040e046401284b109461a42012c6110252351ca5a800b15ba00b4a1886f300490466005957b15ba446488881192c7d043e2ef802f025e04ac09b8087214e428c1bd8f25021e064c12041378c2200bc11191d3100a1edc30c82550e06035c1a7811a825f177c56e91d3100a1edca34861921421c0c88c412ba8d2499c45a84a504c504a609485ef07ce004c00887a70ca61a3c3fc87a10e92193a094d31b0bde0f9c00889710a7e49b2093c149013904960918f731fee413c8a5949922a5048e09184671ed23bec1108f76824744c47ee8221225904662e79110820f444c8399133227e404c15c829c81ff1cdc78582bd167901ee7f1807b21fa13e47e340f18f9a01ca075cc35024d037606e85e9135a0ebc28340dd835603746ea820c81bb002c43f86210c4e1c74388801b050e0444136827081b704442b340cb861e2982058c67717f6)))) (q (q (ReplayFast.packedGroup 6 0x124021802b08361034028801300420b1415e80532bde510c08685e3005e086c40587cd005242cc7b09141224e002400788dc8053178c017821b100a1edc0148a0d19e63d3a02ac00308b601542f1802f00ae086c2a38803233650f4893910f017242a202bc5e3005e086c40587d700ae28347a794311ec1015e12d88531055015682480291e1d014e76e9119104a4512028c54305d617c410783110086068c9ad87610042056c0a7812d23e603ec11d402b8ed2005c015804980164b5c20e813a808317ac94e403b998624942fd4001802e01040008531004600d6005802a80030bac05b85f111e6008c024803b00a635d402885df0e120bf445a9199101e000476182b500a900060008035188e01da028c051222d015683886a120d1014e18d8bba8077002c423853100760136208813a80770bac05b85f111e614c4a21803a8093008c024800b200501262f8804311e63ffc80b82eb016e14c418d8709056a2cf49258021025a03ec3b59011202a15c426d89808083005c01180430082002c024804d202e400c80c85f127f222044798e7d201e3ffc15a8824809b336c024840d0016008c02691452166445c2f882eb0a7a23cc028d1370b5e41da026c049081a106c00580230bbe1da476e9119009a00bc02882b3016601b48eb83a080a342d402180b7048644e415e80a68093002c011913d202602ac89f85f1108e0bac05b88f3226641cc15a82f9053a34f488988210822463467b8ed68083002c02040458086090a020c017008602f435b80170046011415e804120ee3ffc82a8f190e0600d476140418d6e008c15e80b7009201047944049804602dc15c80510e062cf440c80491e0a010601a804119b5014680b8f61226e0be407a404985720a4a022c0170566008c0228001006a3ca47828f191ec20be48cb881100ed01162f182b30046086c40287b7008a41dc7ff84d920a9011615985e30436200c011804919b6010443c8044809344f48098191015501062f1821b10161f3435b8049008200ac20680728093104420d810701550116011804523b64fbc889913d017202aa022c6b7004600ac36d80451db60a6c75340458566178c10d80f1101501067538e7d1d2e170c76a403ba00602ac85690b120aa042c85040238016008a01bc1b90185008e9f892d70275005e01b90fb0016425c01d870921ee01bc01b800b007628ac01190410c8e006c00b88d5049200ce3b48d62802f00cc0059097006e008c8208041008a200c407801704c209a403240178036002c9dd8283050e005c3d7824e807700ec0184045806e08d4153821a8083008c82082c7056a431c1a49062806700ec01b800b00661e143c1883a807700dc0058023208201044c5803a8083002c3c58db10d1e24b43c680970e7900ee01b90fb0016425c01190410c92191c00d82110076026c9dd82e7051e0a9c00b8815123233542f690ed017243f201dc0232082191c108803b047243f201dc023208209a4130800b212e1924323803721f61adc39b803b19ae0a9c4388803101e1e04032403b8046410400d8211053e023c2948f42806f037401190410016006c32386950bce197c073959f11b60a32011c023218e00dc01d86dd0046431c01b86950076002c11e801b01b6556201dc5ff0bfa1cb201bc00b212e43ec01b86f3007643f416680411f8e2184404882f00920114005909700823f1c01b86f3046a00ec87e82cd038e43d401c91e120c61a74271404985ee0c92022c03b001601041789097006e1bcc11a90fd059a3f1c0e390f502121cdc35980a8808300dc005803b0046431c02287650081011687d800b212e00ec87e8037054e21c440488b3059a1bcc11a8023218e43d413b876d21f1010649695df077d00ee0118769218d00de01190c70ed2002c019ca2b0061008e005909704b20b1c01b90fd0bc6008c87d8a2b1a5a085c04a8804804700dc87e800b212e0b1c12c8365047a1a542f3803300462cf494882ef042e1a6c0f94023806e0d940059097058e0a44019802301761a5411e819b1932233c6e340238d2a43f400590970036039c3b1875b0032008c75f802f0616138c40486990d3622cc0d990f50b620c5403d40338d2a002c379803321f2006c02b403384b200dc87e85e30016425c34a861b10161f5c40188171bc22c6c01990ef23ea3d0c153845b0cd500ce92288a7068619a4019403784b23d0c01b800b212e0b1c06e90fb1a5a202441b876706fa069487c4037867e0d048318ded06ca08f43b3838c80671bdc37f8703233d00b62128a3480571cdc0244029805200ac38181e90b6a138a014c02b0bc6086c40585ef0016021cb07840d00521f3403a40298056086c40587cd00161ecc8504009800a00ac2f1821b101222cc00487030b610026001845b0112001401585e30436202c3e688032336203c1e2847b0bde002425b800f00523f947f384192b721a54006883100764ff4a9f8f7f0d0a3f4c3d888231202230445f81310cd20be407b920d03aa154470f402980060014015821b10161f34007845b006e2b9401984192b7200349fe8f8b003600b4014403380063f5c7c7802d0065003e96b86db00ea00ac3d991168013001401585e304362024459880310f6466c044800308f6116c2f7800925ae583c206800f1c3a450489b91170a9202143ea82770d36) (q (ReplayFast.packedGroup 6 0xe40018f5d0016004c00d8f290e120b2c44980d88007000c003c00900523d0a001cef3000621fc7b085df1e864fe4729800b1e521da41658007104a045c7a78381081a503a001cf631e8600347ad800325ae3bcc52c8187247e2702001cf431ec2000c01382b3008a061a001cf4300fa000c779800f0836103472988251e9d00367a1800d1ec2009415980b7030d009e7b08f43004b000c0158ef2801b3d0c7b192d7083256e4779800d13824ff44018f4f2332009426a8509004e01048e88f04804f3d0c96b84191ec63bcc4e095b90022061c404802509aa146c3598a6327e2394c00693fd1e9e013c41785eb0bc61bcc394872f1e5201b4192832701a20bdc1d382b123ca1a342774025a5ae0002001cf631e860b5c7ae802509fe3d7c23d8002804b3d8c16b8f5d00721844012803702d2394c2ef856a804b3d8c16b8f5d004a3d0a00ec00b1e51001e01c800701da007478c802d1ca6009c8e987c90d7100b67a193f901c24fc47ae81431e9e3d8416e94310e123ca2013c0dd1ec1007607480ef28c63d6a00ac01300161da40f64005800a00545b083172c0d005643f805316c1004e34a8035004e073c02185ed002a007434b868f0762194c01680270ece00d432d87570c9e1c7c05880128087014402186950cb6009c02a85170889015634a8035004e073a029c09d039d014634a80350cb6009c21480030849010e34a8035004e17bc0e740358cb6009c347802d0e3212740218015001600d400e805103ca0cdc8d84051805a1c6402180270d1e127400a825d006a002c3b3855b07b202642d0811d081100d632d80348087009cb0e4035805a009c38c8673002a09741ed800b0f4e024401392ff002a007415086730cae1d245f68174805b196c013802d0ce612740ee92ff26d2002c3d3816b24de0a0a016c02d0d2a005400e8056805b00d40168695004e005400e800b0cb6194c03487690d1e187c021811505f6005c7948f5d1e9e3d8439f89090e12483a021c02d0d2a00d432d85ed004e581a01ac02d0d2a00d2016c06f005900de7948f4f1ec202e47b1402d804e002c016813b0cb61a5404e8003296a05243b390b11fca450488a8ed905962092016c695001604ec2988027084a0054016865b16c602d45878015003a002c5b08149014600dc5a9850500621e742d1403784fa0f0a013c027002a007400586570cb61e9c329874f006e19cc021824900ce2f4c170404380de009a01bc0270cb61d3c005803700de092201bc0270cae2a1c5e986e8804f009c0218037018d009e021865b002a1a3c02880370d2a007400586570f4e1414316802707ee2dfc47886990a9e114c116810503fa0bbc8af8b3d014a282c5788ce326de00f437d8b011ee1009e347862d0f4e014432d800b027601740fe840b0b8e182434087970142009a028c043002a00741fd868f06cd010e021800b027600540b98d1500ba007432b87a70ca61df43a482e30f7d010e01b800b002a04ecad4803f1e8e37cc68a84f10d2a50fc2e386090c5a1a0425f80a100c6093201bc00b0f4e1d7430287690eda2dfc00a865b017e05ac347854f0716009e1d58b6e8027006c009865b1b2d008e00988df040a11dc97e401397fe370c20685ef17fe370c8ed8104800b1da400940018036001408a80270016008c17880010bde007401b80430caa384465f8b3d04562832026ca5f15922c6a021c005263500de00281390cb600da013c0430046009c001865b000a006c00582f100023844a07804d048a0e32026d40f11b6117400140438046009c2708002804f006c34a80050016008c17880011c22009c0b8400580160c64021835100360074005802305e200042f7804d0836000c206847b0caa081c65f8c23000a06f4029828704c201442848c430182087c1368baf00aa13fc59a40518036010c026841b0046002c1788003000200742f78655197e06f459e8351250e21bc146838316560db459a404d8086006c005802305e2000407f8c23009a370a021c01b0016008c32d8003017e1a546bb40378016008c1788001013a00dc34a85d101fd009e035800b00460bc400293f101fd008e0218023004e0d4400d80010016126c3c887670ed21bc41c68a1907ba017c6e14043804e006c00e80010bde002c3c887670ed2308c1c6864707920312013c01b003a17bc347800b0f22194c0624023822a1da400582ed2636006c00e940f000217bc32a8e11018a0f241c640018016000410480590ed20392000c02300a20acc2f7800b0086000496a884708b611dc00d801d0eae1da4034865522b204b40e581210e7e339400f80fb01960d7c040854d004e092c02fc8810099000615980b7288601442f783d10016457c0e8805f0006583c23b801b0002081c3e2830110be28b202fc00b19b6013415980b700a2336c1a8800b22be006c00e83d10002008c39b80430bde034c54186550dea0f4c13a40238046002c06e820880b30b1c168808680a3005400e800b0d2a0164282805080b3002c15e865b00160824a2181d1013a11b406440518d2e1a3c028405780161412028c2b30c7901261058eba806f5894001402f802e00ae00480298bde004c96d40218036002c6b140138036002c10c400f99b6005a004c01719b6000600b8001009200240ae816108521834172805f274a00da004c0170002) (ReplayFast.packedGroup 5 0x112c1f28021076a01fc0124029801a004c1a88015003200b41f88013002a0064005802901fd00b600a8019001603fc39b80ab13da18cc0058d4b13da13d400980c9094e1c0401b400d804e00540058019002603fc24d800d19de04d48af4019803200b4a8182a90026002c01383e501ce236a016c02b020203f4009800b02de01240b84019805600640138013001647ac09e820b02de01fc07e856702a61c3c02583568057002c09d8003802600843b2802700de002c3ae80330ed200b4a998f0b001e039c01f81d70056000a016c00f00421d743b280270caa197497f867f00ba00b2013c0130ace00d40138002806b002c00983e526ee00d2010c013004100ae0158bc68037006c026403f83b6027a01ec01b022100e60ed887c806f006c2614035803614a2019c1db065100c60ed8310805b076c167402b8036084a014c01b1a21009e00d8bde804b076c07c402383b623c200ec01b1465006600d80130519003e0098566801b004c00d802280130d240c640078026159c001c01d00123bcc0038f5d1c12000a004c0071eba000c0048f6309ea349c00e4009800600247a785e507a20a9c0078e5301ba3d84443800c801f098400380091e9e003c00183d1007e016c04180dd0841003e7ae8f050006208c42d88130a12142c4278f5b17ba4d8c27a8f628013001c005813b00163ca40038f5d000601740048f611c121c24779803f010600c400d8df91b3208740ab814b022209ac13c400980163ca40038f5d04c20d8c001860125ee006420b849b0cfe116c22480cf1ec613d41668442800f003c3798007001e1bcc01280091ca63ca40148f63059a009a014cf290de600247298027058e1da479b4027800617941e882a714fe086c78288090d5a45ea004c003082a01740af80831de605a40088f2905960024398957f1eb5002616580030bca0f441538f6300122d5c7b080471eb500967a7800f0de6009c43f872f1ec63ca43578024804f3d3c7b080030bca0f44153926b004b01bc729400f801e009431880310006002c7948a0d0ed23cdc1a681490ece3d7a012c4130062002c00d80331419003e7a7800f004a21fc20f8f631ca6013c9f1801c804b000c1e881ce801f18c4037800d80060f447b08f4f0bca0a9c729926b0f66013c41287cf28b20acc428845b17ba1aec6db8f628013000c7b185e1007a0b34438920f100620247a788b3082a002428885191e0a064426a8f1880133d8c00183d11eb605f428740078006058477980071ec6061c2808972800f1c9c0184003800e3bcc0018f5d00123d8c4e0818709f22024459800b1e521c142d8400981ba3d842ef80071de6))) (q (ReplayFast.packedGroup 3 0x3c3a280230e960a041578011003e244c1178566801f0014009876f0f520f92002c0010d521d5c00a800f08b6001200ac039001d000600a8000800b17b4002400f8bda000c00980310f190006000800f08b6009a007c01700160af4a03400d9666193400e400187a200bc0004003800600342f380130016159c1f2800f03361b0401e400f80260f9400589b6800700340098631001a000c00a800b00750036007802b001604ec00a800b0032004c0068647259203fc0128cef22be08245dc84d2804b00540068027093611e492c801311b60f92006c027002a002c00c8013001a0d4421080ff00ba00a458d957d019a) (q (ReplayFast.packedGroup 2 0x8400087690006009c3b2865d0caa002c073801311b6567c2b392ff05be377a001c013040d000600080131119000600981f1000a004c09980010026001c00d80030a620032000c001000a1da40058add005e000c3b2802708b6056c004800b27ea56741668d42800b009c00580050002004c073865d1162) (ReplayFast.packedGroup 0 0x1307ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36266 : (runProg 6 (evenMask 217) (s36266,get4 s36266 0) p36266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h48 h70 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7331,(R u1 Z3 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4612,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1808,(R Z5532 u36 36),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3704,Z7626,(R u76 Z185 76)⟩,⟨(R u88 Z1228 88),Z4878,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1978,(R Z5789 u106 106),Z1978,Z1978⟩,⟨Z2855,Z6775,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z4008,Z7755,(R u65 Z446 65)⟩,⟨Z1366,Z5184,Z1366,Z1366⟩,⟨Z2156,(R Z6064 u70 70),Z2156,Z2156⟩,⟨Z3085,(R Z6920 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),(R Z4278 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1529,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1529,Z1529⟩,⟨Z2355,(R Z6322 u104 104),Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z7062,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,(R Z7416 u104 104),(R u65 Z29 65)⟩,⟨Z934,Z4724,Z934,Z934⟩,⟨(R Z1865 u104 104),Z5561,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2681,(R Z6652 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z262,Z3760,(R Z7653 u104 104),Z262⟩,⟨Z1262,(R (R Z5065 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u48 Z2032 48),Z5826,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2932 49),Z6819,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u12 12),Z4144,(R Z7797 u104 104),(R Z485 u12 12)⟩,⟨Z1401,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1401,Z1401⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨Z3110,(R Z6971 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z689,Z4348,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5332 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2469 48),Z6436,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u63 Z3273 63),Z7106,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R Z7446 u104 104),(R u65 Z65 65)⟩,⟨Z1037,(R (R Z4782 u20 20) u84 84),Z1037,Z1037⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6708,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3828,Z7682,(R u79 Z334 79)⟩,⟨(R u18 Z1296 18),Z5104,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2096,Z5958,Z2096,Z2096⟩,⟨(R Z2988 u62 62),Z6842,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4192 u20 20) u84 84) u86 86),(R Z7827 u104 104),(R u79 Z550 79)⟩,⟨Z1452,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1452,Z1452⟩,⟨(R u76 Z2278 76),Z6166,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3138 63),(R Z6993 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4448,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z6490,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z7124,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,Z7587,(R u65 Z127 65)⟩,⟨Z1129,Z4827,Z1129,Z1129⟩,⟨Z1928,(R (R Z5754 u36 36) u106 106),Z1928,Z1928⟩,⟨Z2806,Z6733,Z2806,Z2806⟩⟩,⟨⟨(R Z379 u24 24),Z3868,Z7722,(R Z379 u24 24)⟩,⟨Z1321,(R Z5149 u36 36),Z1321,Z1321⟩,⟨Z2140,Z6020,Z2140,Z2140⟩,⟨(R u127 Z3049 127),Z6871,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1497,(R (R (R Z5268 u20 20) u36 36) u84 84),Z1497,Z1497⟩,⟨Z2329,(R Z6268 u104 104),Z2329,Z2329⟩,⟨(R u126 Z3216 126),(R (R Z7019 u70 70) u104 104),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z746 79),Z4518,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1760 u106 106),(R Z5409 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2549 49),(R Z6541 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7152 u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z7355 u104 104),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4630,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1815,(R Z5542 u36 36),Z1815,Z1815⟩,⟨(R u113 Z2634 113),Z6610,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,Z7635,(R u1 Z201 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4884 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1990,(R Z5797 u106 106),Z1990,Z1990⟩,⟨(R Z2884 u24 24),Z6785,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z452 65),Z4020,Z7762,(R u65 Z452 65)⟩,⟨Z1375,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1375,Z1375⟩,⟨Z2189,(R Z6072 u70 70),Z2189,Z2189⟩,⟨Z3091,(R Z6928 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),(R Z4284 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u126 Z1536 126),(R (R Z5301 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u48 Z2363 48),Z6340,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3256 127),Z7071,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7423,Z35⟩,⟨(R (R Z940 u17 17) u20 20),Z4760,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1869 u104 104),(R Z5567 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2694,Z6664,Z2694,Z2694⟩⟩,⟨⟨Z269,Z3764,(R Z7660 u104 104),Z269⟩,⟨Z1282,(R (R Z5071 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u48 Z2039 48),(R Z5840 u106 106),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2947 113),Z6823,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4154,(R Z7802 u104 104),(R u76 Z497 76)⟩,⟨Z1421,(R (R Z5222 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2237,Z6124,Z2237,Z2237⟩,⟨Z3114,(R (R Z6975 u70 70) u104 104),Z3114,Z3114⟩⟩,⟨⟨Z693,Z4374,Z693,Z693⟩,⟨(R Z1627 u24 24),(R Z5341 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6448,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7110,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z7471 u104 104),(R u1 Z89 1)⟩,⟨(R Z1048 u17 17),(R Z4791 u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1900,(R Z5688 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2738 113),(R Z6719 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3832,Z7692,(R u79 Z343 79)⟩,⟨Z1300,Z5112,Z1300,Z1300⟩,⟨Z2107,Z5972,Z2107,Z2107⟩,⟨(R u126 Z2992 126),Z6853,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4202 u20 20) u84 84),Z7836,(R u79 Z557 79)⟩,⟨Z1478,(R (R Z5245 u20 20) u84 84),Z1478,Z1478⟩,⟨Z2300,Z6244,Z2300,Z2300⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6997 u70 70),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4474 u36 36),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5382 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6500,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3671,(R Z7598 u104 104),Z139⟩,⟨(R u88 Z1156 88),(R Z4859 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1935,(R (R Z5761 u36 36) u106 106),Z1935,Z1935⟩,⟨(R u63 Z2815 63),Z6738,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z3882,Z7729,Z406⟩,⟨Z1330,(R Z5155 u36 36),Z1330,Z1330⟩,⟨Z2144,(R Z6032 u70 70),Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6880,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4236 u20 20) u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1502,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1502,Z1502⟩,⟨Z2340,Z6276,Z2340,Z2340⟩,⟨(R u126 (R u118 Z3221 118) 126),(R Z7024 u70 70),(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u79 Z750 79),Z4532,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R Z5424 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2569 113),Z6552,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,(R Z7157 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7377 u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4656 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,(R Z5546 u36 36),Z1848,Z1848⟩,⟨Z2647,Z6628,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7640,(R u65 Z233 65)⟩,⟨Z1236,Z4892,Z1236,Z1236⟩,⟨(R Z2003 u47 47),Z5805,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u88 Z2892 88),Z6806,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z466,Z4040,(R Z7776 u104 104),Z466⟩,⟨Z1388,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1388,Z1388⟩,⟨Z2204,(R Z6082 u70 70),Z2204,Z2204⟩,⟨Z3099,(R Z6941 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z669,(R Z4306 u86 86),Z669,Z669⟩,⟨(R u126 Z1545 126),(R Z5313 u86 86),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2384 126),Z6408,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3260 127),Z7081,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7431,(R u1 Z39 1)⟩,⟨Z962,(R (R (R Z4768 u20 20) u84 84) u86 86),Z962,Z962⟩,⟨Z1874,Z5605,Z1874,Z1874⟩,⟨(R Z2698 u84 84),Z6676,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,(R Z7669 u104 104),(R u15 Z305 15)⟩,⟨Z1287,(R Z5077 u86 86),Z1287,Z1287⟩,⟨Z2046,Z5855,Z2046,Z2046⟩,⟨(R u113 Z2956 113),Z6828,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4164 u106 106),Z7816,(R u15 Z524 15)⟩,⟨Z1427,(R (R Z5226 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2242,Z6136,Z2242,Z2242⟩,⟨Z3118,(R Z6979 u70 70),Z3118,Z3118⟩⟩,⟨⟨Z697,Z4392,Z697,Z697⟩,⟨(R Z1631 u24 24),(R (R Z5356 u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2511 49),Z6460,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z7114,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7485,(R u1 Z101 1)⟩,⟨(R Z1071 u86 86),Z4814,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1918,(R (R Z5710 u36 36) u106 106),Z1918,Z1918⟩,⟨(R u113 Z2745 113),(R Z6723 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3848,Z7708,Z353⟩,⟨(R u18 Z1305 18),(R Z5131 u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2130 u106 106),Z5996,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3006,Z6860,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4210 u20 20) u84 84),Z7845,(R u76 Z599 76)⟩,⟨Z1482,(R (R Z5256 u20 20) u84 84),Z1482,Z1482⟩,⟨Z2304,Z6252,Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z7006 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R Z5387 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6514,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z7136,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3682,(R Z7612 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1162 88),(R Z4863 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1948 u54 54),(R (R Z5768 u36 36) u106 106),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z2837 127),Z6742,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3980,Z7743,(R u1 Z423 1)⟩,⟨(R Z1338 u82 82),(R Z5165 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2148,(R Z6044 u70 70),Z2148,Z2148⟩,⟨Z3068,(R Z6891 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z615 76),(R Z4258 u86 86),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1508,(R (R Z5279 u20 20) u84 84),Z1508,Z1508⟩,⟨Z2344,Z6284,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z7030 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4556 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R Z5514 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2575 113),Z6568,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,Z7162,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7382 u104 104),(R u65 Z25 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4676,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1858,Z5553,Z1858,Z1858⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6638 u104 104),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R Z244 u70 70),Z3747,Z7646,(R Z244 u70 70)⟩,⟨(R Z1257 u17 17),(R (R Z5059 u20 20) u84 84),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2025 u104 104),(R Z5818 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6812,Z2912,Z2912⟩⟩,⟨⟨(R Z481 u12 12),(R Z4126 u86 86),(R Z7781 u104 104),(R Z481 u12 12)⟩,⟨Z1393,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1393,Z1393⟩,⟨Z2217,(R Z6090 u70 70),Z2217,Z2217⟩,⟨Z3106,(R (R Z6964 u70 70) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z682,(R Z4332 u36 36),Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5328 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6424 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7100 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3613,Z7439,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z967 u84 84),(R (R Z4776 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1887,(R Z5635 u106 106),Z1887,Z1887⟩,⟨(R u49 Z2713 49),Z6688,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3799,Z7677,(R u15 Z318 15)⟩,⟨Z1292,(R Z5083 u86 86),Z1292,Z1292⟩,⟨Z2084,Z5918,Z2084,Z2084⟩,⟨Z2979,Z6834,Z2979,Z2979⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4180,(R Z7822 u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1436 76),(R (R Z5230 u20 20) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u48 Z2254 48),Z6150,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3122,(R Z6987 u70 70),Z3122,Z3122⟩⟩,⟨⟨Z709,Z4412,Z709,Z709⟩,⟨(R u88 Z1649 88),(R (R Z5366 u86 86) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6474,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3321,Z7119,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z7574,(R u65 Z116 65)⟩,⟨(R u18 Z1081 18),Z4818,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1923,(R Z5733 u106 106),Z1923,Z1923⟩,⟨(R u118 Z2791 118),(R Z6727 u70 70),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z375,Z3861,(R Z7715 u104 104),Z375⟩,⟨Z1315,(R Z5141 u106 106),Z1315,Z1315⟩,⟨Z2135,Z6010,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z6865 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4218 u20 20) u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1493,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1493,Z1493⟩,⟨(R Z2319 u47 47),Z6260,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 Z3210 126),(R Z7012 u70 70),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z742 79),Z4504,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),(R (R Z5398 u86 86) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2541,Z6532,Z2541,Z2541⟩,⟨Z3380,Z7144,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3691,(R Z7617 u104 104),Z174⟩,⟨Z1181,(R Z4869 u106 106),Z1181,Z1181⟩,⟨(R u118 Z1958 118),(R Z5774 u36 36),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z2847 127),Z6747,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,(R Z7750 u104 104),(R u65 Z434 65)⟩,⟨Z1343,(R Z5172 u106 106),Z1343,Z1343⟩,⟨Z2152,(R Z6056 u70 70),Z2152,Z2152⟩,⟨Z3079,(R Z6897 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z621 15),(R Z4268 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1517,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1517,Z1517⟩,⟨(R u48 Z2349 48),Z6308,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3248 127),Z7056,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4596 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,Z5523,Z1798,Z1798⟩,⟨(R u49 Z2598 49),Z6582,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7169,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7336 u104 104),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4616,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1812,Z5533,Z1812,Z1812⟩,⟨(R u113 Z2624 113),(R Z6602 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3706,Z7629,(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4880,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1983,Z5790,Z1983,Z1983⟩,⟨Z2859,Z6778,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),(R Z4012 u36 36),Z7756,(R u65 Z447 65)⟩,⟨Z1369,Z5185,Z1369,Z1369⟩,⟨Z2157,(R Z6066 u70 70),Z2157,Z2157⟩,⟨Z3086,(R Z6921 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),(R Z4279 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1530 126),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2357,(R Z6324 u104 104),Z2357,Z2357⟩,⟨(R u127 Z3253 127),Z7067,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,Z7418,(R u65 Z30 65)⟩,⟨Z935,(R (R Z4751 u20 20) u84 84),Z935,Z935⟩,⟨(R Z1866 u104 104),Z5563,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2684,Z6654,Z2684,Z2684⟩⟩,⟨⟨Z263,Z3761,Z7654,Z263⟩,⟨Z1265,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1265,Z1265⟩,⟨Z2033,Z5829,Z2033,Z2033⟩,⟨(R u113 Z2940 113),Z6820,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4146,(R Z7798 u104 104),(R u76 Z486 76)⟩,⟨Z1407,(R (R Z5213 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2231,Z6108,Z2231,Z2231⟩,⟨Z3111,(R Z6972 u70 70),Z3111,Z3111⟩⟩,⟨⟨Z690,Z4352,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5333 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6440,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7107,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z7448,(R u65 Z70 65)⟩,⟨Z1038,(R Z4785 u86 86),Z1038,Z1038⟩,⟨Z1896,(R Z5663 u36 36),Z1896,Z1896⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6713 u70 70),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3829,Z7684,(R u79 Z335 79)⟩,⟨(R u18 Z1297 18),(R Z5105 u36 36),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2102,Z5960,Z2102,Z2102⟩,⟨Z2989,Z6847,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4194 u20 20) u84 84),(R Z7829 u104 104),(R u79 Z551 79)⟩,⟨Z1456,(R (R Z5238 u20 20) u84 84),Z1456,Z1456⟩,⟨(R u76 Z2288 76),Z6168,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3140 63),(R (R Z6994 u70 70) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4452,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5376 u36 36) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z6492,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,Z7125,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R Z7590 u104 104),(R u65 Z128 65)⟩,⟨Z1141,Z4836,Z1141,Z1141⟩,⟨Z1929,(R Z5756 u36 36),Z1929,Z1929⟩,⟨(R u63 Z2808 63),Z6735,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3875,Z7723,(R u88 Z385 88)⟩,⟨Z1324,(R (R Z5150 u36 36) u106 106),Z1324,Z1324⟩,⟨Z2141,Z6026,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6873,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1499,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1499,Z1499⟩,⟨Z2330,Z6270,Z2330,Z2330⟩,⟨(R u126 (R u118 Z3217 118) 126),(R (R Z7021 u70 70) u104 104),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u79 Z747 79),Z4520,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1761,Z5418,Z1761,Z1761⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6544 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3399,(R Z7153 u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3495,Z7356,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4632,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,(R Z5543 u36 36),Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6612,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3719,(R Z7636 u104 104),(R u1 Z207 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4886 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z1999 u47 47),(R Z5799 u106 106),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z2885 u24 24) u54 54),Z6787,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z455,(R Z4024 u106 106),Z7765,Z455⟩,⟨Z1376,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1376,Z1376⟩,⟨Z2191,(R (R Z6076 u70 70) u104 104),Z2191,Z2191⟩,⟨Z3092,(R Z6935 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),(R Z4296 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1538,(R (R Z5304 u20 20) u84 84),Z1538,Z1538⟩,⟨Z2366,Z6348,Z2366,Z2366⟩,⟨(R u127 Z3257 127),Z7073,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,Z7424,(R u1 Z36 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4761 u106 106),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z1870 u104 104),(R Z5569 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2695 u84 84),Z6670,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z270,Z3765,Z7662,Z270⟩,⟨Z1283,(R Z5074 u86 86),Z1283,Z1283⟩,⟨Z2040,(R Z5844 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z6824,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4156,Z7804,(R u76 Z499 76)⟩,⟨(R u76 Z1423 76),(R (R Z5223 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2238,Z6128,Z2238,Z2238⟩,⟨Z3115,(R Z6976 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z694,Z4376,Z694,Z694⟩,⟨(R Z1628 u24 24),(R Z5352 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6452,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3295 127),(R Z7111 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R Z7473 u104 104),(R u1 Z90 1)⟩,⟨Z1063,(R (R Z4792 u86 86) u106 106),Z1063,Z1063⟩,⟨Z1901,(R Z5690 u106 106),Z1901,Z1901⟩,⟨(R u113 Z2739 113),(R Z6720 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,Z7693,(R u79 Z344 79)⟩,⟨(R u18 Z1302 18),(R Z5120 u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2108,Z5984,Z2108,Z2108⟩,⟨(R u126 Z2998 126),Z6855,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4204 u20 20) u84 84),Z7837,(R u76 Z593 76)⟩,⟨Z1479,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1479,Z1479⟩,⟨Z2301,Z6246,Z2301,Z2301⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6998 u70 70),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4476 u36 36),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5383 u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6504,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3353,Z7132,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7604,Z141⟩,⟨(R u88 Z1158 88),(R Z4860 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1937,(R Z5762 u36 36),Z1937,Z1937⟩,⟨(R u63 Z2820 63),Z6739,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,Z7731,(R u1 Z411 1)⟩,⟨Z1333,(R Z5158 u106 106),Z1333,Z1333⟩,⟨Z2145,(R Z6038 u70 70),Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z6882,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4242 u20 20) u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1503,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1503,Z1503⟩,⟨Z2341,Z6278,Z2341,Z2341⟩,⟨(R u126 Z3222 126),(R Z7026 u70 70),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u79 Z751 79),Z4536,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,(R Z5489 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2570 113),Z6556,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,Z7158,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7378 u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4662 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1852,(R Z5548 u36 36),Z1852,Z1852⟩,⟨(R Z2668 u36 36),(R Z6632 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7642,(R u65 Z237 65)⟩,⟨Z1247,Z4901,Z1247,Z1247⟩,⟨Z2015,Z5809,Z2015,Z2015⟩,⟨(R u118 Z2896 118),Z6809,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z469,Z4044,(R Z7777 u104 104),Z469⟩,⟨Z1389,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1389,Z1389⟩,⟨(R Z2210 u47 47),(R Z6084 u70 70),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3100,(R Z6942 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z671,(R Z4308 u86 86),Z671,Z671⟩,⟨(R Z1547 u86 86),(R Z5314 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u126 Z2394 126),Z6410,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 Z3261 127),Z7095,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7433,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z4770 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,(R (R Z5610 u36 36) u106 106),Z1879,Z1879⟩,⟨(R Z2699 u84 84),Z6678,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R Z7670 u104 104),(R u15 Z308 15)⟩,⟨Z1288,(R (R Z5078 u36 36) u86 86),Z1288,Z1288⟩,⟨(R u48 Z2050 48),Z5882,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2958 113),Z6830,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4168,(R Z7818 u104 104),(R u15 Z525 15)⟩,⟨(R u76 Z1430 76),(R (R Z5227 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2243 48),Z6140,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3119,(R Z6981 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z703,(R Z4396 u106 106),Z703,Z703⟩,⟨(R u88 Z1643 88),(R Z5361 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2514 49),Z6464,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7115,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,Z7567,(R u1 Z103 1)⟩,⟨(R Z1072 u86 86),Z4815,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1919,(R Z5714 u36 36),Z1919,Z1919⟩,⟨(R u126 (R u118 Z2781 118) 126),(R (R Z6724 u70 70) u104 104),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨Z354,Z3849,(R Z7712 u104 104),Z354⟩,⟨(R u18 Z1306 18),Z5133,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2131 u106 106),Z6000,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3009 126),Z6862,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4212 u20 20) u84 84),Z7850,(R u76 Z600 76)⟩,⟨Z1490,(R (R (R Z5258 u20 20) u36 36) u84 84),Z1490,Z1490⟩,⟨Z2312,Z6254,Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R Z7008 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4488 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1733 u36 36),(R Z5391 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2537 113),Z6516,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R Z7138 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3683,(R Z7613 u104 104),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1168,(R Z4865 u36 36),Z1168,Z1168⟩,⟨(R Z1950 u54 54),(R (R Z5769 u36 36) u106 106),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z2840 127),Z6743,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3982 u20 20) u84 84),Z7744,(R u1 Z424 1)⟩,⟨(R Z1339 u82 82),Z5166,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2149,(R Z6050 u70 70),Z2149,Z2149⟩,⟨Z3071,(R (R Z6894 u70 70) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z616 76),(R Z4259 u86 86),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1511,(R (R Z5280 u20 20) u84 84),Z1511,Z1511⟩,⟨Z2345,Z6290,Z2345,Z2345⟩,⟨(R u63 Z3234 63),(R Z7031 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4560 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),Z5518,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨Z3455,Z7163,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z7387,(R u65 Z26 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4684,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1859,Z5556,Z1859,Z1859⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6640 u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z249,Z3756,Z7647,Z249⟩,⟨(R Z1259 u17 17),(R (R Z5061 u20 20) u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2027 u104 104),(R Z5820 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6814,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z482 u12 12),Z4134,Z7783,(R Z482 u12 12)⟩,⟨Z1394,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1394,Z1394⟩,⟨Z2218,(R Z6092 u70 70),Z2218,Z2218⟩,⟨Z3107,(R Z6966 u70 70),Z3107,Z3107⟩⟩,⟨⟨Z685,Z4336,Z685,Z685⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5329 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6428,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7101,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7440,(R u1 Z44 1)⟩,⟨Z969,(R (R (R Z4777 u20 20) u84 84) u106 106),Z969,Z969⟩,⟨Z1891,Z5650,Z1891,Z1891⟩,⟨(R u49 Z2717 49),Z6692,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7678,(R u15 Z320 15)⟩,⟨(R u18 Z1293 18),(R Z5086 u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2086,Z5922,Z2086,Z2086⟩,⟨Z2981,Z6835,Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4184,(R Z7823 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1439 76),(R (R Z5232 u20 20) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6152,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3123,(R Z6988 u70 70),Z3123,Z3123⟩⟩,⟨⟨Z710,Z4428,Z710,Z710⟩,⟨(R u88 Z1650 88),(R Z5371 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2525 113),Z6476,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7120,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z7577,(R u65 Z117 65)⟩,⟨(R u18 Z1082 18),(R Z4819 u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1924,(R Z5735 u106 106),Z1924,Z1924⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6728 u70 70),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R Z376 u24 24),Z3863,(R Z7717 u104 104),(R Z376 u24 24)⟩,⟨Z1317,Z5143,Z1317,Z1317⟩,⟨Z2137,Z6012,Z2137,Z2137⟩,⟨(R u63 Z3025 63),(R Z6866 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4220 u20 20) u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1494,(R (R Z5263 u20 20) u84 84),Z1494,Z1494⟩,⟨Z2326,Z6262,Z2326,Z2326⟩,⟨(R u126 (R u118 Z3211 118) 126),(R (R Z7016 u70 70) u104 104),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u79 Z743 79),Z4508,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1737,(R (R Z5400 u86 86) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2543 49),Z6536,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,Z7146,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3697,Z7618,(R u76 Z176 76)⟩,⟨(R u88 Z1216 88),Z4873,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u118 Z1967 118),(R Z5776 u36 36),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z2849 127),Z6767,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3996,(R Z7751 u104 104),(R u65 Z437 65)⟩,⟨Z1355,(R Z5173 u106 106),Z1355,Z1355⟩,⟨Z2153,(R Z6058 u70 70),Z2153,Z2153⟩,⟨Z3080,(R Z6898 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z622 15),(R Z4272 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1522 u62 62),(R (R Z5289 u20 20) u84 84),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u48 Z2350 48),Z6310,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3249 127),Z7057,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4600,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1799,Z5524,Z1799,Z1799⟩,⟨(R u49 Z2610 49),Z6584,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z7171,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,Z7338,(R u1 Z7 1)⟩,⟨(R u79 Z786 79),(R Z4624 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1813,(R Z5535 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R Z6604 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3710,Z7631,Z194⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4881,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1984,Z5794,Z1984,Z1984⟩,⟨(R (R Z2882 u24 24) u54 54),Z6780,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z4014,Z7758,(R u65 Z449 65)⟩,⟨Z1370,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1370,Z1370⟩,⟨Z2158,(R Z6068 u70 70),Z2158,Z2158⟩,⟨Z3087,(R (R Z6925 u70 70) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),(R Z4280 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1532,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1532,Z1532⟩,⟨(R u48 Z2359 48),Z6330,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3254 127),Z7069,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,Z7419,(R u65 Z32 65)⟩,⟨Z937,Z4754,Z937,Z937⟩,⟨(R Z1867 u104 104),Z5564,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2687,Z6656,Z2687,Z2687⟩⟩,⟨⟨Z267,Z3762,Z7655,Z267⟩,⟨Z1267,(R (R Z5068 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2034,Z5835,Z2034,Z2034⟩,⟨(R u113 Z2943 113),Z6821,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4148,(R Z7799 u104 104),(R u76 Z488 76)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5214 u20 20) u84 84),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2235,Z6112,Z2235,Z2235⟩,⟨Z3112,(R Z6973 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z691,Z4360,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5335 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6445,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7108,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3619,(R Z7469 u104 104),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1044 u17 17),(R (R Z4789 u36 36) u86 86),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1897,(R (R Z5665 u36 36) u106 106),Z1897,Z1897⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6716 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3830,Z7689,(R u79 Z340 79)⟩,⟨Z1298,(R Z5108 u106 106),Z1298,Z1298⟩,⟨Z2104,Z5966,Z2104,Z2104⟩,⟨(R Z2990 u62 62),Z6850,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4198 u20 20) u84 84),(R Z7831 u104 104),(R u79 Z555 79)⟩,⟨Z1470,(R (R Z5242 u20 20) u84 84),Z1470,Z1470⟩,⟨(R (R Z2289 u106 106) u112 112),Z6234,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6995 u70 70),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z720,Z4460,Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5379 u36 36) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6494,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3335,Z7127,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,Z7592,(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z4849 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1931,(R Z5758 u36 36),Z1931,Z1931⟩,⟨(R u63 Z2811 63),Z6736,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3880,Z7724,(R u88 Z396 88)⟩,⟨Z1326,(R Z5152 u36 36),Z1326,Z1326⟩,⟨Z2142,Z6028,Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z6877,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4232 u20 20) u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1500,(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),Z1500,Z1500⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨(R u126 (R u118 Z3218 118) 126),(R Z7022 u70 70),(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R u79 Z748 79),Z4524,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u106 106),Z5420,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6546,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3405,(R Z7154 u104 104),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7361,(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4640,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1846,(R (R Z5544 u36 36) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2636 113),Z6616,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3722,Z7638,(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4887 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2001 u47 47),(R Z5800 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u118 Z2886 118),Z6789,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z459,Z4028,Z7767,Z459⟩,⟨Z1382,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1382,Z1382⟩,⟨Z2198,(R Z6078 u70 70),Z2198,Z2198⟩,⟨Z3094,(R Z6936 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),(R Z4302 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u126 Z1539 126),(R (R Z5305 u20 20) u84 84),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2373 u62 62),Z6402,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3258 127),Z7076,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,(R Z7427 u104 104),(R u1 Z37 1)⟩,⟨Z960,Z4763,Z960,Z960⟩,⟨Z1871,(R Z5591 u106 106),Z1871,Z1871⟩,⟨(R Z2696 u84 84),Z6672,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z272,Z3767,(R Z7667 u104 104),Z272⟩,⟨Z1285,(R Z5075 u86 86),Z1285,Z1285⟩,⟨(R u48 Z2044 48),(R Z5845 u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2953 113),Z6825,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4158,Z7805,(R Z510 u106 106)⟩,⟨Z1424,(R (R Z5224 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2240,Z6130,Z2240,Z2240⟩,⟨Z3116,(R Z6977 u70 70),Z3116,Z3116⟩⟩,⟨⟨Z695,Z4380,Z695,Z695⟩,⟨Z1629,(R (R Z5353 u36 36) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2509 49),Z6454,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),Z7112,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z7475,(R u1 Z91 1)⟩,⟨Z1064,(R Z4796 u86 86),Z1064,Z1064⟩,⟨Z1905,(R Z5708 u36 36),Z1905,Z1905⟩,⟨(R u113 Z2743 113),(R Z6721 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3843,Z7696,(R u79 Z346 79)⟩,⟨(R u18 Z1303 18),Z5127,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2121,Z5988,Z2121,Z2121⟩,⟨(R u126 Z3002 126),Z6857,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4206 u20 20) u84 84),Z7839,(R u76 Z594 76)⟩,⟨Z1480,(R (R Z5249 u20 20) u84 84),Z1480,Z1480⟩,⟨Z2302,Z6248,Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R Z7000 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4480,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5384 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6508 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3675,Z7607,(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z4861 u36 36) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1939,(R Z5763 u36 36),Z1939,Z1939⟩,⟨(R u63 Z2826 63),Z6740,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R Z7734 u104 104),(R u1 Z414 1)⟩,⟨(R Z1335 u82 82),Z5160,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2146,(R Z6040 u70 70),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z6889 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4246 u20 20) u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1505,(R (R Z5277 u20 20) u84 84),Z1505,Z1505⟩,⟨Z2342,Z6280,Z2342,Z2342⟩,⟨(R u126 (R u118 Z3223 118) 126),(R Z7027 u70 70),(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u79 Z752 79),Z4544,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,Z5509,Z1783,Z1783⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6560,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3420,Z7159,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7379 u104 104),(R u65 Z23 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z4664 u106 106),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨Z1853,Z5551,Z1853,Z1853⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6634 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3738,Z7644,(R u65 Z238 65)⟩,⟨Z1248,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1248,Z1248⟩,⟨Z2016,Z5814,Z2016,Z2016⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6810,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z478,(R (R Z4122 u20 20) u84 84),(R Z7778 u104 104),Z478⟩,⟨Z1390,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z1390,Z1390⟩,⟨(R Z2212 u47 47),(R Z6086 u70 70),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3101,(R Z6943 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z676,Z4320,Z676,Z676⟩,⟨Z1553,(R Z5316 u86 86),Z1553,Z1553⟩,⟨(R (R Z2396 u106 106) u112 112),Z6412,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3262 127),Z7096,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3595,Z7436,(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z965 u84 84),(R (R (R Z4774 u20 20) u36 36) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1880,(R Z5615 u36 36),Z1880,Z1880⟩,⟨Z2700,Z6680,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3793,(R Z7672 u104 104),(R u15 Z309 15)⟩,⟨(R u18 Z1290 18),(R Z5079 u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2053 u36 36),Z5890,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2961,Z6831,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z530 15),Z4172,(R Z7819 u104 104),(R u15 Z530 15)⟩,⟨(R u76 Z1432 76),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2245,(R Z6144 u104 104),Z2245,Z2245⟩,⟨Z3120,(R Z6982 u70 70),Z3120,Z3120⟩⟩,⟨⟨Z704,Z4400,Z704,Z704⟩,⟨(R u88 Z1646 88),(R (R Z5363 u36 36) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2515 49),(R Z6468 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7117,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7571 u104 104),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R Z4816 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1920,(R Z5715 u36 36),Z1920,Z1920⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z6725 u70 70),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨Z364,Z3854,(R Z7713 u104 104),Z364⟩,⟨Z1307,Z5136,Z1307,Z1307⟩,⟨(R Z2133 u106 106),Z6006,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3015 u106 106),(R Z6863 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4214 u20 20) u36 36) u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1491,(R (R Z5259 u20 20) u84 84),Z1491,Z1491⟩,⟨(R Z2317 u47 47),Z6256,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3166 127),(R (R Z7009 u70 70) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4492,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1734 u36 36),(R Z5394 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2538 113),Z6520,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3376,Z7139,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3684,(R Z7614 u104 104),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1171,(R Z4866 u36 36),Z1171,Z1171⟩,⟨Z1955,(R (R Z5771 u36 36) u106 106),Z1955,Z1955⟩,⟨(R u127 Z2841 127),Z6744,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z3984 u20 20) u84 84),(R Z7748 u104 104),(R u1 Z426 1)⟩,⟨(R Z1340 u82 82),Z5167,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2150,(R Z6052 u70 70),Z2150,Z2150⟩,⟨Z3073,(R Z6895 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z617 76),(R Z4260 u86 86),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1512,(R (R Z5282 u20 20) u84 84),Z1512,Z1512⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z7033 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4572 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,Z5521,Z1796,Z1796⟩,⟨(R u49 Z2596 49),(R Z6576 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z7166,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,Z7411,(R u65 Z27 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4700,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1860,(R Z5559 u106 106),Z1860,Z1860⟩,⟨Z2678,(R Z6641 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z259,Z3758,Z7648,Z259⟩,⟨(R Z1260 u17 17),(R (R (R Z5063 u20 20) u36 36) u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2028 u104 104),(R Z5821 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6817,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4136,Z7784,(R Z483 u12 12)⟩,⟨Z1395,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1395,Z1395⟩,⟨Z2219,(R Z6098 u70 70),Z2219,Z2219⟩,⟨Z3108,(R Z6967 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z686,Z4340,Z686,Z686⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5330 u36 36) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2465 48),Z6430,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 Z3271 63),Z7102,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3615,Z7441,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,(R (R Z4778 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1892,(R Z5653 u36 36),Z1892,Z1892⟩,⟨(R u49 Z2718 49),Z6700,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7679,(R u79 Z328 79)⟩,⟨Z1294,Z5102,Z1294,Z1294⟩,⟨Z2087,Z5930,Z2087,Z2087⟩,⟨(R Z2986 u62 62),Z6838,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7824 u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1442 u84 84),(R (R Z5233 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2276,Z6156,Z2276,Z2276⟩,⟨Z3124,(R Z6989 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z713,Z4436,Z713,Z713⟩,⟨Z1655,(R (R Z5373 u36 36) u86 86),Z1655,Z1655⟩,⟨(R u113 Z2526 113),Z6482,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z7121 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R Z7581 u104 104),(R u65 Z118 65)⟩,⟨Z1084,Z4821,Z1084,Z1084⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨(R u126 (R u118 Z2796 118) 126),(R Z6730 u70 70),(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R Z377 u24 24),Z3864,Z7718,(R Z377 u24 24)⟩,⟨Z1318,Z5146,Z1318,Z1318⟩,⟨Z2138,Z6013,Z2138,Z2138⟩,⟨(R u63 Z3037 63),(R Z6868 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4222 u20 20) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1495,(R (R Z5265 u20 20) u84 84),Z1495,Z1495⟩,⟨Z2327,Z6264,Z2327,Z2327⟩,⟨(R u126 (R u118 Z3212 118) 126),(R (R Z7017 u70 70) u104 104),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4514 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1751,(R (R Z5401 u86 86) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2544 49),Z6538,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,Z7149,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3701,Z7622,(R u76 Z178 76)⟩,⟨(R u88 Z1217 88),(R Z4876 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5777 u36 36),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2850 127),(R Z6772 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4000,(R Z7753 u104 104),(R u65 Z440 65)⟩,⟨Z1356,(R Z5175 u106 106),Z1356,Z1356⟩,⟨Z2154,(R Z6060 u70 70),Z2154,Z2154⟩,⟨Z3082,(R Z6900 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4274 u36 36) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1525 u62 62),(R (R Z5290 u20 20) u84 84),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u48 Z2352 48),Z6312,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3250 127),Z7058,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4604,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R Z5525 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2621 113),Z6588,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,Z7296,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7348,(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z4628,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1814,Z5539,Z1814,Z1814⟩,⟨(R u113 Z2633 113),Z6608,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3713,Z7634,(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4883 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1989,(R Z5796 u106 106),Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u54 54),Z6784,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4016,Z7759,(R u65 Z450 65)⟩,⟨Z1371,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1371,Z1371⟩,⟨Z2159,(R Z6070 u70 70),Z2159,Z2159⟩,⟨Z3088,(R Z6927 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z656 79),(R Z4282 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u126 Z1533 126),(R (R Z5300 u20 20) u84 84),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u48 Z2361 48),Z6336,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3255 127),Z7070,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,Z7422,(R u65 Z34 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4758 u36 36),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1868,(R Z5566 u106 106),Z1868,Z1868⟩,⟨Z2690,Z6660,Z2690,Z2690⟩⟩,⟨⟨Z268,Z3763,Z7659,Z268⟩,⟨Z1268,(R (R Z5070 u20 20) u84 84),Z1268,Z1268⟩,⟨(R u48 Z2038 48),(R Z5838 u106 106),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2946 113),(R Z6822 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4152 u36 36),(R Z7800 u104 104),(R u76 Z496 76)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5220 u20 20) u84 84),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨Z3113,(R Z6974 u70 70),Z3113,Z3113⟩⟩,⟨⟨Z692,Z4364,Z692,Z692⟩,⟨Z1606,(R Z5337 u86 86),Z1606,Z1606⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6446,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7109,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7470 u104 104),Z88⟩,⟨(R Z1046 u17 17),(R Z4790 u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1899,(R Z5673 u106 106),Z1899,Z1899⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6718 u70 70),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3831,(R Z7690 u104 104),(R u79 Z341 79)⟩,⟨(R u18 Z1299 18),Z5110,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2105,Z5968,Z2105,Z2105⟩,⟨(R Z2991 u62 62),Z6852,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4200 u20 20) u84 84),Z7833,(R u79 Z556 79)⟩,⟨Z1471,(R (R Z5244 u20 20) u84 84),Z1471,Z1471⟩,⟨Z2295,Z6242,Z2295,Z2295⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6996 u70 70),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4472,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5380 u36 36) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6496,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R Z7130 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,Z7596,(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z4857,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1933,(R Z5759 u36 36),Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z6737,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3881,Z7726,(R (R Z401 u70 70) u104 104)⟩,⟨Z1327,(R Z5154 u36 36),Z1327,Z1327⟩,⟨Z2143,(R Z6030 u70 70),Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z6878,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4234 u20 20) u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1501,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1501,Z1501⟩,⟨Z2339,Z6274,Z2339,Z2339⟩,⟨(R u126 (R u118 Z3220 118) 126),(R Z7023 u70 70),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4528 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u106 106),Z5422,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6548,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3412,(R Z7155 u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7363 u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4644,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1847,(R Z5545 u36 36),Z1847,Z1847⟩,⟨Z2645,Z6620,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3729,Z7639,(R u65 Z232 65)⟩,⟨Z1235,Z4891,Z1235,Z1235⟩,⟨(R Z2002 u47 47),Z5804,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6792,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z465,Z4032,(R Z7769 u104 104),Z465⟩,⟨Z1387,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),Z1387,Z1387⟩,⟨Z2203,(R Z6080 u70 70),Z2203,Z2203⟩,⟨Z3096,(R (R Z6939 u70 70) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),(R Z4304 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u126 Z1542 126),(R (R Z5310 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2382 126),Z6404,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3259 127),Z7079,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3585,Z7429,(R u18 (R u1 Z38 1) 18)⟩,⟨Z961,Z4765,Z961,Z961⟩,⟨Z1873,(R Z5598 u36 36),Z1873,Z1873⟩,⟨(R Z2697 u84 84),Z6674,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z300,Z3771,(R Z7668 u104 104),Z300⟩,⟨Z1286,(R Z5076 u86 86),Z1286,Z1286⟩,⟨(R u48 Z2045 48),(R Z5850 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2955 113),Z6826,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,Z4160,Z7808,Z512⟩,⟨(R u76 Z1426 76),(R (R (R Z5225 u20 20) u36 36) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2241,Z6132,Z2241,Z2241⟩,⟨Z3117,(R Z6978 u70 70),Z3117,Z3117⟩⟩,⟨⟨Z696,Z4388,Z696,Z696⟩,⟨(R Z1630 u24 24),(R Z5354 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),Z6456,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),Z7113,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7483,(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),Z4813,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1906,(R Z5709 u36 36),Z1906,Z1906⟩,⟨(R u113 Z2744 113),(R Z6722 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3847,(R Z7698 u104 104),Z349⟩,⟨Z1304,(R Z5128 u36 36),Z1304,Z1304⟩,⟨Z2122,Z5992,Z2122,Z2122⟩,⟨(R u126 Z3004 126),Z6859,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4208 u20 20) u84 84),Z7841,(R u76 Z595 76)⟩,⟨Z1481,(R (R Z5255 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2303,Z6250,Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R (R Z7002 u70 70) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4482,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5385 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6512,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7134,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3680,Z7611,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1161 88),(R Z4862 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1942,(R Z5765 u36 36),Z1942,Z1942⟩,⟨(R u127 Z2834 127),(R Z6741 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3978,(R Z7741 u104 104),(R u1 Z415 1)⟩,⟨(R Z1336 u82 82),Z5163,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2147,(R Z6042 u70 70),Z2147,Z2147⟩,⟨(R u127 Z3063 127),(R Z6890 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4248 u20 20) u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1506,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1506,Z1506⟩,⟨Z2343,Z6282,Z2343,Z2343⟩,⟨(R u126 Z3226 126),(R Z7028 u70 70),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u79 Z753 79),Z4548,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),Z5510,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6566,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3451,Z7160,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7380 u104 104),(R u65 Z24 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R Z4668 u106 106),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z1854,(R Z5552 u106 106),Z1854,Z1854⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6636 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R Z7645 u104 104),(R u65 Z239 65)⟩,⟨(R Z1256 u17 17),(R (R Z5058 u20 20) u84 84),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2024 u104 104),(R Z5817 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6811 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4124 u20 20) u84 84),(R Z7779 u104 104),(R Z480 u12 12)⟩,⟨Z1392,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1392,Z1392⟩,⟨(R Z2214 u47 47),(R Z6088 u70 70),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3105,(R Z6959 u70 70),Z3105,Z3105⟩⟩,⟨⟨Z680,Z4328,Z680,Z680⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5327 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6416,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7097,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R Z7437 u104 104),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z4775 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R Z5625 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2712 49),Z6686,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,Z7673,(R u15 Z315 15)⟩,⟨Z1291,(R (R Z5081 u86 86) u106 106),Z1291,Z1291⟩,⟨Z2083,Z5902,Z2083,Z2083⟩,⟨Z2965,Z6833,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4178,(R Z7820 u104 104),(R u15 Z531 15)⟩,⟨Z1433,(R (R Z5229 u20 20) u84 84),Z1433,Z1433⟩,⟨(R u48 Z2248 48),Z6148,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R (R Z6985 u70 70) u104 104),Z3121,Z3121⟩⟩,⟨⟨Z707,Z4404,Z707,Z707⟩,⟨(R u88 Z1647 88),(R Z5364 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2518 49),Z6472,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7118,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z7573,(R u65 Z115 65)⟩,⟨Z1075,Z4817,Z1075,Z1075⟩,⟨Z1922,(R Z5718 u106 106),Z1922,Z1922⟩,⟨(R u126 (R u118 Z2790 118) 126),(R Z6726 u70 70),(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨Z366,Z3860,(R Z7714 u104 104),Z366⟩,⟨(R u18 Z1308 18),(R Z5138 u36 36),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2134 u106 106),Z6008,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R Z6864 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4216 u20 20) u36 36) u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1492,(R (R Z5260 u20 20) u84 84),Z1492,Z1492⟩,⟨(R Z2318 u47 47),Z6258,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z7011 u70 70),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4496,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1735 u36 36),(R (R Z5397 u86 86) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2540 113),Z6524,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,Z7142,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3686,(R Z7615 u104 104),(R u76 Z172 76)⟩,⟨Z1174,Z4868,Z1174,Z1174⟩,⟨(R u118 Z1956 118),(R (R Z5772 u36 36) u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2846 127),Z6745,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z429,(R Z3988 u86 86),(R Z7749 u104 104),Z429⟩,⟨Z1341,Z5169,Z1341,Z1341⟩,⟨Z2151,(R Z6054 u70 70),Z2151,Z2151⟩,⟨Z3075,(R Z6896 u70 70),Z3075,Z3075⟩⟩,⟨⟨Z618,(R Z4266 u86 86),Z618,Z618⟩,⟨Z1514,(R (R Z5283 u20 20) u84 84),Z1514,Z1514⟩,⟨Z2348,Z6304,Z2348,Z2348⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7035 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4592,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,(R Z5522 u36 36),Z1797,Z1797⟩,⟨(R u49 Z2597 49),Z6580,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7167,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,Z7412,(R u65 Z28 65)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨Z1864,Z5560,Z1864,Z1864⟩,⟨Z2679,(R Z6644 u104 104),Z2679,Z2679⟩⟩,⟨⟨Z261,Z3759,Z7651,Z261⟩,⟨(R Z1261 u17 17),(R (R Z5064 u20 20) u84 84),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2029,Z5825,Z2029,Z2029⟩,⟨(R u49 Z2929 49),Z6818,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z484,Z4142,Z7791,Z484⟩,⟨Z1398,(R (R Z5208 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2223,(R Z6100 u70 70),Z2223,Z2223⟩,⟨Z3109,(R Z6970 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z688,(R Z4344 u106 106),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5331 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2468 48),Z6432,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7104,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,Z7443,(R u65 Z63 65)⟩,⟨Z1025,(R (R Z4781 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1893,(R Z5656 u106 106),Z1893,Z1893⟩,⟨(R u49 Z2719 49),Z6706,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,Z7681,(R u79 Z331 79)⟩,⟨Z1295,Z5103,Z1295,Z1295⟩,⟨Z2095,(R Z5956 u70 70),Z2095,Z2095⟩,⟨(R Z2987 u62 62),(R Z6841 u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z7826 u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,(R (R Z5236 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u76 Z2277 76),Z6160,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3136 63),(R Z6991 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z716,Z4440,Z716,Z716⟩,⟨Z1659,(R (R Z5374 u36 36) u86 86),Z1659,Z1659⟩,⟨(R u113 Z2527 113),Z6484,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7123,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z7583,(R u65 Z126 65)⟩,⟨(R u18 Z1093 18),Z4823,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1926,(R Z5753 u36 36),Z1926,Z1926⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6732,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R Z378 u24 24),Z3866,Z7719,(R Z378 u24 24)⟩,⟨Z1320,(R Z5148 u36 36),Z1320,Z1320⟩,⟨Z2139,Z6016,Z2139,Z2139⟩,⟨(R u127 Z3045 127),Z6870,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4224 u20 20) u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1496,(R (R Z5266 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2328,(R Z6266 u104 104),Z2328,Z2328⟩,⟨(R u126 (R u118 Z3214 118) 126),(R (R Z7018 u70 70) u104 104),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4516 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1759 u106 106),(R Z5406 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6540,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3395,Z7151,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3703,Z7623,(R u76 Z182 76)⟩,⟨(R u88 Z1218 88),Z4877,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1977,(R Z5786 u36 36),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6773,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4004,Z7754,(R u65 Z441 65)⟩,⟨Z1364,(R Z5176 u106 106),Z1364,Z1364⟩,⟨Z2155,(R Z6062 u70 70),Z2155,Z2155⟩,⟨Z3084,(R Z6917 u70 70),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4276 u36 36) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1527,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1527,Z1527⟩,⟨Z2353,Z6316,Z2353,Z2353⟩,⟨(R u127 Z3251 127),(R Z7061 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4610,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1801,Z5527,Z1801,Z1801⟩,⟨(R u113 Z2622 113),Z6592,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R Z7325 u104 104),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36266 ok36266)
