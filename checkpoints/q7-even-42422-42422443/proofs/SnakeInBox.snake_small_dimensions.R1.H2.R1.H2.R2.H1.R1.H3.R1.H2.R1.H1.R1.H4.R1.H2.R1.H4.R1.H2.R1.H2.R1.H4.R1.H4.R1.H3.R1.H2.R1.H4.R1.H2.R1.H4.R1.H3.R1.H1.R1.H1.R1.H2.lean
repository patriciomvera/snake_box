import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s27514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 11208532105) (lf 102266258800686) (lf 11208532105) (lf 11208532105)) (node (lf 13893197967) (lf 1044940126306500620) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028069) (lf 7305649320498383061004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1812045835) (lf 878301993364799516) (lf 1812045835) (lf 1812045835)) (node (lf 33538661834773) (lf 123159127523406) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 1062972118612672548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 846774590507466772) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5570207763) (lf 981891933633462330) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393267) (lf 9150449851752004452406) (lf 138001394393267) (lf 138001394393267)) (node (lf 15369543845) (lf 945863680263340100) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 8707745998485074772004) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 131951059927056) (lf 270351) (lf 270351)) (node (lf 11953940561512599404548) (lf 9150593980134220103758) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 138554573168868) (lf 7231862342004387381256) (lf 138554573168868) (lf 138554573168868)) (node (lf 3391803) (lf 945864778902454328) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 117659824472116) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429406352) (lf 12818251796) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986798679) (lf 846753699786588172) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944059559947) (lf 12080930868) (lf 15944059559947) (lf 15944059559947)) (node (lf 93091568025198314593222676) (lf 7084360467899201519662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778319) (lf 1098971775352168490) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 882808885621522452) (lf 1056891) (lf 1056891))) (node (node (lf 188435) (lf 113262784528460) (lf 188435) (lf 188435)) (node (lf 35738221977629) (lf 9298276008120105762874) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 1098987168514957382) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 1098969576328593446) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 1116971880478769168) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 74771018711048) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856946281) (lf 801715504221143048) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260741) (lf 7453376421863937851452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 13423296570) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007237) (lf 127556167467028) (lf 2007237) (lf 2007237)) (node (lf 70926621122665) (lf 7748515293456293724172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140973575) (lf 15033172003) (lf 1140973575) (lf 1140973575)) (node (lf 30239992635415) (lf 8043600170231632674868) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 107756703440952) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 1044950569250865172) (lf 2023663) (lf 2023663))) (node (node (lf 3825377289) (lf 1080977173353726030) (lf 3825377289) (lf 3825377289)) (node (lf 1135012671898730652) (lf 9298276011418640646208) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175145161) (lf 1099005860212703327) (lf 16175145161) (lf 16175145161)) (node (lf 3522847) (lf 1062947375842525234) (lf 3522847) (lf 3522847))) (node (node (lf 15100813457) (lf 117658213859356) (lf 15100813457) (lf 15100813457)) (node (lf 13490495625) (lf 891817738707189768) (lf 13490495625) (lf 13490495625)) (node (lf 2105585) (lf 7748479262460251439112) (lf 2105585) (lf 2105585)) (node (lf 3457357) (lf 8707773038774536716358) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 109964250185744) (lf 13355786375) (lf 13355786375)) (node (lf 102816619602099) (lf 1638476) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120967255) (lf 882810541331480612) (lf 8120967255) (lf 8120967255)) (node (lf 8255332411) (lf 846766893925957652) (lf 8255332411) (lf 8255332411))) (node (node (lf 9346855575561) (lf 1135014320159031342) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136309) (lf 1008905279020564532) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258181) (lf 129757338239032) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 8560090981101837107236) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 1080977167783411788) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 765686706262409224) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 9002956961756329164850) (lf 3440943) (lf 3440943))) (node (node (lf 10773348927598900822020) (lf 9150422815860589019164) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206509461643) (lf 738667311078342668) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 8707908112678497615880) (lf 16577880243) (lf 16577880243)) (lf 3359067)))) (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 15637733513) (lf 113261375242286) (lf 15637733513) (lf 15637733513)) (node (lf 15101190345) (lf 1098955282677751820) (lf 15101190345) (lf 15101190345)) (node (lf 136905641205941) (lf 8707601870102859120652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5033517067) (lf 107212853313564) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 123159664394326) (lf 64324987412501) (lf 64324987412501)) (node (lf 2072795) (lf 105014500982822) (lf 2072795) (lf 2072795)) (node (lf 139105067245805) (lf 945853783786012692) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570453523) (lf 1116998271643877440) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 9150512902146787754038) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 1062957271447494724) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 8707773020082839044132) (lf 3178761) (lf 3178761))) (node (node (lf 778255) (lf 6715425569931664982032) (lf 778255) (lf 778255)) (node (lf 13490495621) (lf 9150566962934502342742) (lf 13490495621) (lf 13490495621)) (node (lf 7449927727) (lf 8707601867903835865096) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 1062960569982206008) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 136351522422836) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026183699) (lf 122608163454996) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 1044912086343680012) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797105876965343236) (lf 12483584058) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702859460773) (lf 9150449847353957941294) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827023) (lf 882803388063408178) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 1044938474622779412) (lf 974943) (lf 974943))) (node (node (lf 3691175955) (lf 123151745384483) (lf 3691175955) (lf 3691175955)) (node (lf 106115557187765) (lf 1135017070146060352) (lf 106115557187765) (lf 106115557187765)) (node (lf 13282196226605860044900) (lf 1062960569982378058) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 7305793449980110340134) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 9150548910053085855760) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 860277697908342792) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200723052) (lf 7748434226463977652232) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211591) (lf 8707773033276978577468) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 1974447) (lf 131953878499386) (lf 1974447) (lf 1974447)) (node (lf 7986667603) (lf 129749620613140) (lf 7986667603) (lf 7986667603)) (node (lf 8121032761) (lf 8560181039900245147660) (lf 8121032761) (lf 8121032761))) (node (node (lf 3154239495) (lf 16107462768) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 9297996781644673400884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 108858027065400) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 747687701855387684) (lf 1958079) (lf 1958079))) (node (node (lf 466953) (lf 1008923977362178134) (lf 466953) (lf 466953)) (node (lf 516155) (lf 136352864600140) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 6051162634893771505672) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 7453367409167124955186) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 136349911810076) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1004418174752014344) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 7748515291257270468616) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 9003056054142271029322) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 15034024032) (lf 102816619585683) (lf 102816619585683)) (node (lf 189124053827670) (lf 891802892548751396) (lf 189124053827670) (lf 189124053827670)) (node (lf 16980598971) (lf 1044925280483049492) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971784716) (lf 1008913530995081268) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362543157) (lf 8855364995867386429492) (lf 4362543157) (lf 4362543157)) (node (lf 7315693605) (lf 882810542942093372) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 882795691481956388) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 7084252365015470014480) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1117010363385823308) (lf 1597507) (lf 1597507)) (node (lf 68726792478797) (lf 882780298318872584) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277107) (lf 891816085010481208) (lf 3277107) (lf 3277107))) (node (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 105012756152332) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 801717702841499660) (lf 2007157) (lf 2007157)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 1908873) (lf 136351119769646) (lf 1908873) (lf 1908873)) (node (lf 15101190289) (lf 105014500835348) (lf 15101190289) (lf 15101190289)) (node (lf 16980549813) (lf 8560036924712169029644) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624254603) (lf 1008913529384468508) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 123159932829786) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843357) (lf 105014769418282) (lf 1843357) (lf 1843357)) (node (lf 141304224719037) (lf 103358120001556) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161240211) (lf 113263121031246) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 8265006138411358617658) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 909835982755938374) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 9003074047650059616292) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 8855247882485865283600) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 9150593986731289870426) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194319) (lf 7748380183268449107976) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 1098993765584617528) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 13423263798) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 108864469516308) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 7305757406889440149516) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 1638467) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134152566751396) (lf 8265105211006091182126) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843361) (lf 891817741525762098) (lf 1843361) (lf 1843361)) (node (lf 2105591) (lf 945863679390810132) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 136347495530531) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021045) (lf 1135012667535753280) (lf 139100906021045) (lf 139100906021045)) (node (lf 1621361844068098150) (lf 1044950569250971730) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473693) (lf 9002812842170206535722) (lf 3473693) (lf 3473693))) (node (node (lf 532513) (lf 95667980976156) (lf 532513) (lf 532513)) (node (lf 8486466154191170060422) (lf 1004400582565707784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194345) (lf 846751500763332616) (lf 16175194345) (lf 16175194345)) (node (lf 3342663) (lf 8707755023276515573828) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 1974417) (lf 12885524544) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 1004393987374891044) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 8560235083095773691916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892722831) (lf 878301994572759086) (lf 13892722831) (lf 13892722831)) (node (lf 135801968320663) (lf 8043645206227906461748) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 115461539381304) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 765702100364902436) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 1008926176385433690) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 1117010368754810966) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 6936606350433440595976) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 9002893911361545863218) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 7084360458003596869660) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 1062924286098661384) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 8560181037701221892104) (lf 8255332403) (lf 8255332403)) (lf 3227987))) (node (node (node (lf 1140924423) (lf 1008913528579162128) (lf 1140924423) (lf 1140924423)) (node (lf 8929061900174174208146) (lf 13825065036) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12765696389844703002650) (lf 1004413778584485924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846250171) (lf 91263223513108) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731940489) (lf 107214598144054) (lf 9731940489) (lf 9731940489)) (node (lf 11511308769138242404404) (lf 8855446060660679245876) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15906709733) (lf 1062954528037240892) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 1044925280483213348) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361549) (lf 102264245534736) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 1117015860944044108) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 1044909887320129544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 1062952873400696888) (lf 3424565) (lf 3424565))) (node (node (lf 10847144907794593103878) (lf 1008892084881031196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710733) (lf 846753702135431180) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724918087124272316468) (lf 909804095509004300) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 10994736881380318601250) (lf 105565196386356) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16175079569) (lf 97860763140116) (lf 16175079569) (lf 16175079569)) (node (lf 8121147507) (lf 6936777489418304241676) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624369291) (lf 1135014318951071772) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299813) (lf 138553498501216) (lf 64325524299813) (lf 64325524299813)) (node (lf 1826911) (lf 891806191083634730) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 115454224302100) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946329093) (lf 131954818703472) (lf 1946329093) (lf 1946329093)) (node (lf 68723839311931) (lf 981886979388571706) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257831) (lf 1044943972181205062) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 9002812839971183280166) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 8265006115321614434320) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 14965792788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 765686707202113544) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 7305793462074738245692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 131953610063926) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 122609103093780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 8707709956493916209164) (lf 2039929) (lf 2039929))) (node (node (lf 85771370446980) (lf 13825761358) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772796951) (lf 7084369478396991160372) (lf 31339772796951) (lf 31339772796951)) (node (lf 942187) (lf 1098983324385181746) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 1098987168514752532) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 138551552344140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139101174472861) (lf 9150566950839874437184) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712016101) (lf 1098993765584724050) (lf 16712016101) (lf 16712016101)) (node (lf 3408159) (lf 846774590507515954) (lf 3408159) (lf 3408159))) (node (node (lf 6510092321) (lf 105563585773596) (lf 6510092321) (lf 6510092321)) (node (lf 15638012103) (lf 122604673761288) (lf 15638012103) (lf 15638012103)) (node (lf 17248952557) (lf 945830694041878536) (lf 17248952557) (lf 17248952557)) (node (lf 3260747) (lf 8707908145663846449220) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79187223900077411688054791) (lf 10939924496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 63225878454323) (lf 123158187999296) (lf 63225878454323) (lf 63225878454323)) (node (lf 999917328870719638) (lf 105014366765092) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200461544) (lf 9003074034455920082956) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 13892706439) (lf 963877534318641198) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220062870) (lf 9298023803242437673012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8929278100447367282850) (lf 127550328922168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 7231925407792333471780) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 1080987068958376032) (lf 10537361547) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 1117024662405972080) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 8559919828922833928200) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 7748542335944778924082) (lf 3244331) (lf 3244331))) (node (node (lf 1315079680977813508) (lf 7084369465202851627036) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 99740291233316286277107722) (lf 105012755857420) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 8707773004689676255240) (lf 16846332147) (lf 16846332147)) (lf 3178841))) (node (node (node (lf 13490004101) (lf 1135014318145765392) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579237) (lf 16107044940) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569883) (lf 1044940127917113380) (lf 14698569883) (lf 14698569883)) (node (lf 68727732084845) (lf 1098969576328445972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319057) (lf 1080963977066709046) (lf 1319057) (lf 1319057)) (node (lf 94905178124558541550665754) (lf 7600923349557583544374) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 1004411581708681284) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 7305793448880598712356) (lf 3219847) (lf 3219847))) (node (node (lf 12684894365) (lf 113259361976336) (lf 12684894365) (lf 12684894365)) (node (lf 1728707) (lf 8265105228598277226574) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 6272631650169745866760) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473719) (lf 945863679390810168) (lf 3473719) (lf 3473719))) (node (node (lf 15503646887) (lf 8855419025868775440412) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339945998) (lf 891789698409218060) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 6567779557548658819084) (lf 16712114419) (lf 16712114419)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 15637733541) (lf 105564793733166) (lf 15637733541) (lf 15637733541)) (node (lf 16040714439) (lf 1044912086343999500) (lf 16040714439) (lf 16040714439)) (node (lf 16980582645) (lf 7453223273088327909388) (lf 16980582645) (lf 16980582645))) (node (node (lf 2885787659) (lf 109964250284060) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 131955220676686) (lf 64325524299827) (lf 64325524299827)) (node (lf 1843419) (lf 1098983323445657636) (lf 1843419) (lf 1843419)) (node (lf 14020102025499227553852) (lf 882803388063301652) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5570224147) (lf 1008908582051905594) (lf 5570224147) (lf 5570224147)) (node (lf 103916399583387) (lf 9298023804341949300790) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074085041038983332) (lf 1004418178778546244) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 9002893903664964468772) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 136349106503696) (lf 778273) (lf 778273)) (node (lf 1459221259480481796) (lf 9298276019115222040654) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 7305649318299359805448) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 1062958370958917688) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 129204361715851) (lf 119858847760436) (lf 129204361715851) (lf 129204361715851)) (node (lf 131956429357200) (lf 6375800852) (lf 131956429357200) (lf 131956429357200)) (node (lf 7986667575) (lf 882782497342423052) (lf 7986667575) (lf 7986667575))) (node (node (lf 42333143932939) (lf 12080144436) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996995749) (lf 810743595539005486) (lf 103915996995749) (lf 103915996995749)) (node (lf 1843423) (lf 105015306289202) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 891816085010481172) (lf 1056863) (lf 1056863))) (node (node (lf 188423) (lf 117660831105100) (lf 188423) (lf 188423)) (node (lf 68723839311925) (lf 963880284305670208) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 945866978798223434) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 7305757421183091310630) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 1134986279256686608) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 105012487421960) (lf 113812943986823) (lf 113812943986823)) (node (lf 70926084186217) (lf 7231925392399170682888) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293509) (lf 8560181066288524214332) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 12482871354) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16376283332) (lf 127550328922132) (lf 16376283332) (lf 16376283332)) (node (lf 8121131113) (lf 8560172032700990390284) (lf 8121131113) (lf 8121131113))) (node (node (lf 3154255887) (lf 15033720928) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 8264961099116549947444) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 107764957872184) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 1062977062656868372) (lf 2023647) (lf 2023647))) (node (node (lf 172041) (lf 1117005970372755534) (lf 172041) (lf 172041)) (node (lf 1135011022429913244) (lf 117661166649420) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16712016073) (lf 1099008064269221996) (lf 16712016073) (lf 16712016073)) (node (lf 3178789) (lf 1098976173398360114) (lf 3178789) (lf 3178789))) (node (node (lf 15101075617) (lf 119857237147676) (lf 15101075617) (lf 15101075617)) (node (lf 128106595131529) (lf 891787499385962504) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990771) (lf 8560136001704948105224) (lf 1990771) (lf 1990771)) (node (lf 3359055) (lf 8560235117180634153034) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 89619861962768) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 13826064462) (lf 100617462112403) (lf 100617462112403)) (node (lf 794711) (lf 882795693293994020) (lf 794711) (lf 794711)) (node (lf 8255135803) (lf 882795691481792532) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143082815497) (lf 98966985867316) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362543159) (lf 1080962874132234292) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 134153237332024) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 8707664933691781955620) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 1135039058432458864) (lf 14698373275) (lf 14698373275)) (node (lf 12953559201) (lf 1117005965339246668) (lf 12953559201) (lf 12953559201)) (node (lf 9224444023324234301610) (lf 801715503818244104) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 9003056040948131495986) (lf 3457327) (lf 3457327))) (node (node (lf 12148056197) (lf 900825489059872796) (lf 12148056197) (lf 12148056197)) (node (lf 1053962173398212802) (lf 1004392886252634124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 9003056017858387312648) (lf 16846315731) (lf 16846315731)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 1351817) (lf 117659421818926) (lf 1351817) (lf 1351817)) (node (lf 16174932169) (lf 105014366601236) (lf 16174932169) (lf 16174932169)) (node (lf 16712114357) (lf 9002749775282748817420) (lf 16712114357) (lf 16712114357))) (node (node (lf 9597722763) (lf 927848736091652124) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 131955757547606) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794205) (lf 122606687027238) (lf 1794205) (lf 1794205)) (node (lf 139105067245757) (lf 1044932977064558612) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013723795) (lf 1116999922857476160) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 9298140897932261146678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 1098986074036666436) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 8707809048879858073636) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 7084360451406527102992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 8855446079352376918102) (lf 15369543813) (lf 15369543813)) (node (lf 7449731119) (lf 747672308692598792) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 1098989367538040888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 138550545711156) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668972421186) (lf 107764957872148) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 1062926485121597452) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797112474236461066) (lf 12886237248) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 103366241173668) (lf 927851486078681134) (lf 103366241173668) (lf 103366241173668)) (node (lf 1843297) (lf 882810542271004722) (lf 1843297) (lf 1843297)) (node (lf 909407) (lf 1062952873400696852) (lf 909407) (lf 909407))) (node (node (lf 5838659591) (lf 123158389325900) (lf 5838659591) (lf 5838659591)) (node (lf 106115557187741) (lf 1008911876090331200) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196226605860044900) (lf 1098989372571549770) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 7748515307749944885286) (lf 3326229) (lf 3326229))) (node (node (lf 4362346525) (lf 8265123208911926280208) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 738665112055087112) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723048) (lf 8560090965708674318344) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227975) (lf 9003056046445689634876) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 16174669969) (lf 136351925076026) (lf 16174669969) (lf 16174669969)) (node (lf 5839151127) (lf 129757338238996) (lf 5839151127) (lf 5839151127)) (node (lf 136905775554793) (lf 8707754992490189996044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301723143) (lf 16644333688) (lf 5301723143) (lf 5301723143)) (node (lf 100617327796375) (lf 900825490670485556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 122608834625592) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 6936723459416915230756) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 1080981571400237142) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 981897981886939214) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 6124949611188743929864) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 7748515314347014651954) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 138548935098396) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 1044940126038065160) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896979) (lf 8560172030501967134728) (lf 7986896979) (lf 7986896979)) (node (lf 3539279) (lf 9003074085033454960744) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 963877532305375248) (lf 13356032135) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 16107765872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 1004411579561197604) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1062939679260966932) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971784712) (lf 864791194952532022) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 8043744285419708792884) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 882808887433527356) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 891802890870915108) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537050976269) (lf 8264843985735028801552) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 1008926169741606988) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 891787497707831304) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 909830483788398648) (lf 3309875) (lf 3309875))) (node (node (lf 56628540203047) (lf 981894680399265820) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 76972189745164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 76969572204556) (lf 68727597867061) (lf 68727597867061)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 127554490237064) (lf 138550143057966) (lf 127554490237064) (lf 127554490237064)) (node (lf 16174932113) (lf 122606686879764) (lf 16174932113) (lf 16174932113)) (node (lf 16443547829) (lf 8707610877302113878028) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476787339) (lf 1080953531236483100) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 131956025983066) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980385949) (lf 122606955462698) (lf 16980385949) (lf 16980385949)) (node (lf 17249050861) (lf 107756703383572) (lf 17249050861) (lf 17249050861))) (node (node (lf 14161436819) (lf 117661167542358) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 9150449853951027707962) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 945864786217418822) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 801731996895559718) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 9297969740255699828752) (lf 1564833) (lf 1564833)) (node (lf 56630151012359) (lf 9298276025712291807322) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943823) (lf 8707610875103090622472) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 1062977062656868408) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 12214435894) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698602707) (lf 108858027065364) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 7453331359479384997900) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 1638595) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134153036538020) (lf 9150548926545760272430) (lf 134153036538020) (lf 134153036538020)) (node (lf 843877) (lf 1044940128856637490) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1044942872669356052) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 136352529055820) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 9150512907644345892928) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361844068098148) (lf 1062964973599031378) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490077) (lf 882798990016839722) (lf 3490077) (lf 3490077))) (node (node (lf 794657) (lf 98966515908636) (lf 794657) (lf 794657)) (node (lf 8486466157489704943750) (lf 74771019005960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974511) (lf 882780298319167496) (lf 1974511) (lf 1974511)) (node (lf 3162443) (lf 7748542345840383574084) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 113262583201856) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164759) (lf 860280998322323492) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754200477940) (lf 8707809035685718540300) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11745222795) (lf 109964250431534) (lf 11745222795) (lf 11745222795)) (node (lf 855784546461073558) (lf 8265006135112823734324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925283) (lf 115455096930360) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 8560054952304818077732) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644179) (lf 1080983770423492698) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 1117012567778066522) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 7231754255613330292744) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 7748524321546269409330) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 810733699934355484) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 1098983321566609416) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7718199347) (lf 8707754990291166740488) (lf 7718199347) (lf 7718199347)) (lf 3277139))) (node (node (node (lf 1140924421) (lf 1080971122617221136) (lf 1140924421) (lf 1140924421)) (node (lf 8929061901273685835922) (lf 14362001484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696389844702937114) (lf 945860936114782244) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846119099) (lf 846767993437601812) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940489) (lf 963877534855512118) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 7084387493895012302902) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 1098981670956818492) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 1062939679261130788) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12684861595) (lf 105562780467216) (lf 12684861595) (lf 12684861595)) (node (lf 1614019) (lf 1117024657037197388) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144652) (lf 1062924286098046984) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359031) (lf 1098981670956531768) (lf 3359031) (lf 3359031))) (node (node (lf 10847144912192639614982) (lf 1116978477548535836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 882810539720867852) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936101522781798452) (lf 1044912086343385100) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 10994736874783047434250) (lf 13423247412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429406408) (lf 105015306240020) (lf 131956429406408) (lf 131956429406408)) (node (lf 8121147495) (lf 7231925394598193938444) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624500363) (lf 11677319203) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299797) (lf 136355548954736) (lf 64325524299797) (lf 64325524299797)) (node (lf 794719) (lf 1044928579018416170) (lf 794719) (lf 794719)) (node (lf 16980549821) (lf 127550328602644) (lf 16980549821) (lf 16980549821))) (node (node (lf 3557007381) (lf 136352864600099) (lf 3557007381) (lf 3557007381)) (node (lf 33539064504349) (lf 1116994970222952506) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 1062958376529264710) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 846767993437749286) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 9150449830861283524624) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 14965792824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 7305676339897124077576) (lf 16040714415) (lf 16040714415)) (node (lf 3178821) (lf 7453367414664683094076) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 136351656640566) (lf 11745452175) (lf 11745452175)) (node (lf 1728709) (lf 115461539381268) (lf 1728709) (lf 1728709)) (node (lf 66528440393833) (lf 9002857861673805905932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85771571798148) (lf 14362632278) (lf 85771571798148) (lf 85771571798148)) (node (lf 65424767508531) (lf 900819993112264756) (lf 65424767508531) (lf 65424767508531)) (node (lf 106994141370981130044981282) (lf 1098976173398679602) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 1044946171204288532) (lf 2056431) (lf 2056431))) (node (node (lf 1543675913) (lf 963883583041880142) (lf 1543675913) (lf 1543675913)) (node (lf 139100905971869) (lf 9150593972437638709312) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638241481) (lf 1062977068226936936) (lf 15638241481) (lf 15638241481)) (node (lf 3440927) (lf 882803388063350834) (lf 3440927) (lf 3440927))) (node (node (lf 10805813393) (lf 13423050780) (lf 10805813393) (lf 10805813393)) (node (lf 13490512009) (lf 860290892048072712) (lf 13490512009) (lf 13490512009)) (node (lf 1974509) (lf 1044909887320424456) (lf 1974509) (lf 1974509)) (node (lf 3293515) (lf 9003056050843736145988) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 9597689991) (lf 9597689991)) (node (lf 63225878470707) (lf 131954281152576) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951382) (lf 122606552809508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 747687700647411732) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 981891932828155950) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 963880283500363828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 127558314950712) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 7305712384087305895972) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 1117015860944044067) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 963883575726948428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 8560199075189475590194) (lf 3309867) (lf 3309867))) (node (node (lf 1315106070263537698) (lf 9150404801462079504412) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 99740291233317385788735498) (lf 76972189450252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 8560235080896750436360) (lf 16443662547) (lf 16443662547)) (lf 3211609))) (node (node (node (lf 13490069641) (lf 10469269532) (lf 13490069641) (lf 13490069641)) (node (lf 31339638579221) (lf 16643981388) (lf 31339638579221) (lf 31339638579221)) (node (lf 16846119115) (lf 1044925280483532836) (lf 16846119115) (lf 16846119115)) (node (lf 68727329366077) (lf 93462246801428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 1080971125167358006) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 7896071254737473241142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676901) (lf 909834883244310596) (lf 15906676901) (lf 15906676901)) (node (lf 3260675) (lf 7453367401470543560740) (lf 3260675) (lf 3260675))) (node (node (lf 12684861581) (lf 117657408552976) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 9150548944137946316878) (lf 1613893) (lf 1613893)) (node (lf 131957302051044) (lf 6567779555349635563528) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506487) (lf 1044942872669356088) (lf 3506487) (lf 3506487))) (node (node (lf 127005875364007) (lf 9298167905236374257692) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 909804096918732812) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320629) (lf 738667308461096972) (lf 136905641320629) (lf 136905641320629)) (lf 3195235))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 1368201) (lf 13423198254) (lf 1368201) (lf 1368201)) (node (lf 13893165199) (lf 1062954524816015372) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028021) (lf 7748371178268217606156) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033271307) (lf 85767007526940) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 136353267253326) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980386011) (lf 1098968476817285156) (lf 16980386011) (lf 16980386011)) (node (lf 14020088513050675347516) (lf 891810587452260372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3422773267) (lf 1008913531397734458) (lf 3422773267) (lf 3422773267)) (node (lf 138001394393259) (lf 1117002670965456950) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892455) (lf 1044942878508122180) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 138548129792016) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 8265123247394833252438) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 7453223270889304653832) (lf 7584211023) (lf 7584211023)) (node (lf 3473723) (lf 1098987168514752568) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 123157382692916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 14965735444) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 909804095509299212) (lf 16712130803) (lf 16712130803))) (node (node (lf 42333143965709) (lf 13087703092) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460787) (lf 8043591159733843034158) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827035) (lf 122607492333618) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 909830483788398612) (lf 1007735) (lf 1007735))) (node (node (lf 450583) (lf 119857706909772) (lf 450583) (lf 450583)) (node (lf 68723839311901) (lf 1008916280579457088) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266164902) (lf 1044946171204460618) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 8560136018197622521894) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627507527822) (lf 8265069165716397735952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 74773166194696) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161132323242088) (lf 7305712368694143107080) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 7748542341442337062972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 1581231) (lf 113262180548666) (lf 1581231) (lf 1581231)) (node (lf 1761367) (lf 127558314950676) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 8707745985290935238668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 15033172035) (lf 5301739535) (lf 5301739535)) (node (lf 65424633159703) (lf 8855256909476329340980) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876131) (lf 107758515421240) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 1099005860212703252) (lf 2023615) (lf 2023615))) (node (node (lf 466965) (lf 1135020368882270286) (lf 466965) (lf 466965)) (node (lf 1135012671898681500) (lf 119860189937740) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9150666052579048063176) (lf 1099008059235991647) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195173) (lf 9002857882564526833714) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 15638012041) (lf 945860934235734024) (lf 15638012041) (lf 15638012041)) (node (lf 8255348851) (lf 9002857859474782650376) (lf 8255348851) (lf 8255348851)) (node (lf 3408207) (lf 8707809069770579001418) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 107212048007184) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 14362935382) (lf 133602945179827) (lf 133602945179827)) (node (lf 991319) (lf 1004410480049553444) (lf 991319) (lf 991319)) (node (lf 16980599027) (lf 891802890870751252) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035172900632860393480) (lf 107214463926324) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 1135006070465986612) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 134148203995192) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 9002812838871671652388) (lf 17249050865) (lf 17249050865))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559293) (lf 1135020364117164108) (lf 17248559293) (lf 17248559293)) (node (lf 1941613) (lf 74770548949000) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 9003074055346641010738) (lf 3506479) (lf 3506479))) (node (node (lf 15369412773) (lf 864776895462899740) (lf 15369412773) (lf 15369412773)) (node (lf 981897982089117834) (lf 765688908842614796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 738667307118788620) (lf 16846315699) (lf 16846315699)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 1908901) (lf 123156980039726) (lf 1908901) (lf 1908901)) (node (lf 13893181585) (lf 90166329114644) (lf 13893181585) (lf 13893181585)) (node (lf 16980549861) (lf 747674507715854348) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403029131) (lf 963877533110681628) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286613) (lf 136353804124246) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980336797) (lf 882796792805621798) (lf 16980336797) (lf 16980336797)) (node (lf 16980599021) (lf 1062947375842476052) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161207443) (lf 13422395427) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 9150666024534118629430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927751) (lf 1098986069003329604) (lf 7449927751) (lf 7449927751)) (node (lf 3260681) (lf 8707908128071660404772) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 810727102864588816) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 9150666042126304673878) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194347) (lf 6936723444023752441864) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 1044950569250865208) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 102266795671606) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470404365078690807826) (lf 107758515421204) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 1098955282677432332) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797112474035109892) (lf 13087801408) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574692) (lf 1008901980485681198) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1585337444088922144) (lf 882803389875388466) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 1098981670956531732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 131952334995532) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 1080969471202000960) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621357445551800420) (lf 1098989367538212938) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375389) (lf 801734195918815274) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 8855419019271705673744) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 860280996443275272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192107241) (lf 8707664918298619166728) (lf 132507192107241) (lf 132507192107241)) (node (lf 3260743) (lf 7453376426261984362564) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 1581201) (lf 138550948364346) (lf 1581201) (lf 1581201)) (node (lf 7986667543) (lf 134153237331988) (lf 7986667543) (lf 7986667543)) (node (lf 141303956283625) (lf 7748542315054057996300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301985295) (lf 16644595832) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 864790089602433076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 111057050353720) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 7231871364596804927524) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 1117010368419266646) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 981902379933450326) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 6567671468958578475016) (lf 8255266891) (lf 8255266891)) (node (lf 3326245) (lf 8560172053591711318066) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 6641611578635998052380) (lf 417827) (lf 417827)) (node (lf 58829174317131) (lf 1044909887320743944) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986896947) (lf 8707745983091911983112) (lf 7986896947) (lf 7986896947)) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 981874338628845584) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273753084066) (lf 16644636792) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626072694859) (lf 909832139095752740) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 1098968476816801812) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971768328) (lf 878307492667850806) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120639541) (lf 8265105214304626065460) (lf 8120639541) (lf 8120639541)) (node (lf 7852564517) (lf 909830485197799484) (lf 7852564517) (lf 7852564517)) (node (lf 17249018049) (lf 909817289648832548) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478020867438799962132) (lf 95667175669776) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 581699) (lf 1117012562409111628) (lf 581699) (lf 581699)) (node (lf 68727060930637) (lf 909801896485748744) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326259) (lf 945859281344233528) (lf 3326259) (lf 3326259))) (node (node (lf 56628003266567) (lf 1008916278163537948) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928551710789) (lf 122604942196748) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724936103172250681444) (lf 846753699786293260) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 16175079625) (lf 105014769303572) (lf 16175079625) (lf 16175079625)) (node (lf 9298276040563618513076) (lf 9002758782482003574796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624270987) (lf 1080971123422527516) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 131956428636256) (lf 64325255864341) (lf 64325255864341)) (node (lf 2072733) (lf 882810541734133802) (lf 2072733) (lf 2072733)) (node (lf 17249050813) (lf 108856349229076) (lf 17249050813) (lf 17249050813))) (node (node (lf 945853788618670227) (lf 119860190797914) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738222026805) (lf 1117002671233892410) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577798375) (lf 945864779774967878) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 6936777503711955402790) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 7084369458605781860368) (lf 1826977) (lf 1826977)) (node (lf 56630687883271) (lf 9150666047623862812768) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943791) (lf 9002758780282980319240) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 1099005860212703288) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 117659958689846) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 122608834625556) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 7748479264659274694668) (lf 16577650871) (lf 16577650871))) (node (node (lf 79174300680324) (lf 1335372) (lf 79174300680324) (lf 79174300680324)) (node (lf 1499191) (lf 9298122879135705120814) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 1062954527366152242) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 1062957271447273492) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 138546787221539) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 8265105220901695832128) (lf 106115557138589) (lf 106115557138589)) (node (lf 16712016103) (lf 1062964968028889170) (lf 16712016103) (lf 16712016103)) (node (lf 3522845) (lf 909820588183715882) (lf 3522845) (lf 3522845))) (node (node (lf 4362346513) (lf 100066027552796) (lf 4362346513) (lf 4362346513)) (node (lf 13490512069) (lf 105012487716872) (lf 13490512069) (lf 13490512069)) (node (lf 16175177961) (lf 891787497708126216) (lf 16175177961) (lf 16175177961)) (node (lf 3195211) (lf 8560199085085080240196) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764803079) (lf 734172510832263184) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 860285396368900132) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437736) (lf 8707908114877520871436) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 13892706443) (lf 107214061273134) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161190) (lf 8855301945472603127860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990851) (lf 122609640030264) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 801730897383931940) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 1117012567442522202) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 1080987069293920352) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 7453115184498247565320) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 8560181060790966075442) (lf 3162411) (lf 3162411))) (node (node (lf 1466531) (lf 8264952078723155656732) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 1098953083654496264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395719213236274) (lf 7748542312855034740744) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3293523))) (node (node (node (lf 1188959098322862084) (lf 1116999919636250640) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482805) (lf 14630469708) (lf 1482805) (lf 1482805)) (node (lf 14698569931) (lf 945846088077295652) (lf 14698569931) (lf 14698569931)) (node (lf 9298289549712696230074) (lf 882796790993436692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187981) (lf 1008906383028650038) (lf 1187981) (lf 1187981)) (node (lf 33539064487979) (lf 900825490804703286) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241477) (lf 891820491177246788) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 1098968476816965668) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 13422952464) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 1135039055815114828) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590604) (lf 1098953083653881864) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408183) (lf 891820483057057848) (lf 3408183) (lf 3408183))) (node (node (lf 12282355879) (lf 1134992876326453276) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 882782499154460684) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13724936103172250566708) (lf 1062926485121302540) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 10994736881380117200906) (lf 12080218164) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159128375440) (lf 122607492284436) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147479) (lf 8560090967907697573900) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 138554572243056) (lf 64324987297813) (lf 64324987297813)) (node (lf 778331) (lf 1062954526829281322) (lf 778331) (lf 778331)) (node (lf 16980484285) (lf 129749620293652) (lf 16980484285) (lf 16980484285))) (node (node (lf 10182836931262867980292) (lf 138551888470140) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860085) (lf 9150566947541339553850) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 1062958370959122502) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 882796790993584166) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 981894679593959440) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 860264503768612872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 7453250292487068925960) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195205) (lf 7748515319844572790844) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 11745419407) (lf 138550679928886) (lf 11745419407) (lf 11745419407)) (node (lf 2007251) (lf 115455096930324) (lf 2007251) (lf 2007251)) (node (lf 8121147497) (lf 7305793435686459179020) (lf 8121147497) (lf 8121147497))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 819754093328646196) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 105015977410616) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 1062960569982205972) (lf 2056415) (lf 2056415))) (node (node (lf 188437) (lf 981897981551394894) (lf 188437) (lf 188437)) (node (lf 864795044787683484) (lf 9298167925027583557696) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 136905372803273) (lf 1062977062656868447) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473695) (lf 909824986230226994) (lf 3473695) (lf 3473695))) (node (node (lf 12953329821) (lf 10469605404) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147913) (lf 882810539452432392) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248952553) (lf 1062924286098341896) (lf 17248952553) (lf 17248952553)) (node (lf 3342667) (lf 9003074065242245660740) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 136352327729216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553853078) (lf 860290893927120932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 801730896981164052) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 1008913530592428078) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 1008916279774150708) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315726437) (lf 129755190755384) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 7453286336677250744356) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 981897974504865868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 9002641686692668473352) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 9002920932959310135346) (lf 3326251) (lf 3326251))) (node (node (lf 1315106069256880132) (lf 900822190524940316) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314800843) (lf 122604941901836) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 8707809033486695284744) (lf 16443662515) (lf 16443662515)) (lf 3277145))) (node (node (node (lf 900799099506311300) (lf 10940022812) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 16912449612) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698504347) (lf 1062954526426628132) (lf 14698504347) (lf 14698504347)) (node (lf 14020102025499227619436) (lf 1098971775351734292) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1543675923) (lf 1116999922186387510) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648939) (lf 8265006136212335362102) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 1004413780731969604) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 7748515306650433257508) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228684) (lf 119856431841296) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459221259950268482) (lf 8265123242996786741326) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 138554573168874) (lf 738665109437841416) (lf 138554573168874) (lf 138554573168874)) (node (lf 3277113) (lf 1062957271447273528) (lf 3277113) (lf 3277113))) (node (node (lf 8486322024707295297670) (lf 9298275991627431346204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 945860934504169484) (lf 13893198023) (lf 13893198023)) (node (lf 16980549875) (lf 6936714439023520940044) (lf 16980549875) (lf 16980549875)) (lf 3228003))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 1908903) (lf 11677564974) (lf 1908903) (lf 1908903)) (node (lf 8781650092016033906830) (lf 1098983321835044876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 8560027917512914272268) (lf 16712114405) (lf 16712114405))) (node (node (lf 2885902347) (lf 89620667269148) (lf 2885902347) (lf 2885902347)) (node (lf 64324987412517) (lf 138552290541646) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101288605) (lf 1099000915631702052) (lf 15101288605) (lf 15101288605)) (node (lf 14020102025498824900668) (lf 909824986230177812) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5570256915) (lf 1116999922454822970) (lf 5570256915) (lf 5570256915)) (node (lf 102816351084699) (lf 1116992771199696950) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986815079) (lf 1044942872669577284) (lf 7986815079) (lf 7986815079)) (node (lf 3457287) (lf 8560199067492894195748) (lf 3457287) (lf 3457287))) (node (node (lf 778263) (lf 6641611572038928285712) (lf 778263) (lf 778263)) (node (lf 15369576645) (lf 8855419057754612645974) (lf 15369576645) (lf 15369576645)) (node (lf 7584210991) (lf 8560027915313891016712) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 945866977925742648) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 131953475846196) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757748243) (lf 105015977410580) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 945832893065134092) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 12215148598) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322573477) (lf 8264952088618760306734) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827031) (lf 860290894866645042) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 945859281344233492) (lf 1007727) (lf 1007727))) (node (node (lf 712727) (lf 119859854393420) (lf 712727) (lf 712727)) (node (lf 68723570810909) (lf 1117002671636545600) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 1062960575552520266) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 9002857875967457067046) (lf 3277077) (lf 3277077))) (node (node (lf 270365) (lf 8265105194513416765456) (lf 270365) (lf 270365)) (node (lf 118210990497927) (lf 122604673466376) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242088) (lf 7453286321284087955464) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162439) (lf 8560199080687033729084) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (node (lf 5839151175) (lf 129755190755348) (lf 5839151175) (lf 5839151175)) (node (lf 8121131065) (lf 7453376395475658784780) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301723147) (lf 15033983072) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 9150404814656219037748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 122608700391480) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 1099008059235991572) (lf 1958111) (lf 1958111))) (node (node (lf 270345) (lf 981902379597906006) (lf 270345) (lf 270345)) (node (lf 532543) (lf 123158724870220) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 630578715964833800) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 7305793456577180106802) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 131951865233436) (lf 303139) (lf 303139)) (node (lf 1044945627757707400) (lf 945830694914506760) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679251) (lf 7453367386077380771848) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 8707908148962381332554) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 927831143100301328) (lf 11208417415) (lf 11208417415)) (node (lf 133603213615283) (lf 14631370842) (lf 133603213615283) (lf 133603213615283)) (node (lf 991329) (lf 891817740586237988) (lf 991329) (lf 991329)) (node (lf 16980599019) (lf 945846087204503572) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224988445433233416) (lf 963877534721294388) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639543) (lf 7896134304032744914996) (lf 8120639543) (lf 8120639543)) (node (lf 7315693637) (lf 134155384815672) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 846766893926121508) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 85771570872336) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 1008923970718318668) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930667) (lf 846751500763037704) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162419) (lf 882808885621522488) (lf 3162419) (lf 3162419))) (node (node (lf 1026919682161262724) (lf 8265006121918684200988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053955576127045770) (lf 860285394758287372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 747674506507747340) (lf 16309182643) (lf 16309182643)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 131953073193006) (lf 15637717129) (lf 15637717129)) (node (lf 16175079631) (lf 122606552645652) (lf 16175079631) (lf 16175079631)) (node (lf 139104664461493) (lf 6936723446222775697420) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476770955) (lf 981891931620196380) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 138552827412566) (lf 64325524332597) (lf 64325524332597)) (node (lf 2072801) (lf 1098969576328912934) (lf 2072801) (lf 2072801)) (node (lf 16980598973) (lf 1098976173398310932) (lf 16980598973) (lf 16980598973))) (node (node (lf 12013756563) (lf 13423370316) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 900825491073138746) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798631) (lf 1099000917779185732) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 9003056033251550101540) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 8264952072126085890064) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 8855446081551400173658) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 7305658325498614562824) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 1062964968028782648) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3342709) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 122608700391444) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 7231970430594467725324) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474236461060) (lf 1638563) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 134153036538034) (lf 1080959575597350958) (lf 134153036538034) (lf 134153036538034)) (node (lf 2105569) (lf 1004410480989077554) (lf 2105569) (lf 2105569)) (node (lf 2105595) (lf 909834881834975252) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 131954482479180) (lf 12282159251) (lf 12282159251)) (node (lf 103916399665309) (lf 1116998268757835840) (lf 103916399665309) (lf 103916399665309)) (node (lf 1621361843598311524) (lf 1044950575089516626) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391773) (lf 7231925411090868355114) (lf 3391773) (lf 3391773))) (node (node (lf 270353) (lf 9150593946049359642640) (lf 270353) (lf 270353)) (node (lf 8486430125394151096454) (lf 860285394489851912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194349) (lf 9002812823478508863496) (lf 16175194349) (lf 16175194349)) (node (lf 3293511) (lf 7748524331441874059332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 882795696314450053) (lf 3506559) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1974465) (lf 13423345728) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 134155384815636) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 8560199054298754662412) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956871) (lf 16912769148) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418967) (lf 7896071253637961613364) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990891) (lf 122609103093816) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 6567806592340562624548) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 1135024766928781398) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 1008923977697722454) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 630578718380752904) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 8707746006181656166450) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 7600842270470639566876) (lf 1351843) (lf 1351843)) (node (lf 58829979639883) (lf 1062954524547579912) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 9002893888271801679880) (lf 8255332435) (lf 8255332435)) (lf 3195219))) (node (node (node (lf 1122313) (lf 981891930814890000) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 16913072252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765570287405265141786) (lf 909817291058266148) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16846250203) (lf 801731996492808212) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187983) (lf 109964250497078) (lf 1187983) (lf 1187983)) (node (lf 8120705081) (lf 8855419039062914973748) (lf 8120705081) (lf 8120705081)) (node (lf 6778560549) (lf 1044940129527726140) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 945846087204667428) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478020867438799962124) (lf 98965710602256) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 614467) (lf 1135026961187029068) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630988) (lf 945830694041583624) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391797) (lf 1044938474622779448) (lf 3391797) (lf 3391797))) (node (node (lf 56628540137479) (lf 1135017067730141212) (lf 56628540137479) (lf 56628540137479)) (node (lf 42336231399437) (lf 860290892316508172) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681396) (lf 882782497342128140) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101141137) (lf 122606955347988) (lf 15101141137) (lf 15101141137)) (node (lf 2023543) (lf 801717703244398604) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 1116999920441557020) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 136354475212896) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553499271324) (lf 882798991828877354) (lf 138553499271324) (lf 138553499271324)) (node (lf 16980549869) (lf 111055640920084) (lf 16980549869) (lf 16980549869))) (node (node (lf 1946329107) (lf 123158725681248) (lf 1946329107) (lf 1946329107)) (node (lf 35738222026781) (lf 1135017069743407162) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 1044943978019749958) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 7231925408891845099558) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 9150404794865009737744) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 122604673818632) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911055) (lf 6567806576947399835656) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 1099008059235991608) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 123157516910646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 111057050353684) (lf 14430134419) (lf 14430134419)) (node (lf 9150697582724241866934) (lf 8560136003903971360780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771571798154) (lf 622659) (lf 85771571798154) (lf 85771571798154)) (node (lf 31339772796967) (lf 9150593962542034059310) (lf 31339772796967) (lf 31339772796967)) (node (lf 942183) (lf 1098976173398417458) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 1098986069003108372) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 138549404860492) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472885) (lf 9150548936441364922432) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257865) (lf 1098993770618060882) (lf 15638257865) (lf 15638257865)) (node (lf 3359007) (lf 1098971775351849002) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 102265050841116) (lf 6509830161) (lf 6509830161)) (node (lf 110514274869385) (lf 74773166489608) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177961) (lf 909801896486043656) (lf 16175177961) (lf 16175177961)) (node (lf 3244363) (lf 8707809066472044118084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 119859653066816) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 1004400584444756004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477928) (lf 9003056020057410568204) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 11745222791) (lf 927848737299611694) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161174) (lf 9150449850652492824628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990819) (lf 127556167467064) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 6936777502612443775012) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 1135026965952036954) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 1117015866312949856) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 7748263089678137262088) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 9002902918560800620594) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 8855247889082935050268) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1099000913752653832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 8560199052099731406856) (lf 16577896691) (lf 16577896691)) (lf 3342675))) (node (node (node (lf 13490004103) (lf 1134996725959720976) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286643) (lf 15033172044) (lf 33538930286643) (lf 33538930286643)) (node (lf 16846119123) (lf 1004418176631062564) (lf 16846119123) (lf 16846119123)) (node (lf 2072701) (lf 1062940778772611092) (lf 2072701) (lf 2072701))) (node (node (lf 1187977) (lf 1008913531129298998) (lf 1187977) (lf 1187977)) (node (lf 67623924949035) (lf 864791189114060854) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443613413) (lf 891820484734795844) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 9002857874867945439268) (lf 3187075) (lf 3187075))) (node (node (lf 10805813389) (lf 9664299024) (lf 10805813389) (lf 10805813389)) (node (lf 1663171) (lf 1135043453861691468) (lf 1663171) (lf 1663171)) (node (lf 1135039063399416036) (lf 6125057697579801018376) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424567) (lf 909834881834975288) (lf 3424567) (lf 3424567))) (node (node (lf 12282290311) (lf 8265069172313467502620) (lf 12282290311) (lf 12282290311)) (node (lf 1695823) (lf 891817738975625228) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 1098955282677137420) (lf 139104933028083) (lf 139104933028083)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 102816082649227) (lf 113261777895476) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955221397648) (lf 4228317204) (lf 131955221397648) (lf 131955221397648)) (node (lf 8121147447) (lf 9002812825677532119052) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 11677491246) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 138555109113976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 1098983323848310826) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 134148203675668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237015) (lf 113254932774947) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 9298167921729048674362) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 1098987173548294214) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 1062940778772758566) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 1008916277358231568) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 630578720997998600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 8707628889501600137224) (lf 1974385) (lf 1974385)) (node (lf 3227973) (lf 8707746011679214305340) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 105565599039546) (lf 16040452263) (lf 16040452263)) (node (lf 16443400389) (lf 122609640030228) (lf 16443400389) (lf 16443400389)) (node (lf 66528440295481) (lf 7453367388276404027404) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140973579) (lf 14631067738) (lf 1140973579) (lf 1140973579)) (node (lf 65424767508503) (lf 7896026217641687826484) (lf 65424767508503) (lf 65424767508503)) (node (lf 1925349) (lf 122608163455032) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 1098989367538040852) (lf 2056383) (lf 2056383))) (node (node (lf 3825475605) (lf 1008919579315667022) (lf 3825475605) (lf 3825475605)) (node (lf 1135012671898730676) (lf 9150666030031676768320) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16712081641) (lf 1099005865245966440) (lf 16712081641) (lf 16712081641)) (node (lf 3490079) (lf 1044932977064607794) (lf 3490079) (lf 3490079))) (node (node (lf 12953329809) (lf 113260167282716) (lf 12953329809) (lf 12953329809)) (node (lf 15638012101) (lf 882780300131205128) (lf 15638012101) (lf 15638012101)) (node (lf 1974505) (lf 1098953083654176776) (lf 1974505) (lf 1974505)) (node (lf 3375437) (lf 8560199086184591867974) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 138551351017536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 1004406082002976804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 90163711868948) (lf 8255332443) (lf 8255332443))) (node (node (lf 1187857) (lf 1116999921649516590) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 981883680853688372) (lf 3825655861) (lf 3825655861)) (node (lf 7852597349) (lf 129749620613176) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 7748434241857140441124) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 1135030264486920288) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 1008919572671742028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 738665108095533064) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 8560235103986494619698) (lf 3359023) (lf 3359023))) (node (node (lf 10773348927598900822020) (lf 8264979100320919928860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 860277698176778252) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 9002956938666584981512) (lf 16577880275) (lf 16577880275)) (lf 3293529))) (node (node (node (lf 1138699) (lf 10469531676) (lf 1138699) (lf 1138699)) (node (lf 33538661834789) (lf 119860592590926) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410684874907) (lf 1062939679261450276) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 97860293378068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3422724115) (lf 1135014320695902262) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 8855301946572114755638) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443547813) (lf 945863686705791044) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 8560172045895129923620) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 123154966773776) (lf 270363) (lf 270363)) (node (lf 1459208065340948484) (lf 8855419053356566134862) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 138554371817700) (lf 6936714436824497684488) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359035) (lf 1098986069003108408) (lf 3359035) (lf 3359035))) (node (node (lf 1368229) (lf 98967723868206) (lf 1368229) (lf 1368229)) (node (lf 16040714443) (lf 945832893937762316) (lf 16040714443) (lf 16040714443)) (node (lf 16443662517) (lf 7231862344203410636812) (lf 16443662517) (lf 16443662517)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p27514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a37fc6ff001d1bee37d800e8deb1bd4007472f835a126c25687ef107a1cbc0a7816d1076197434087ed108e1dfc14482f986920be217dc34905f511c624e847087f712841fd43d586de0f521ecc36f07b10f4e1b783d288630dc421850a986a242a284cc34f2131427e0e9909ea1370d4484d5069836e41a281fc6e1207d41de2a79076a0a70ddc82950558bce4152822c377208940561b59014a05b13a4816504d86ee413281cc36d2071400e1b990029ffb0d447fe424386aa090a203c4a9080d08960e982248453074c114422783a6089a1c6c37307190fae1bb83ea87cb0ddc1f243e386ee0f8a16ac35305a90b661a982d885b70d4c16d431186a20c42185c35106150c261a8830883fb07440fe422b83a608aa120c093048109ae0ea826a84df0754137443986f210e21d8c3750761117e253845e88bb129c22e445b894e116a169c35305a50b5e1a982d684e70754139426d83aa09b2138c1d504e108b60e9822c87670dd41d943af86ea0eba1d5c37507550eb61ba83ac87cf0ddc1f343e986ee0fa222bc4a708ad1166253845886cf0d3c1b34481894a1202857c375215d42460e99090a01f129c807503b83aa40ea80dc353203542fe0258fe0a17b13cc30a47398e72062a85dc03f07051dde4198776a17317c485bc383216b1e8c41650b38b7a20b2858c05f00d60f1a857c06b0a460eca06bc0d701a600aa1c1c36b070542b60a7816ca15706b43fb816d0e6b1e6439a50a98cd20c2a853c221061542961bc83730885428e84e89c8a1430f1c1fe83b2a13f0ddc2b084d8a13b297418b8a4a861b0d44186475d8a96020c25d821b100614863c5875c8a3b148428e86ca84bb073412e509b8cd20c3284cc6e706cd425e405870f8fd61c3a7fac5ab0ebf3fd43af5095818608da287c50f0b9a0b0c25d81f30e0a200a187c351061d424e1a88669061d42462b0809b0455423e249842283cf073c27f82a703cd4236270852ea11716642ca84d8a113072c041821ca10f102424b508594ca11945364b5796ae2a342338b4e96af11942318b56a1070524840c1431bd52b5e2708382958f36640a18e7a95732c0456b8ab905de2b1a56bc2e305ce2b5a83fc6b90d5e195a83ec6d10d0141ee01d8384a0f30d442ec85dd061541de0e58089043941d60e79074870b139c1c246f787e6139c2a5836b0396020c01d86f68f471fac3d1472989fe18522dec7eb0e5116c62de85b10d9541d602481e68e571e2c3954675898e132433a5073897e130433a5071869e1bc40e18366a0df161c1a680c3046941b641d883d103541ae36a835ca0d3126c36e84aca0cf13940199028a0cb139433d8574a0c713a42a581cb010640b410d8fed0e8541863b38724a0bf199437186caa0bb0dd425484a70765416e0a481431d254166044821a8ecf20d43b3505794ee15b454c4fbda0ae13b42748fbca0af3c042728f02a0ab044c21c42c786960b1a385c70b0f3940fe1a3903e870300d41c0505381220f92828c8470ebd413e3f78667907a1cba332c6670cca136205dc5590b3902de05b80130175413604883e6a09715741f383e3004619ac26c5049830a03a2823c15108e5411604883e8a08713c42aa857aa083126c0dc903f095a1e543f9c7f50fe540fe0dc8360a07b0d44338858d0d9540ee2f3811304dd40be25d902f0ae9077e27181dea073144402b839ca06f01d43a2870b906e1c2a81ac0f30165196607a80b48cab19643588654a067204c3a350318f4e1e6a1bec36b06f940be40788350ff140b60e3803903c140ae2a48572a04b010c8125029838e0a640f0502786d60e12812c0f30169408e1c0857520431e7c409c8311025407e14c90198cf617ca3aad0190ea91c063d18701203b1d2c14146f7843a1d5437b879b0709406e31a813705ad1ece3d99019906a1e6a80bc7b3106a1d0a0eec03b039613bc0ee501589d600fc1c2501382020472808c4ed053a0782807c635026e116a806c3710b8e0404218500b8d0203ac41d883d0e39402608e87490e4f205c393500783161f8c41e8738a00b192c32686caa007012c1c65001811e02c27ffc3770ac2026c1f34ffd8ce20c2a7fdc5bb1ff312542be4fef8ece20d4413474f9fde1d3a7fbc373076a0ff41c684bf07cd1d4e254859b080d1c1638287528f5f1fac3d74ff5908e20627f9c8350f651e9e37b87a69fe31e9c7f7c83510091f0640f87c09fdb20d43aa4feb8f521ed23e9c805104e3fa237ec6fd0fa5201e284839a8df31be44034fe98a5e12dc2f64fe189ea3f823b4c6fd0ed13f9e1da8e488f531be43d44fe58c8614ba7f1c7b3106a203a7f0c373077e0e323ddc7010f753f7e41a874e8eb320c43ac4fdd839e079a7edc50b0a5d3f663f8871f903e1c7a2c0c131026a00aa2bec581097e15f27ebc133025e00aa7eac0c301d53f4e3bf884710710d7e1a3835e96030bb417482df160109060e8824104492dc65b8846316d13f3e7e78f8907e63dda7e7c3f107de3df27cdc3f31f350a0e0e381dc80cf0a0c0338fcf1dee09e47a2428385060a3c13b828b1dc93f4635b86af02b60c327e7c27d05263b5a033c06705073f3c14182991da93f3e77a827f1e85019e7738f39050e3dca031c06300ce06921bfc36b06fd3f367e68fcf005e00cc6f24fcf9f9a357c01c8d469f9b00c401b803d1a91) (ReplayFast.packedGroup 6 0x152c84451bf8e2a1d1a8dec041237744140ef51b986a20d3c19f51b78c8628a28dac08f044946ce28491b180aa0e728d7c509211946b627791ab808246a688281e0a34f1e8c1c151a58082460a8d1c517076146862e98109085d2b2e35b86c50cad2aee55d82e31595467e0f085f1233b205c3a4519b8b9217c28ccc699067d465e2c385a8a32b0c8c4184623869219743fe412d863204b4311825705ba0b1c41891938ee61e32380c79710491796020870106f917862f285e08d0719743415191814a06a40b7518f89fa400a894c0cd2251463637e84baa0f741ec33e518b8dc6180c32951898dd6194a86ad0d506c1461e0a7865d05f146160db91368593188c09682c8a30713bc1c150f1863e43c28c0c5850b5145fe6de81431d39415e82b8a94a2fb45f47c986471f9545f632186491f2d117e09b845ea2f7196c84a415782ae05f2088c46716e10436088810d034945e62b68a9ea2ef10cc22b517582b60cbc0be435d83620c8c36a82e906b9443636a865b221945ce1a8815b034945c60ad830ea2df07d4121512f811e44ba8a0d141204d44be2ab822886670ccc89750d1837243428b6d05122d71e341b0513583521b440529134a2631ff4898502983521c843999028a2d302940d4911722cf3f640745133a26603a28b2c43308b5458e02981f2a2c3046c0d3816ca2bf06b488b515d8cb61a0a8a6d14d02d9456e09782d2a2b31f1c3f85157826e117284ac6d3212941ee83d84aca2ab1fb425651538e6e1f2a8a8c12d0c46408a8a7d0c301d52c7632e865b163942e607590b902d945363998786a1e3053c32e90f102dd452e37c87f8a29302a48a3c7190f49451610e805322871bfc3ad51418a5e44fe37c879ca27b0c3c0668215224d112e3c581510cb6062c2258470a277011427d8fdca23344641fc503fa1aa40fa89cc35f02de1ccc3ca5137818a03a2882d105070544d62b6911c8ed3048c090825d0ed21bea889c14f222505660ab81590055431e86385a8a2270c7c88951338e3e1cea3e2c7e30f8944c640c85a8a25f056c84948158e322052896c62d0d9544ae1e591298b160fe22f0c5e10d95449e2c58234a24b14bc891c6f90e894486338830ea23f1bd43a181e0a23b030c2c3901ea237053c18b816ea1d70c948755119a18603a288bc6d30959412e192904aa22b030c074871f0fe241a2889c65d05f544462ab8226a21f1b54886c35f0d06442e415878ea2131f2440050f58b0e43d2408c6f9102143d636f90f4a1ef061487b510783c244163a687a4a20741bc828871aa203198c1e58472a1ff3f5c16c50fd819a0fea825c1ab209543ee3398480a19b161486650f9818643de1af90d501d143d686c90f3a19216a2871c56d0da2054432d83cb0d06438c23950f18d0643be39a8842a1db05bc85c80e8a12b425425650eb8daa0d7a874c58507f1439e29183b0a1cb196c23950e38f162102870c4e921bf40b486ed0330ae9436e0d684aca1b306ac86bc6df06bd43563908794a1a706e482550d18dc20d7a867c7f30ec9412e370904aa19b03141fc50cb903a16aa827c16f209e12b2864c7971045431e25690c58fe62082861c7c30e3543062c58236a1731c7c39850a78dfa1e82850c65b08e14256341907b90561fba835d0691fb203aa825d04b06bd41661ae904b8f2a1fcc25650498f461cf2823c05b00ba0692820c6ff0e7940a6824816ea047062c400501f81d216a4808c72310453fa627590b895af196c4034851818a03aa427c7890fed213634084e50d05212e1bb90a08ebb072c3ae484986d6408a423c4df1fd1143e0e4850e8fa7137c3e9484589da407a41ec347208120ee1aa90a6906f0fcc83d4835806a2b5a419c34d212920c61a3906a870b0dac1c2438186d60e0240fc54f20b1201e24e90468feb0db440347eb807a40423f3c4ed2051077e0e381de8f330ddc82541d9838e07621b0c34706c108d61a682348433072c10c421d8396087210dc1cb04350f6e1b783da895b126c256439786da0e5a1cec36d07390b261a582c883e707240f941f1839207c211bc34d046d0f5e1b783d683b7071c0ed41e1838e078212fc1cd04bd0d761a3835c86b70d1c1ad4359868e0d62217c371085d0e661b6839887370db41cd439f86da0e7a215c371085510b61b8842c88df12742374473893a11ca1fcc4a107f11cde3cc87368f2f1e643cb47898f321e22391c7990e45062e3fa818a8e671fd439947c98fea1f223c5c7f50fcd1c863fa8720801f1e2c007474d8f161d3238cc78b0e311c463c587108edb1e2c3b646ff8fd61bfa3efc7eb0fbd1c5e3f587168fab1fac3ea4059903e016240ec81f10391f1e40f87c68ec7207c3b145d5906617523b8c8330ee120ae41e883a8fc720f43f14781907a1e023b7c83d0edd1ff642387fc8e07211c38147e1908e1f823e1c8470f851dfe423877e8ee7211c3b94817902e20aa3eec8170fb91df640b877c8f6f20c43db471590621c523edc8370fb51d0641a87408deb20d437a47cd906a1f32356c84d0d59209642886ac900721243564801909e1ab23ffc84b0d591ff642286ac8bab20942ea44bb8ffe12ea3fdc7fd09751fe63fd84ba8e831fe425d473f900612ea39ec8010975062e39f818a8e771cf40c547378e82062a383c73b03151c0e39b818a80b31c1c02c400f8e06)) (q (ReplayFast.packedGroup 6 0x319e3ce86f905ce42325e0c755204d2d4617382ef145d2c5611391ff0449096e12d8b1516a2138c2708c6096a334142778c78962b096c6088b1516a2319c5e091ab1a091c1e3bb87069783304412d8c67162a2d446588bc1162a2d448d58c669783304412d8bc119ae07825e0c7450df23044903825b19ea14245e04d13897a131c2bd4cb19822096c6338cb1162a2d448d5825b1a1613dc3088c11240e096c67a85091a261d1437c852d0b3e15f2689c35306aa07840198bbd0afe017c9144cd7806648d2633ccb1162a31846338c78996b15548264c67a40e319c1a98355196a2ea402f81fd18b212f42638cd710161e8c1c1803f1815335e28491af0a5a19142cf8c830c2215da65ac50900aa0dac41a879b0f4e0e743ce86f908ca46ba658ccb115960d4c1a78ab918b132c658a8b512356481c67a8d05246a14241a9834f006607843a286f90a5e18e455c8cc29947133c30a4b5186a20d3c13a923b16a231846558cb104fe342c8cc8ce896a309d491d922d18aa316413a8351069e09f413b8c832332317258accd7162a09d491d8cb116a231e41438cb296a309d491d92071946319c63e8c550b922d42651c27524760a1c1498ca2996331841438caa962b335c9038b1519ea34146308509040a2ef401981e10e8a1be45e0c52f0c8a330a58accd7240e2c549179239178231f40208cdd03c219143a286f9235d2f0691c85c923562d461028ba90a1207341b58b5118da4894629854b234e1cf258accd7162a46ac63c4b1586d6481c58a8c671962346c0e380410bce344c2e381e10e861d2c3a487a3102e20d41c285f3178215a62b48740962b32d458a91ab18f92c562f3850906d60d441a98355235631cc2e38b1503fa131c2648273004208b46058c53007e072c2a5904907052c561b5835106a60d54028801b003a017c1398ba9099e20d4116879b18a6072c58a4cd79a2e335c68f91191856330c10291bd82822ef288cc275237a302c62c8141245532d69038cab1962315465a80412232077a68fd2071a3e471c91d8c55196a01041419119a23208145d7523b86a20d4c1aa826d04d6132400e81fca38f0d441a98d0b238e32aa68fc35106a632c48e38d1e99af0d441a98d0518f234fc69d8cb306d601042ee826d04e609d400a80fb0042310466b81e10e9616f43d1811d106e059c0a08c01016603cc5e54d179a2e48e610291df179548de047822ca463020c0544d179a2e48c49169235840a2ef2919d2270e7d2f06903835306aa141428481fd00be2f02883c041220d48c668b922b840a2ea268bd2071a2e48ac67a922f98ce48b60209105050548ae5e78c6118fa2d449158c6c96a300d4284805507da409c3cd8b510f3948ae284836d039a4894629854b234e1cf42e9843d18e548a626381fca34f00d48d35119806a1d2c3d1838107e60fb488c4bcf8a1201540198bcea44f1d3414151198a1201543a1874b0e8a1e9c38786f90fea01d429681af018a168488c522586a20d54906c561013608b268bcd0b1a3e320c020850900aa2f3e14187430e8a2d463d386f9073a1194297425ba41a0e1c12d4b158a120db458a425b9822483426d850109ea13f427c835506a612f40fe805f06a212fc00d84c1003a09cc12d4b158f4e1d043fa854f0a960fdc1f38d2684b70d441aa822d240e096c5e98bcf17822f2c5d48bad175e152c1b685090c86071c2e4891ba29614ba12dd2070d8a068422e8d1724061adc362864f06a20d4c5a8891b162a2c14223825b23bf050c620425b86da0d441aa822d0a1214bc40291df1972350c64f825b2447152c3a051dfa3be10ec63951df8a1214bc406874d0066077c0a482871945345e68b8c671962347c01985c9050e477a90ed21d022304445b3522180220e3290fc5bd0239486690c8b06a43b11142328b70a437131c1f3516b8ee645aa90cc2e305ce2cba905c4df0512482a90bc42f242b1bf43d6512589c644940ef52138066077a4d7c46508ce269a4d4c9a908c626ba906cc11241a0e3490983c1174605246105213982208140a181451769484625080cd03154836903835306aa004400a802d008e01341c481fd0992141428c920d1782050c618520da41a31045d18c0b09c6015414187430e961d143d3870f0df20e6c03a852d241f0fdc06f859f083d48361a8835304e6050c5d48bcb175e138c14281d90e92205c2208bd3241717248ee52098faa1d2a903c35306aa4816291806b03f9480e90186490c8e34fa901ccd70c86338a900c53d0c9d47fe263801b03f947f62aa9044a3f701f48fcc01b016547de1aa834f0b7603d41295107a20e409a644c74d03c130466448c10a3eb00cc27791a8a3e702143a58717015947c61fe8ffea3df138c8de51ed8a120e5a8f5c475208947a603083b0a3cf02242a783d89913051464451e582f60d028f1c5b70af947860bd8351069e1a6c1a051df83c21d2440b91dd8c8617c28e9c16723a5476e07b807ca3b30cec4dc51d7863e28fa2f3c35106a6044e08985e704e50f0e1e191d5808e0e328e9c677068147460f08749102e191c2f851bf902615c259fd1bf01512bfe59f82e715fd473e1aa834f239b16fc12951b586a20d548da51cb94ba0b8c51d511186a20d5488851c98a0241d219ec351069e05ec19e51c78bba09b28e2c4fb20e9470e04180aca383) (ReplayFast.packedGroup 6 0x10c43e68724a3ef0eb46c151e5875e360a6b5c3b11ad51dae3ea876aa3c31a748e351db8c8611a28e9c29b02d6404a8e3c5570afd46f62ab857aa36b138c14151a9852e05ac85bd00903c141162f68d438ada14a2699c6430a5134ae2b083e89a17448c1414d058a920fc46158cff241e15ca67fc08507e202a2678c371020e020437a4ce985e609ca668c50b00a607c2615c0850a9230aa661c50900aa0e6a655c50b22c5329e284852e98e731cc1cb4c958fea31ce90a842c98570fc41eb4c2787e6409a22fc63508bd306e25f84bd07fa0ebc00d83e68e4f00e40198d52867b1c9c09f8c2b067a306c8d6827f050a309a60dc4ef0082306c65382972351315637084ac867b1c9c09f8c73067a2f9c5ec8c55180d0cf663982b1067931ce8f08c72990713bc02081e098e72f640a28be898ab172414280ff18a930ae393813f04b632ac6158c73056e330a639c0ff050a00f46398d0b03b203fc3a1876704ba174c21e8cfe98e713b42e481e104ba1d9c3a14c55807a13b462a81e098db43ac381878c98c306ac89c4c5d81ea02da62ac351069e1d2c3a485bd102e04748e985f2981713bc020828297e70c6450c47278e4e31625efc6db06c12ef61928a4c95e70ff4048847507c91c9e0a28c0a827f0d441a9813f177a2f7c3938c830bba09cc564c01500421962393c13f177a2bcc5ef8ac904ea31845f98c0b06a20d4c139801501f6008401f8727182b1e841c14727807e1c9c08e816701712fce2f38c730b8e09d41b584cf0982476c6298bf318fa305462e85f3104e1f34218846b208a31b42a78c5498bb19dc8fe4c5584b607243a0850b18f216dc2bd4bf397e6305662a8c0a97e7302c26785e718e6171c13a8bf3105a17cc33b8c1497e7171c5f94c1586a20d3c33d91e518b92b262f3835106a609ac136801501f600842ee833d159130161dc854497e71f543d18431202a11ac1f6904518d92b266418c7318c2302c01f85c318ba0a6c5f98ac923fa31f25f9c6770be620b405c85bd02ce404a5dec35106a62ef4135826d002a13047ee4ac9807e0d441a7829b0cf640645648ad9105a0c5c90f4bbd977a2bcc2f38275054630145f98cc31842334465e803f216e40625f9cc05054609d45de8af30bce096c0e48c1517e633fc67491b506e2171c80c8c95104e152c3a0850b041a341260ac27504b607241b5814518762f6461385c7236a19ec60a85f30a96209c3a0820d0a163102623c67b153d30165f78c4d19c605041058bd2977b2fbc5de8c0723ee350a5f7c35106a61774153826c977b2bcc2f383510d6e1b141a785e9177a2fbc6238c051a6600fc08085c719ba0a548de82a319e208343288d2b1a7546f61a8835304da130483a4befa3ee2fbc5f4509d9fbe07c25f7c351069e2fbc151869d067d2fbe0c9819b17de05f42f483510d6e1b141a7820d1802194432290a29a57191484e85f1216604725decc2b1986082c8de4af3827e2bcc26f84eb1a0a08346304af3827e0d441a98af309c234ac2ee826d054e2ef46054d2b9906083469f4bbd86a20d4c2ee826d054e051462c4af384aa31848e382a71a1504fe09f84ef03bf330c0a28c2a827f077c5de8041027e2bcc5ec923b177a077c09f8af317b2179c9158bfc95e72bcc695522b808248aa91dd23b2351490e00a802101692bce0208af3053a46a2920c04300fa48fe00d80b495e70104579923b03c21d2c2de811d02ce02da8fdc04323f548f600a8021016548ee1a8835304ea0a4413685dd19c548de81390210ae534ae6208c210b8a309c145821123ea2e8a68dc5dd054a09b22e2c17b016d04fe09f80f517b104fe91a8bbd0082077c14881e10e961d242de8817028248dc09f8041052207843a581410b7a1712579c0fb1a351716148804101e2179c1a88353178a2f4c08085dd023a09cc0b38d2a827f179c1a88353069e03c45e285c7202617c42f9813f05ce0bbc2e2831f15e548e634e857e8b8b09541a88353069e0b9c1778af3029e05bc396877f05f2461c2e285f2a46f05046008211173948d607a8be8a4570a749154cd789e2335a5dec1df1a0a2fcc6158bbd239d48ae0f085c7020248a63a187490f9a205c912c42f08ca17c25deccc3028203c45de50198b8e40628fec4c1099e15fa8edc35106aa48da8ddc56d203d327e2df854485c319142f841dfa44a327c5ec804106d6096c28591bb1746014c41a879b0f4a1e747ef874d0df207cc0ef908d05c230828ddc04104b6142c1c1879d0df248ac2964c9fa44a010464f91ba9a6f005400e91da9a57005401080f50165327e912804104b6142c2f3835106a60d5413a829d04d609b407d80210b86133c2ee822d180e327c69b828306d6096c0e487430f9a1d04218854b0a9e11ac6a191fd1a55489612a922504ea471c14e8c2aa44b076c5f98355069e1d1437c9225177a48d42cf9228a46b096c917c50b0a5948ae2cf8355069e48a60788252a44b01bc29381d7240f096c8ffc1e9042546ae3a681daa06740cc2b951a786aa0d3c12951998c9214ba88cc4e900660a0a826c5090a5930463ad87172385096e608820704b5347e57a82e7164d346e080835106a6179c13985dd1a6d315607f810118aa179c6394d178526078267ac03507061c2c03a4cd78b6a151212dcc1103fe096a658c7a70f360e0a051c0a30de9))) (q (q (ReplayFast.packedGroup 6 0x14a42cf841b084203dc1e34429988a1ad43618441189e193c321843b16d2111c61f43d79872311461a864107ae30bc2148c4b09f20ed425384a924420eb2214c4a9094e42bc60991d1174e014c017843b187e0724042836f245213742a484290e860a0c8658c0e88531bd421487408a9b48a42208c4f0b8e190c48d43d7988a30e41f7803b09c2190491490270f3a1be41eb86770a9a312c34b8fe5189d15363cf88130f363fcc3d18c3507de138425484a7215e304c0e4836f24521524615856f0e7a197c88443d787ae12942518195033a027c0be849687af30e41f7803b188a1384813879d0df21e6c7f987a3186a190425484a7215e304c0e4808506de48a45cc84990a9a1cf41eb865f0a5e14b436b858516a5442625484a7186a42bc6099229173212642d085a316a71e7437c879b1fbe14bc30c88010f920fec06580cd03e115361f7803b188a138481387a50e32190404284a3094a15242a683cf092e0c4c25184a902ce029c5af910916c91906042809f188a128c0ca819d094a19040b3817d06262d4c61784e100760fbc24a902716d62dbc3cd87a51fe61c641ec80a70a921534884c1b721292d4e62286b50946129c36184a516a5190662286b50946129c36184a50c8230bc5a9c441189e193c3218b9108c62e22320cc45010a128c25284e100760fbc813879b1fe60f642a48c4b0c82313c34b84968c830fbc62284a9094e30d48578c1324522e6435a84990d8612942f486410c86193c5d383bb16a5190626f8053005e0214813879b0f3a3f7c7f986f903e607c41ec83d50a5e14b430f80cd0b0e1534320910907f548a625384a90a16142460990af1869454e321864919cd2dee8a983f896d3129c25284a917122dec1e58b68a44b08e40fe521f89fe0aa47ee4cdb85ea41da022c4ff00893116622814519b501160228fdca3ef470c8a38384a3cb12942549052a0271e9c3e6842f085a12dc1e583968737015c288839a9ba7171c6e99012a3bb119c5bd41118946129c088505d80c241728e9c3ed06f9474625384a900c20edc1d6519987de409a89cc3c123a9449e25384a509520f941f18021099e10e287bc4a50952026c2b083eaa1cf177413850cb809a14041da838ca18b031c06586f4a16713fc83a509b85fa0cfa830c4a7094a2e826e9d0b30be5367e16b82d904ca366e0fc84d89b0b03348934d77835a35dc2564d838fb61e726bfcd6b06c135e636e90691aef43142d54d6d8dbe0d6a6b5d0cb0f25357e88586809913205c4044aed88ca2bb25d0c37920a926be25284a9133f15541f1490d80c20eb23eac0a503521b4419290f722711eee25983828e4b139c91b46fb80d6439a2c4c3312135141637486568727418412f412ba27e14b2083c4e1233101660958047009a357c90f8059248e01340238d5f0202171c1c48013002216246c481070faa1eec218842f08d611141f48d851856111c1fb91f6820f013402385891b1213946af81010b8e0e24016801300220dc441685f10be6186c6c387251b0a0e4c2178107088e145c6c1439387e2152404287d10dfa1edc61583f7121a1bec39e850507264792392c1010b8e0f9c1f4846b090610c43eb872b2026119c5a3856d014a2d54209899e8b7b26bc4d445898b7a20b402680471abe04042e3802d0b1235fc8e987250f9a10bc08384471b06145c6c3861b89be47722dec04d008e357c1c5802d0b7a474c91c8d7e825704ac90f84ed0c360a740e385c724521faa3fdc7d508ca10ba310c05703e1186e90f84ed0b8e011c0168d6505264742095c0470202487c09582931ac9162634e838b0afd04ae2e384ed005a011c08081e109da1d2440b861a80b3487c2e38047009a00b400a8547099e016408481011ac6357c276812b0e861d247f688170b12186e2f886471ac9162613a829904e2359c17982fd21123582095c4ed0505016690f80590b8e0e24023804d005a00440958d5f1ada071c27680852456131c2a383710f9a1d0437a842f088a0e546b5412b8256487a0f6c5bb0af904ae0f6812b09da0a742e387d7105e48920f6c02d025613b414e8c888257013402381451af9041e1c48047009a0044922842e80b3011c02680591afa013402380c9828a357a02cc0c904aa0054016804d008e48ec2b085550a8e171c1b881c709da01640f08101020e1d0c3a48ba5174235cc6b08fed0e82205c4229063211217cc2f885890cba1b3c30d88030f020be2064c0470ff6016408481011ac501662768011002a00b40268047071248ec2e385550ac207843a488170be217cc36781c70a8e0dc43a187410f9a131c218842f093a111432d83b11aee01642238d9a80b318840e3808320c61bd41a68589025603240f6839500b21ab26bbcd9f1ba6020c1ca86f48ff7004400a802d009a011c1c4923b0ac2155426385470b8e0dc46af8d891af235ec08084e50396020c3fd821b045e491421787d70dfa1db400784bb04ba07b415a81fd1aed4916222844724891fee263854706e21d6c3ac87d50dfe1fec2178445072a491291dd23b24920a1c1448d5ea493358c14e8d7aa47709d4267827105e648ec6af9247852a35f2922c3b11b0548ee2b08555053a13b46b98d6123823fb4915c7430505487e0238d75028a36fa80ec7172039483e28b83ae845709c4267822aa013402481651fda026) (ReplayFast.packedGroup 6 0x5b632d81510d0243bc0b652ad85de0bb450c50b7820242da955c32513894aa617e8226a54f17ac34352a5814a26ea951c021003a0372950c13705b54a7e54b82e7146d4a7635986c10ca142ae85584aca53701548d98b9300e9492e194827305612d663a8862096ab2d645aa4b0d85de0b8c5865245824a492a82cc6e120b139969228e64964f119c5935299870e184c2814a1585d20b8c50a4e259f9e38ac71183ed1c494a5e33c87fca52b198c3fe529385de280a948c511073d4a3e1f68384a51b04dc16c52798082388a84ed09d0e8546fe00e807c9fb346fc3a340e59fb20392310c5110c412a3693c8a8ca5173f1c72a83ef1f7120c60d5832510614a263f1878ea46300e480e9230a50f00e480e8002a50b0bf41585283807a0a0a940c29d220d1cbe369872ea27f423489f837c971b2e542318b8c9e0b05ec1a249899e0a0b9c17689889e0b265c16f8a28958b3c1451482e715893c1617682df161939967828e6505123b6a93fc04700f93c267808e0907de3c2293ec0530e151d3e3a7852c96b3119c5ac527b8c3e0494811527988ce11945444a8d952e118c546527787da0e023a8c7510f5e40e293ac3f107f149860099260a4e729b41778a4ea4e31acc36086090a721942937ca2b0ada2872936c56d14bd49ae24a80b6a4d3425c03a40af89221082055c10d0871000e057800301551c2e01a870a877b0ef4030920e8e1701d438583808b4b1fc440e85a4a4cf499c19183151499499e51f831d14bd38be71983ed1c5d49969328efb07e237fa932c3f307da380a71cc3ef1c71498e04780b4a4c3006c03e40b9861e45c40b080b8a4bf01841d7412b8256409a92ec0ff0b9d496e04b8228a28313848a0500980724022170c4df05c1406614d9018a1f306d487c472f863a1cba8e9c4e723a549262899248a22b06dc88a525980720a0a910c03d24411a6627b8698a33300ec8cc521189c242ea083c50b020d476619b91d8a2570d349085101819a44aa0aac1552201495e01991b48e4f01043935187863e461a875c1ab21d520ee338883a906f0dac41b483586d620d240fc1cb103d1fae0e387eaa4ab0cfc1a2815b0621494e2708380a20f13bc883421b8106152c10d525189d60e0a927c47507d1455e31a9156a49b144c28a86ca878713d41e1524b8c3e0b1a1d6c069075949262a884f109b1491e28d83ae80cb01940d241f18a1607c2922d245050e0a1475c52459d0a0a747ab523b8bc209c291cc59309b120f6370883ca46f03142c283faa4531b8c32751d18cd20984198830d032e0b4a8aac1bd06cd446e3058654a1ef16146bc4bc982a22f226e9c1b7222d2f260d6816e972f06ac88d4b4f807a0a746e945cf8b920972294c4410a51172e22391a08a53149c2a691d1040a10f460b838f0a4e0f1c87b84e1007e0e0c3ce86f90f361f343d384a3094e050c5e4844702022d3c0d98c390932119c0a184630a522f245cb8397085e161436e85cb0b9e1ff48aa50f7a1ee051466352238bba185285bc03d216d488614881e0a3a3149c8e2c54d028a322a000c001070546368c6842ea3531ebc3a54c178a4e305c2a6473f8e7e20328a5c03d23511a6634c8578921b0eec48650358086023c81a50f78a4e1532625c603068930e6293854d0a16142460bc145094e12a466590af19152f760478228921b129c254890c97271c443d84aed8946129c35ec46715d915360888bdd0a9a312c25184a90b761af25c1c4f920052dc612580b48a9b04445ee8b83033a303c0e38b9316e2313c2a68c452452138c1b787f90df204445ee80f5188a067460784e32452128c25484210c86167c2944b938a92152c61c90f7182d2dc60ce8c0f02222f746228b71088230ba5b8cb711707479461c4b718082138c1f690270f4a1cfe3a691b4833b31148e8819d16e2312c2208c2f09c210f461f84ff2452012425284a920a630e42a483ed1fba0dc413a82a7183a30940e685d302121cfc39e876d0f4609741c082b7174e08046094b71888230bc270843d187e0dc427f9229238a1a5c153857d0afe30742cf8547039a174c8a5852c8d7b03d4210454d894e12942e385c9187e2e8460e419d988a474435a86c30ca2313c612864509be012425184a7094a12a48298c3906de067462585490d7a05ec05c808f182e072c2a68c2f07da2dc22a6c43b0a9a30fa35ecc4b189e1af435a84a5095230a434f867b17062e4c1e58b76833b313c612864509be48a402491c504ea06740bd82af20c230fc2e384950afa167c644c5f1191214aa0cec6bd0d6a128c0ca819d094a125c05c869d011e30a41b3830f214547460888bdca21315243a050cb8f4e40e282ac1cb09ba488a424c0f5200110a6128857c822304444d78c4b0222311442490f7182e152c0e5922909ba0ddc214843b187e0dc42a64429894e1294617844306d620dc82a879b08523072424c111188a312c87b8c170a96020c26e8441185e00ec1f9884896d3159c2944849909219dc5b450b9a27e42327f2c5c70be12e6689f838296d3128c252849702ce409c8a380ac96a706a485c491b89c20e0a320c20b18c90f5e07b841c822330e408883d6885307343a085d30b9230fc21e8c4e822310a46178c4507de0e3c32086390c86313c21e8c3f088e0442320cc2f0076311427090270f3a1be491484a30952)) (q (ReplayFast.packedGroup 6 0xf4a8f6c4a1093e47b21eac08507a94d6601f837f214e4d5e24e849f020210b29aac0550731021e7f68087043a054c37a53538ba609729a8c6490a650f662a483d8a69f00bc03a4c678a161e6c6338fdf22c54d3602685011fb94c960669324a0b306e482c534b86a618ac3654d2b813634aa035c06b2695018e03181fca697148c1d7519f8bd629b25acc44716b1178e276919e8bbf178c2ef86caa22713e41c64fd38d9e19748898fd30d01175e2ec85d70d95430606690c0a69313c42a253478c4e189426c50d5836a43529a2c53d0a09435686a80eaa6870cd48aa43df87be101a9a0c2a921654cfe1979170a3ef0fcc8fb533d8a3e1b2a99dd24d0a894ce60e88242a66f42441215335836a0d7a3afc5870b521d7c11b53258b1644a49928236a6674354074533194364cbe527832314dd2fce45788b30055285e50b8bf314554cb619186d51abe0d72995c55d07c54ca63019228a64f361489493258f921d92991c529188943ce36f90f306b535de36e8d76830b06141fc49e7820203fc7a549df93be279a5a7c4ed169d40662729018a62716bc989530f89de4c3a307c5650c1d2c863348b2092d306bc4b452e7854e4b9a364c5ad0d9109963178264a57b18ac95e524585ce4912958c62d256143f62c590fca64300d4928531f89d24962946c6352519112e24e844a96f712845bd47fb82021fea3b4c1250ed14c7630882b2a48f100c923531b8d3a1a5c159447988f2059298cc55907c54c5e0309246a33b076c8ce85f4a197432c3cd4b35966a2cea863c6dd218d432686493008b4b1b742d284aca62b293c41e8a68a5ff146c201859c9b3f367c52c50d7a1ae432686492fea5674acc52d531389f24b0a820c05720814c46277804122093f2e2718fcaa61f139c2708f0ca61b138c27484ef1f714c2e2e485f2a5d7171c2f952db88ce2d2281bc053006640dc0f04fe9807e3fa2307c4e71f79140e0f2860f0a0543660d892ea93f71acc360930313f535ae36f8d6b21b12c9e0e781e300552be61738af896430cc418749db85de276a4fdcb2713f60cec1988313049a2c8452c8b9788ce2972590c251049a12243608b210f2620743ca878b0e661e342c190d3172d4a562338a7a972f0d1c4e28a950dbe2e5c54b85a71522291c31e849d25292e5e53b8a91148e198c5cb83f1100d27ee4fd92daa61306c41779300a5d706cc9755307862e290a593c417164d4ace95989c6964f094412689fb0d761acc360848f0c22125434f8313164e06c459087950fe6315453452db8d761acc96d4b2183622c8436d835e921723b4485490591ee24fc495890512a2187c40153018dbe0d8259ac46516692d561f785e589de1792476c2ef11d927ee12382510aa215ec974840d082249c44fd824d164f2d545938b3a96ab119c59249fb892a27ec1288247049a15442bd92710aca4c0417781b10aa215942c1857b25d2103498086db06c21e4c40e85a916a94c060d885830d824c045904d9f9b3e2712982c1431d214c0e3028652a5c3432486b52b3862e29226cfc317148d366e9638d9e972b4b1c09b928d2566366a590c1b116422d4497090a321a2435c5ca53018f2a1e4c3f9881d18aa2e5497fc6df0b512c861b086df15352c7e2338a6893f7094412385510af6104497449df93f60c6419289de93f72c7c18b89fa93fb196c0a8847093b70b8c4ed484fa2be213c88949e193fa0c6419289e093fb27f418b8b20a5fb15641ff83e2a09f06dc052904ea5bf015c0f94f6b9ece3dc41f68f6a92d306c40d3896890233a4479c82851dcd15c64088570a2b3456425640e581ca12b2948c26125be0c324cdc0572521265e021807c932b265c17782e71329265e4cd82e3132d0ea61d4806ca4731b0491c85969567118c5594ab188ce119455852fb802e008c05951f9874601b25c6c01123f12cf689181da9217242c17188fc96233e4c71483f31ef5279e4f38b11063e2cf24eec31913b92e2e5c6846708ca2e2a97cc3ef1d6942562b69094a5ef39ac1448ee2a5eb17741374b0d850e3a32067c0cf00d92bfe5868afea5e7455c5ab52f189ea4b12974c4bd25d14bbe00f801b002207dc7eb806ca5db3dcc74882891e711dbe3b7878ea5d7069c4f346c989e24b12363c6c90d761b1c359924d258a4ba625f859ca5cf1774394408d811a022c0d252e58022004c06e4097812e0692971c0111fb94b86130858925bf065c16b42db823e0b6a96ec55b044d4006024900091db0b9c47652db8c221a7a96cc2e710bd28be16f8a2ea5af1acc36092009413030c50452d58992133c2ce4803894205543318802a5a70ba451452d1829e44aa967d2cf13660c5c50b52cf86420c544db52cd8c2a019a92dc30b24b60c32965c78705f14b260ad832f04c20c32963c1d103aa0b5241cc6230cba0c7c41c868090071f8c401514da30e0c7c0a7914ca58b144c2a252c38aa215ea91cc3a12561165e2cb9238a5831acc3608fa98a86193a133c26706193e7e4e3832515391e463c88771053d38e67d48e391f3d28f61718a3ca57f0c9c4dc426583ea099295ec1f52519099613282d4a5771acc36085fb0ca14ae652782e31461472e1bc837508ad2d465a891caa56f1acc36092b58a86195a466c8cb119a1362463c8c3118e1362959c26505ad4ac621a8456a55f0554877c7c52201) (ReplayFast.packedGroup 6 0x3d2c1b88053005e020c0e484dd195232b47a3815f23664a6c11887b10f4e038c2908705001e20148e08cab02a61c1c653440181460fcc1f88f4901ee10041f28483083910061f980a307e23d241f384011e2e12ec79780830a1607241fb83fd1e8e015c2868475249e133c74180370a8a1d0c21e8f510fd6082c76c454586da1e9c37a839f01f6111421c450d81460fcc2008f1707e23d241fe8f4700ae0db41fb83e709763cbc041850b03923d2c1058ed900724c7c3a187a70dea4154213839e897715848f8924f1e8e08a47a5822f16b1100605183f307e23d240358f4703d20f9c0ff82051db2368c98f874b0f5e14241b684dd07e6028c1f88f49005e015466191b307ee4c947ff83e51e5e11d40e580830eba3d2c21386fe80d70ff403542298136158411443e787e6028c7a68e830422050c6d1439d812a10041f24395a63e3b621c5c4c909821512081c47b2655028e051839d072a0f9c026838b18323974220843b1d1e3a242e3810287cf3a2c1e18d62872b0e2c0518394873b0efc1c580a31d160e5626e843b1d1200342208e8e8207111c02a8039038e0fc498f87430e961e9c3e68cf10e1e0e741cc842f00ea1434081814701c22dea006c4470a120db432185c70ad20034004839d0f5a1e9c3d48817100a1fe45b485ec8717028c1f8838b076a3a121c5ce871d0a045660d83fd071a0044009921b075d028e1f881150026028c1c58395071a13d47aa8c1b1eb50e561df83b51ea90e2e051838b07820ed40a18da487170fc408a801301460e5401b804d071a13f425d8c1b07163b6c732864307cd12ee01b8c731db90f9e2e385e2872b0e541c6843b1ea6306c7ac439588760ed47a940a388760f9c0518395009a12ec3fa83c1028636a23fac1010ad3171c28484e5088e190c21787cf0f9a1be441390448977050c1df83c11b550e561f384e508760db408a83f11dbe3b7408085c7088e050c04d842f1af63b3c37e83c30396152c25d85091dc1028e1f3843b06da045400981c7053a1fac3a187490e8a1f3440b86f90fea200c08085c7014615a41ca842e90073f847af47f589ca350a2b4c4e50b8e15a497543e78876110408a83f11eba32dc7b0809b0202111c0a18f311b5e0f0c89c8f6309b614042848ee507ce4c7c826852f0e86168c2d0863d1fda1e9c3e691c1072e200c21643e78a120fc44028fed0f4e086c81c9325072d0e2e2208f56822b050c08a84bf087611042a383f1227236a46d38daf06e2040402c856109ca171c1c68ff71b2e0efc6d281cb1b56111c284918c822b04541c59139028610ec6d4438780aa111c1c3438b820204541f884410716050c89c83bf076a36bc6d38dab1b4a171c1f38509088e0fdc9de842e8717110408a838d028601621c3d379085904561b983f1098a13f427a838b070e045401580510fea3d747b193c107d20f9c60d8f6108d60fdc7ab8101088e32523fac3730716131408a802b00a214041f89009270a1fac3a187a708760e1c27a8f591ebe0f9c60d83f70fea3d4a9c2d3bf1dbd40261b9838b098a04540158051070e13d427e850107e210940518edd07d20f9c60d846b07ee4e12051c10106e200dc0e3829d0fd640240518742822b0e1c27a84fd0a02136c25e803707e210ec08a8f591dba3d6c639cf5d0b8e190c14e85e2822b007407d83e907ce11ac08a83f702620ec49c293c31ec23d8c7ab8509088e31ca9c2cee11db63b7c9c28509088e4ef69de87cea7870a743f587430e921d143e688170df210c47af8f531a87190c2848d42a783493c7ae53bfa49e3b729dec7a9072d350e6a185f48e0f04943839244a23b06a4052911c9feb161c7fa906ea54f0c9c95353bb85c643229dcc14f063e05ba8dcc69d23714ede13a90b283df1d9c0e485c901fe1d0437a81ef0b9d4ed612b8f38a25b129c89651fd8bc209ca8ddc6d12375452e1ab8a29157246520c0c2ff04e503b6080914b052e12d48fe40e781ce060407653b3832e0c32630c6d502a231828a7c0c5229e48da133c66d04cd4ec602984e119e94ebe3769154812f08940498096a75b181432a53ab8c56195a9d4c2ef25a54d4e0849352a74f15541f453a595ee0b7c56651478a6a14e426c40a7a28e029a9d1c4cd098a15129d0c4ef09c63dea9cfd17915354e7626884c30aed4e6e26384bf0a894ce60e99338853f17ac14f53998a7e14129cbc26305a54e560ac817c809b0134280838ca7270ff41de5391806e05ac056538f89d240cc98f538d8a9615d212ec50b056e14bc4028fdf0ece07cc004825ca717072c04186f4a0830724820538984ea4d329c3c44723654e1672e8ee5201a3b7a218c5c70861057e7a38b591e9504560af8114a247138c92b9123194d427684e8282a707030c89953818c52115a9bfc62b0b7e195a303c6070bf213629b0c04326c14df6153830c86bf210c3cb835ea6f7066424050fb82c643ea335c66b0cde13625b5c43316d54de690a8398a6cb13ac9b253778e9a4c7a9bac46926e74d7c9b1537188662d729b7c03b07aa1ecc813536d89421274044854f07b52a2624f849b15114dae14a82e0a6d3122c1f451db893e126c8ed5367812202d2909c29d24250f56250849d07a9429e8538382a6cb0e0c85393638b8e127424f842aa6c30244015535f8f9a1f629aec7dd0f594d6e250849d0a92)))) (q (q (q (ReplayFast.packedGroup 6 0x65c0c7819f0902101c855885f058e1dec3b9878d0eea25544a1817f112e069c0a8912b11be365c4188965091e24cc4ae83cb11e505fe6a1837506f211640cf837723961b042038943032e1ae424089550c2e047c42f82c70ee61e343bd87c90f161fcc3c0895d091e259449991010cb60f2c46f84731b2e05fc36a83608f0306cc24a911712c91dd623385b10eea472c30b837506f2117c6a186b108b2063c855811f10be0b1c3b9878d0ef6067c1bb86c1080e065c35c848112a224fc0be8891034e0544470912b11b91dd68e5861706ea0de422f8d430d6211640c790ab023e217c16387770696067c1bb86c1080e065c35c8481091e1dd4248888f1116226424e865b0d9e220c3ff84150b0a22523bcc49111111dd68e586b106ea0de422c818f0c2e117c6a190ab023e217c16387730f1a1dec0cb83770d7212040cf86c10eea0dd41bb8407124e24840d3815111c244ac46a4775a3961ac41ba837908b2063c30b845f1a8642ac08f885f058e1dcc3c687790ec61dd43c0877b0f921e2c3bb834b033e1b040cb86b906ea0ddc20383790902069c47088d111de1b3c8c388f1127a44f448048f1893a440432d89110ffe10542c3894091df2514880895691c32f7c6cb48d191c2235c46d888187962b5a42fc37506f2350c22f88fd08ce23bc47b8415082e124424788fb10be220447888ff0faa44d46cb88d091e71fcc3c58ee0914b135426184d10996119c46345b186e60de445282750b62350c7f084d509860dcc1bc8615088522ce31586529087196c36a86808f23210c3cb88308e0f251c4a7865b265916c6452827509aa130c26884cb214a17a434d86150b62118c3838491118d1c1e23187071e961e441ba83791d12111c742479186ee051408d8e17231a3cf2383c275214a1354261869b0c2a17a4014837706f209bc13890fb06021e4408d888f1132224432d84a30dd64cb4383934a8f230de41bb84d504ea00a413890fb214a130c34d861504de18ac2f483130f2222444a8895f122e069c0b693450da225623c8c275214a1354261869b0c2a00a4137862b0bd21bac32b87910a8624723c8c6eb09aa09d4014826f04e20c04251934b06261c1c1ae82e90f211c1e37584d10996365c9bf859d081222ca2d8c8a504ea0c4c26a802906ee0de4479826f04e20d4c315870721f60c044a789470cb64cb445686ed27560cac446811b034e05b436886d31296252425185b091e722941b988f31db23cec1488e8291e7229418988f3111a124424589491246251c0d98495129e244c70b8de9052237e2489c3f322f523ce08d8e7f05d20b7c45688f312261bb42a193aaa31b0fbc4444f4b86e60dd41bc8f4b088e3d1a452d0a5114a0a941b9918d1d06051479d518da31a46b472e518da35a459e0a28ed4a29318ac16a511f8f364662877c15b061142e60e38039010a447a417d1ab105d42ae1b3890aa0db14f488d506b8a920fb42b9504584c20b5416986b92765402615484429fef319c9294fe18d36110a7afc48f1eb712441a24f598c564e6200cc4c300323f727aac4e724ed3d4e2c385851e9b235465189208703139c2b9902107013cbe35c86af0ca53c2637193029e07144496f4025804a006432c4f018ca23bee35c869e9dc3201c35090da9dbf06dc0744449889211c276ec1b722ce12b276dc587218d11364008449089a401c2384ecf879643bc56b4e658e3e38fe3f884ac9c0716148634dab88ce118c4a18d43127536a60c683669b4f369c4ae86dd12c1369e36b86d912b136960de83392131365e12288ac9af709841564d438c52472a693c31f0d05328e2cd8ca299e30314654c1b720d5328e1ba837701b6101a3a9c0db0ea532562b690c698e74a141594c19a4ca3c22608cf031efe0a4475b4b698d261a343654b59880a4b92401c1ad21551fe669d83f318011fd61f983ef1a4d1ec63d88e0300763bea3d8c039008238fa2c8c591262d154e2a885530d951d76277922c8e0f18ac8c54705a52a29da300c4bf1945100609884008bef024c04a85628b4f1b0435986568ad34c349878f0109ba3bfa2b0c5f70c0213622a2c6ed27551436098845a8977147c31483b288f720dc01d9148884f0214054412b89c2142c095441d9de2190c77a44018c52116a1f3d06d0b4d09762e4827d04b90eb631a92a0872b42e4929415398224702051c2a7203501ae1f980a3097601ac1f980a307760f147a38f4d0a120e5426e850c813701541b887a70dea109c8d9406b87e6028c1f88f4907ce13742a2806b0962026c7a380f9083a108c1fb859f0ac2368c66187a7100a14b20a3d2a512e9026e25883fd01f21072035c0a307e60fc47a48401012a026400d81df195e06940358f4707fa491c1d683af08aa131c1f1847b0d9612bc2e0841a80d7028c1f9806b1e2e15846d183f11e92100404c809503be32bc0d2811f01363cbc1f38ca9071e051c3218f51087a3d2c2238152828f0db4029802f0a96072c26e8ca7028e20147f687a7010e086c661823104662dea035c0a307e60f9c2b08da307e23d240358f4703fe3b6479d8649224515861f380a307e60fc47a48f3b0c92151426e852f072b20343a6820b07290eb61fe83ac8a8b142c2848f1700d63d1a286c52f0c923cea200c0a307e6100425dcda302923cea0afc41d04a2106a0a9c3f30146) (ReplayFast.packedGroup 6 0x67c24090ab080e119c6d5895506e609bc514830d120e095c0bf82c7112e1dec065878b02a90dce8e586b906ee0de41ba8459032e120406381ab031e12ac1b9817d092e1844221424b8836108c068c0d1080d05be2a18654818f132c0d580c70906123c248800f09aa0ddc0b790a50e52350c446894f1246251c47388910fc6046c49d83cb1d4905be1b98379088606ac063848f001e130c268837306ea0ddc1bc85e90c164b9c838816f129e259449c845f11da389448e84150aed05be0d59071115a031c241848f0922130c268837306ea0ddc1bc86d502de117c8e5845912161ae40cb830d049638942b2857708961e44383424b819622220b7c88d02de25320d5c00f06e60de48048018801f06ac007824b098613442bd800f035616ec125444b8cfa197432d890088931b7c2d544198dba161423741ab835623c400741ab801e06ac20a848f273a092c256848f001e06ac20a939d049624e420b8865125e3d4c3688483124e196c20c849f092222240d481510896113220cc0c501863d32125c37306ea0de420c824b0b4a0fc42d88e4088330dd41bc844910d60fbc72984471c9506ae487800f035610642478483273a21842088915123a24642c489108b63111c71e45a586e60dd41bb837911a1092e1f983ed049511261b9837506f23edc2238fb08833106443041ab801e23640d5848f12222474651840f11a644d448c41ab8906003c0d580a504960f2c48a40c7818e105448784830832103c48a81ab122221841e580a50495031e063848f09064e744878915123a24640d5856d10d60f2c4888ca30822234c89a8860818f105c20481270922123c241939d018e24e4444892f10ca069c49389210da2196c0a88f53018a1124256c347069a365c46a40c7818e222c4a084ad1289031e063886f10e621e42c4c3cb0ada21aa063c0c7079621ac12580a5112a15b444c424b86ea0ddc1bc8e47088e3932063c88f12ae1dcc4a9400f917a350c00780cb0ef2031a065c37523960ddc1bc8459032e1ae424081670196092c24b446f8eea20021b4c5850b49092e42f81a706ea472c360837706f211640cf8407032e1ae4240834b1a8624cc4938921127212740a886cf0cb6243c20a8417125e21947a980c524f5032e2478d43018f24ac2338932801f0dd445e91cb0d820ddc1bc8459033e101c0cb86b90902217c1a5811f1a86117c2d8836906e6031c0658da70e72059c0d38497049625744aa894321b60f2c3f687b10fc2003a125c1a706ee0de4240825506d20dcc2338951127e25640a883cb0b0a1ec400789050fd20c342c487350626458447440cb818e22f4065848f23960dd41bc84590d820ddc0cf8407032e1ae4240885f0696185c0d584170922223c44588951132215c24e83cb0da2161432d80c510021f2487440cb891e22f42d880c723960dd41bc8459032e0ddc35c8481023e217c6a1845f0496032c4ab846f12a6105c4378773a26a1f546cb88da84970dd48e586c106ee0de422c819f080e25044a2824b082e12b643491350faa365c46b40cb834e0d2c1b4837306ee0f2c06587b1082e003c3f287e90f8e1e5c89484ad05ce238446944ad92ca237c4b090e3064a365a063c8bd06ea0de422c80c7082a10642d8877310be0d2c08f8d4308be069c12580cb08df0dd41bc8459032e0ddc8e586b909022452065c37306ee0f2c3d880ca84970dd48e586c106ee0de422c819f080e2442065c151093a0da400787e50fd21f1c3cb87372252031442d887525b22382063c5b1117a1dcc1ba91cb0d820ddc1bc8459033e101c0cb86b90902217c1a5811f1a860da41b981a7018e25744aa894307961ec400787e50fc21f1c3f69129095a237c3708d96818f047c1b9837708ce254449f83cb0f62054424e81a706960da400787e50fd21f1c39b9129018a23741258870801f05440e6880708de1a9c08491a116f61f5c06380cb001d1dce383873984aa22941ba91cb0d820ddc1bc8459033e101c0cb86b90902350c22f895d112e25544a181b3092a1e041e589650fda1fdc3e187e10f2e44a40aa88df120e365c186832f22951c1e20a81ab8922220a0b7c32503561b6c23382ef129220c424187950f1e248c4a387330f1620ac0a8816f15ae0fc48ae45b18b621dcc39c88ef111a12444a4870708ce2532383c49506e60de422188e511ce122c2f48707275e22b2478c463125523be39c88d908c6132a472c60b214921ae1ba837706f221aa46cc37506ee0de4248848f090622244478899110610542048895273a222c2b683cb10d73f142238fc08e731ce4232877311791dd63f990da8e731dcc2d883770eea1ce424784831246253c4a387e3112224ec1e590e31c66252c052841910d522466518411081e2364435913512951f8e19288908e731ce43ba85b1091e1f8c448d07111591f8e1928321127224744778417014a21e239cc5b111221ce43f183ef1266429430588e502360dd41bc8ea3088e3a9a477c37306f223bc2238e05235a3902477c37306ea38f48d68e0091a33ecc2238fac8fc70dcc1ba83791f3a111c7cc473986ea0de471884471c69112624e818b0e7220043f184488eeb1dcc3ba84cb89aa130c26884cb118d22461ba837706f23e842238fa48eeb118c45e47738b620dd41bb837908be472c22c8d430c2e1ac435c86c1023e)) (q (ReplayFast.packedGroup 6 0x3ac074805310a60b02433c5770186161c0db8c950d0e1d9411b906f0ace15ac36e849b219a48dc1b7805710ce0b0488a48678aee21860618ca885831e1c0d683130aee0d340e2802f02a6470c32e87131002021c287418591860614248887c830b21640c288a9029e0b040d48577018606b418990ec90ab123c48147f3891e230a299c125024e14ca0c2c57706ea1fcc2cf81ad045e061446747f386ea15dc42c875fa26a22d20b1c8a902c622fa1bac375049e23221bac375118606b4189875e8f6b44a487e8d852182479c3da87a908c640e2343c7f31ba50dd6464848f0922093c1ba81ad0682058c42a43758922219c12781ad0682058c2bb80c3069a131426988bf10fa233c45c88ab093a196c0a881a921d6162c36a83750f1a047c3fe86170d0e21844534867835a093c1a248558aee218c42a886710ee3b3c436406580d20192439c6dd21b519fe052902885d71b442f582eb0cfe442c6b6483181b200aa417c15121424a244184751811e44bc5b891bc8c5b115c8ab862d04dd0b862768293105e0b82209c091009602d427c8555082615ea014c585005114ce3a88f028a6314cc25985308a37146c99e4561840e090a007c00f0ac121c600791468c0f003c303486f801e4d82335c00f0cd521ae007939482b3003c0ac4869801e4d1a432c00f21fd21860078d9a90bf003c5ca485b801e2c9a42bc00f2471208e00792ee8b2f003c2cb4807801e49223d8c00f21151e06007905e8ccb003c3324773801e3f5a2c0c00f0b0100ae007802a89b3003c26c467d8b0a15b4368865b0052210433e46bd8d7a28a23b4c337119d14f629e86290a09169636a85a48893161c224468587de4dba1d6c4e31a2d06060878180861300e43f3412f825e4e5a08ac3b50229035e007822f0aee035a17bc34b24f507360e6876885b703648fc42c39e9e01ac70d41ad835a125418442bd8c524ca20d6c1ad091e0c22156c9090faa23aa0d6c8c3035a07540e9830921521dcc1568467119506b6461849b10fa06b40ea81d3061242a4454814f0d0a15dc1a681cf03a20af47658ed7046608c416d88c90dba0b0c453878107590b6e0ea81d3061242a445481cf1dae0bdc2bb81d11d9608c41198807114e1ec424d8577069a07540e886e121a21e543c6818b05b61ff2403c577046208cc24d834d100d0af646182bd049a1d7e86988aa875b07540e8849b0aee0d3445590d10f2a062c08f82d2857b230c43e81ad03aa074c18490a91152053c3428023002e216405882bd0ebe0eb41608e18875b15dc11988590186126c1a682f7075a229c403c2c30dc21ec612788aa875b126c2bb834d03aa07441d688bb049e22ac37090d10faa1e343d888ca8ebf005c01180b110b221f40e88e0f0583029445a42bd8aee216406188c3093606b40ea81d3061242a4454814f042e19dc11781d11192094c36e8781209e229c16082bd0ebe3c54274825721bd0af63c088a706121b742bb85870186126c0ea81d3215222a41a682c3100e0af479c480789361c0c3f69068858315dc061834d03aa07447078e19058244ca342c6850aee09341278859118623243f4d06f0eca1f8e3f990688f1f0a1c2e485e28d0b230c0ea81d3061242a434288aa8eeb15dc11782528d0b1a1486947398daa43e218ac3150fd11a1e3c690510f2a0d3406181b510660b16162818a8a1f0be428782fa861307540e7830905562282184c7391156233c184868710fa43ac3c7882b03aa073c0e880670fc617a48a48843114e22fc3f4816311511a1e34388a90e72233c18488ab03aa07443ba88a10fc61fa48a488a68fd30b749da468783aa074c8774309915607540e98687064a0c240ad887c8fc7135c0ea81cf098a09d496647d583aa07448a446878d0e22aa16dc61705b51ec630e87fc8f2f1e543e491288f2300ec8e147398e721e0445347398eea228426b81d5039e13140e980670c2a1bb41b3818d06121ce416f88108f0307540e882d505a61dee3588779831e0d9a287c2170a1d15de44e82470aed1dd60ea81cf05550ab60ea81cf05591dce45088a9063621f239cc8a1119e0c7445447358c061952383ce6b04f63b8a377c81d0e3e073c0e8858510a216ac2c4c06f0a4e084a2bbc89d0aee1624124842085870bdc16082c320450ab630582ac8d43031486a4687863222a2342c87d062e22a2339c1b52601162644e88b5049216222d8c19f04851626123848f119216242bb88591172233c06286d12302208441187c90f2e43a41e588bf02c622a42d282451155169618c93348b1315b4467457781b6166c99c444d83aa073c73f82871cbd058e0b1844c89ab07540e98331215113462ca824289971a1c350868489871ae435883291b520c32256c50b09c614ba237c6270a490d6e36a8d5f06b5118619189f488bf1444820444d83aa074c339831081cb06b405280e481db05ac076444b8dbe35fa20dc6e924010de62a1911a86ef1bac95a4375868e054463643738c560b620d5c32b22a90616196825282ff06c498041559fe2329a063c6ef268500a63e4878b079606148724025863e42b200cc32518c1003e01280c70052003c23088bc801f00a4063800f08c62532007c8e50032003a065d35f085d00a60d580c709aa00a41ba837706f2117c8e584591a86217c30b86b10d721b0408f8197031e) (ReplayFast.packedGroup 6 0x9d4612829d269a316a1dec1a30d861ad4328819519ce080c65283bd04fe1a746708677097e311425284a7174233540ce8501198e125408084df1872171c1b88b9b0946126425284a907c6333c2a483ed202a1e6c3cf87cd0e82204c218891f110a24c4494856f08da18ec20c43bd897e0ef427d850107d605ec0ca8bed198e33840d18ce7188a137c61c86c30d6a194425284a7040632945d08cd50b8e0dc425483e31c4a333c8cc85490f461cf449a85eb12610fae25284a3092d0ef60ca81a319ce09fe62d8209853a30920d1c1950406329413a81a30d86129425485dd04124c8c0f482d904de008413f877918b61a6c1de84bf09fa13dc1f58cc719c2333c1f685e4877b1ad43618657244509fe0ca8203194a177413a86c30346082499181e905b21e12104c195094a129c1018ca51742335461284a90882331c01f820d18b611c41de8ccb23061e6c3d386870412322a101c19504060a0413f83ab98b608340ce4203832a32fc3b48285051206546738c5b099231141d5820319150eae0ca843d19aa0eac3c144c9832a0a24673843d19aa0a1462d852909921e0e3af8cca899313fc293869b04ea1ad436186570c2a132482e84708ed330940cac769041a1da40ce8295032a4c8c8e282010f0506563b4819d052a311413a8195269a343c10587b517ad065636181a303d20b643b4819d04f6311435a81950cae2c041b384410d36082c9738bb1195e1ed663388348ed31ed43b493230f7e08243e58149174d1f2e3b493230f7e082423847bf98260a44628476984ea068c36181e905b21ed421e87bf052209e42a68c3f183a17741378441003a30bc3b484ef008230d465886868f7f051460747b58f6a321c14a8c0e8f6b0a441498c4e8f0b09bc00a81e68f07339c627814117ad1de63bc8783184a0a2c614478385220a5c65f477998b6303c1468c5e8eeb0adc9a94769894e12a428b83b28ebf111c343921523411c8e16f8afc8e2730e469946ef89c244fa354c53709b11a1e22390388c5b31446408c6b18ca2f8c63b8837088e432a26bc0390bc51356276828726150eae25384a90a2e0eaa239c5c70b9211cc63b43ab87720eaa261c74d181511ce8308c56842f085c4f74471828605145dc444d807a44921fcd3a9165e0bb4566435b899e13042bd42f9802248fa160c5c70b92340c8308cae855b05441e583f50f7e1f0c3f083f90d4e11ca12bc151093a03148038880842f27744f141eb89864a4416b86af0ef1074697b829d16190716154937c830f18242fd84d8830b118c8ee415582aa46ca058c62d0262116204dc64306fa1e843ce88170df2211a00fc859003e22840d68187067621f400f80b1030e061426a88a9029e06b419b8577013608bc12981ad0626135c26284d3099a103c46386e1209e22d20c3c0b1119d06160d688a10ed222aa058c09b115e102c2048859003e06b42bb88c90b0e230c0588775036e3254443833511c502c63af8576803f007c160824f0161058e29f865481630bb416f82e90559007e464835b08e2007c0d6877506ca02c40d586a908e207540e7844d05120a7476a40b1835a15dc2c3835b08e2216400f8023002e02c43438163065a1aa445481850aee07540e781c503a2085c17c88a710a621f40db8257029e3b5470b8f13030e00e427681eb0cc248ca354c1d51e86229c12b88a882c709d40d6834305e60d6c0b188a68d0f1b7436882f9119e06b4196885485f309d40d682f30fe60d0a162c29d1cfd061e2bb80c3035a0c4c1a682f90f061e1c3c287890eee1d8c41982c5030e1aa416342c5858a20922c4c6d10ada465a2b5c71323850d6e1ad84d7098a134c26687d5119911c61ad84d703aa131426981d1099a11c48a488cc88e30b7c453416386b615dc42c80c3003e06b41a6822f04a6232c46488a902c60d942c3832b065a127443e88cf03520544368865b22a222ec1bac6290ca50d6e17682c185820d6c14e844c86b70b040ea81cf1daa0a2422642c1803e07540e78f431dea0a1474f418583aa073c0e98f2d1da20a1c79b40278cb60d6a00fc1850136102c013801f0046005c5f9418584ea15dc11781ad09ae13141608615030a026c45784091192216443e88c30aee030c2c381cf03a232a42c48d76858322bc2a182c10faa134c0d686990d3611041ba88c3035a171442c85770046134c0618471125a258c8b4889326d23892238c5770186073c0e88ca907a301bc10943758aee073c0e8821300de0b7c47c885d10c223d2160c4d3035a1a642f481ad0626008c269869b0922120c22092fb07d20b04431892d110e24dc49281a902361b440b642c183aa073c60c8e2504f20a447418e8707de37a20c2c33904a5026e1ba818510b2026c0db86dd22b1026e1ba82c110b222e40c281b70aee161c86692370ad6440486385770fd20f3c1e8836f018607148348ca9222a43dc3f6802f00aa137428487e10aea40bc407865f010e026c238456b90b20dd416088b9219a06142bb86dd0b0e1f8c3b2882120de465c2d584dd0ad60fc488a456ba71a3f8c8f3456788661162160c859030a06dc1ba86dd0aee0b042c385a91042206482887c9035a0c4c8bd8c950aee1ed445c42c191720b040db86dd22be1bbc3f842c1917215dc0618587036e32543438765046e41bc2b3856b0dba126c43387cb0e46))) (q (q (ReplayFast.packedGroup 6 0x3c42251c4f30d16128a336c3110cda225245cc4f308e6185245ac091080d22b6449917e915709841a048a18d821acc32948718cda19c443842c186a209fc16088a08ed71dac8d048898d722222181c303012d22a62648578860b157c18248898ac618ba0bac175111116362c6860725ad0c161828226914f11cc39446958796018a347c68f0d29061e0c38650914b3bd476a82891cbd221677988851d3902c681d80b08e471c8c56948a18cda136244ed12d0c621362436c86d168122661d28524912f012493148958ce21362053c085014d224e0a481451ae5224684181451a8d1a5634a827e8c9f420c6a746338c9e18ca447d2f91d7922366f78df507da37c2319c2e715ed0ebe28d83ae8c5f18cc31784d89117133c1394599845e15dc2cc85950c0e4a72444d243016a04e4046455d8aba09fa443c4410ca922161428f4086070c0c0d2441988322c923dfc7bf0349219e0a488669107220c32486471f55220e7b986431edd097632284df04b921e631b84a890ef424c13882d290eb0db41b78fa090db0b9c58147f38fe638da433c1451acd0fae9828db0859b07a412d83eb059a132426c4413882632d2431c6e30d3d05c60bb817103492176025926290b33dcc14e8e9090ab13e48ea4853880e1082416c4f90af5203e14a8ef68fe7191471d47e9811a02d229fc53f0dd241fc7ac83cb03f91f8e3f18e0909ba381a3f1c4e309d239523f0c60b18951f7e00e84388f97027401547bf821604e23c2cb3305c62c223c1c43b1d31109e01c901d084d1e0656782e3157d109e01c84268ef34d7423447698fba11a239ec549271d0676303819c8e270fac13746cb888e04042e392170d0d1b0e1b6805721711ad60b0815d005519be04c83e88c9f0b8c1778b068c830f74337937b080d07ae130832903d518ee19490708c5b035c12145f1847208a22f0c3fd215d177e26f8fda8baf13ac85d456f8c16058a2a9ca6b14c215362b68a6e8a530a748d6451d8c52195a088c1610349032606481490286397a064c0c91af9019608880648a37044428d44c98222154a254c11116d1025e0888096894f04448fe44a5822248ea251c11126750236088808c88e704442eb40638222018a226c1112695106e088924c87d704442f043d7822245ca086c11102190f3e08890468797044428e43bd82221e021b4c11120090b06088903c84ff044436541a582220692055c1110bbe02aa104c69d0af906764348652830b00e401b8e5e82231ad43618111030a10f4329827f078a128c2538b56830b09fc1e284a3094e06145ab860b07d5061610482c0822315341608369030a111c0ce83cb188a04441de8c870c8611ca1e5c43d077a31da0cecc4506d2061422382c1033a48443d0879d102e1be41e5843d2646041c66a43cb833a31141e5814519cd0f2e160837b2416110c830814519490da61608369188a138460b83cb077a31ac0ce803f07061e7437c810719950f2e486827e877b0ef41604369895209fc1e284a307ad06160c2836907960f3c1608111235a31c40ce8145199d0f3e160837b071e09fc08889af23ca449c8d6820b040a18b21e5c4a709460f3c2648b56830b044435a84a70d8612a457383cb03090da625184a706d248741e7c27f02221ad425386c3079e2b6c1e28656879f1ad436183cb8c16194a1b4c2c1094e12941f683cb169a0f3c5c484a7094a128c5c2811115d61ad436181b30c16193c20d852706d22e1a1e7c4a7094a128c2338b8485830f3c16041858946129c254818516f10f3e13f84a309520f041eb4391a05a00e459f42c18d6a113436184a709460b043298b56858314a422686b50946129c36184a905822de42328fa917010b06294844d1a1e0b0413f81110d6a128c36184a509520f141dd8c450c9e33e426f864312b60e445c88547079e0f8c67e439186da17c4413882d0e821f7c1c884688a53113413f86b50d8614a41e2864e8a5309fc1e28528830b129c25481848a53113468782c10222129c2548c4509be190c2f888290df21c4c0c2844d1a1e3114321827f0946129c29480f7135114a613f806f19e112662888740889b1104663827f0222128c253849916ae30bc2648c4518721924226864089930f1413f44998c1609fc08886b50d862bb45148657078a0faa239c4731fd111c63a286f9209911b62e9825e88630544401441988c62c8a1f5c1110946129c56d846315b90ef608891ac8757172415b925d1fde4daa13fc27f177205145d3427f829211c4612420986f6110a101c3f30bc9068e685852e832b010c0789262822306540d18ce7022232fc14c829b075504460ca81a319ce09fc1068195094a129c1018ca5174233540d18ce70b8e0dc413a84a9188a30e426f83bd0222082462d907517da0fac64981cb083233844cf8ccf269a153c6638741223d10660ca81a319ce137c61c84a5094e080c6528ba119aa171c1b89055100a454c29743eb85fa3f7419f8013048a0892104c195034608246734111832a068c6738c4509be30e425284a7040632945d08cd50b8e0dc425486770d3a33841f58c5b038e0a740888bed22a6414c2f68ccf2212209a1f5c195094a129c1018ca5174233540d18ce707d6331c34e8ce1077a311461c85c706e209d483a8bed106e1e6c82a8c9305fa3f74009801504550fae0ca81a319ce) (ReplayFast.packedGroup 6 0x27545788ae1123e263a56ece8323423ac2489c199032205f247ccac3078d085e10b88f912260bcc18f821695b720c42034acf8b0e200249bc83d08ce24da418c0d510612b0e26492ff04fd2afe2cb841e93e7042c253486b8b0e43ca3e5cb1b13e60c7c5bb4405809e21aa1d1c421074610141fe87ca95772b4c5618aa712122bc244cc6bb113123e647c8b28956f1ac435c86c111392aa61a6938294e716148dd4a3d9bda0fbc7524a3b8cb644c250bc3ef1d7d282635c86c10d8a2272337c5550cdd235e46b826e93eb433c86049ef87de0fcc7e34319950e294c18c8a4493d30b7c1768a3a92630bb453d4769a1a62a5a00ec931003600743b449e592fe278e05289c493c3094405b49dd93ba0a5413e8e8093bb3ab413d8f44914f199434f409380ca0694049802a828f051c53044198832229c4ee8415049e3d6495c45b18b620dca4efd28d2109277620c824f114e105493948a78b7616fc20c82510b3e277c4ee8a61114e12440a349df883209444aa49dd882a1062480cabb12020b7c57a4175816e02d400d817493b728f452f49d985c626d24e9c851141203aa4e7ca5905c628da45ac9bb063e290206cc13501b11c9604588b487530fcc39240d981b20ea247ec8fd1a9d26be4ed89d905ce27a2392c03b0e4926a62458d2a933f4084813409d833e027204ac095034925864b082ed05d22cea4b2ca531406440452b4963937202944b942c18d721494160496194520bbc569495b9dbe461450445fd8d72149225dc035008235f220cc5bb049e16fc2fe84bb11b619542828f590c5210643058900897716fc10983c7081612ec12785fd12832a349468b508bfb16fc2fe894112af14144a1c629119d250646d85fd8b7e084c1e3840b0bfa12ee25d93448bfb17f454648a79622250c71144bb8caa12ec88d84ff25c517f629e85fd04a216fc935859f0e0a2c444a189408c1b2cbc2338b2a8bfb18342df83c70a7a16cc2e0840b042609442cf87050bfa38948f8895b114e256422145fd809217f2306c5bf0426078c29e82510e0a17f64a088ad07da0fcc32780b501223a5c0a18db68a1b17f430684d8816709cc089850c811b023405949439286157c1c1879d0df214b428589571c19257e274903303c110d621a844292bb3f64141493393be119c499495b83be2fa46488cdd07022ed2499c9e112652566219844f1255255e1f98f1e92ab124405b49538d2e15f24a8d071129f16ec1044243891e15f2111c2230485166e2cd875301b64cda4a6c59b1297036c121477b88ae1dec22c494989f646f24a3c27f0a3618da23cc01b003a11e403249458c5e0b524a1c4e109ce3e4a2afc035007e3592182c17b18b90b462ad855f06d109061b28363060a2c5496e824104fe0b44181476982ca01922fac7a10c861da22f7c5f5096a17ba4a0d05b1b6524fe2338982924f249c467493d821e0c3a42cc8591dcd24ee0858270880309bc81d8400926724cc589831f168124c649883b092731b6c8b68d84926f2ccc5548b39255e2c4a49ac5870b0a273a230c461159a274c1928ae488c31184598832713c911861908460926727844f449318cea146a497c61309b1243e0cb890e8acf159c5ab48ff86a6042c8ad48898d822222085c10b11fd226644c8664925b1bac9d546518d8a1adc328488f98320a44344488d9d363bc41428f3e8d13223444783f107e63aba2bcc4f709921a242bc41a389c6068a495c55907c524a697a85dd11af043c08588d704d915764289011230111ce96a84728ab315642ae473f8e7e12b2493c6ed06e924965f483f319b92476020891c92471a9c88748df91be293a490cc83123a076248fc6d7223922ae15988ab056122fe01d88be923b00e401e8dee9233294441e8a76922f29ec48ac46514e5244e1928b0e9223110c2418438921f063c0be43ab852a0eaa1c0c3f3070124260d8890890d706b443545618b361582486c03b23ed217e31a885e8c83164c320490b8782215203dc07900ee01ec00f802a879707a41e543818a960e02484c5872775003626f800c810f072c04340ed807a03b2483c6cf254d241618f8fd292070a5c14c8e9e83030ac40c082b285af0b5c963877290cb4b1c432448188761202391c72305c60ba4561490185d22aea47fc10f0349117e2e4845e91fb36cc1f98dbc91f7160422d48f9862e2c5a47bc8f71aaa0fb46ad48f787e60fbc6ec48f58da641ea479d2ad25a62972478ca9705de296244ec89d04fd23b64768a6891df123454848ed949e4cc482c48e39456238c50c48eba4ce285a46ec8dd257e297a470c8e114b123a604c83e491cf455c46748e5862e2ef2471c325136523869558a9891bf29bc19289ba91bb0c8c19089ca919f29a42318a6482b3056446748db963e29b21e5c25b0795163e539846314ed16362c7858c813b065c04e877286170c3c0ae87130615236613792548f7f06043df48bf807e3792098c131117d2266318889891af0d440d2474f8a161d3c655410d821a110a46ac4c70765234e020812a91a30a9491148cf8d6a0d02466c05500a63c8a22fc36d08bd232e71783f11f35232628a8636827318a409c48c79a3e0b8c1778b048c6718cc90c4891828a05246b0464f9122193a461c45504fd22fe21b8458917b13c42bd48bb95622ada345d2db168d183e27584ef0c1e)) (q (ReplayFast.packedGroup 6 0x182c4d940e9937604b42a0854301d22722096c41501d219544e440e9938e1b5c23b89c10c3a00a44d88587069a127c2478483139626f44e1856d147500a612289b9137600a412480e9138d00a64dd89c90a861bac122847713820ddc0b7892d20fe1894313860b136a26e40d8835510fa26cc3f086070c06272c014812d044226da014c9b3136a00a4136830b062a26da23bc477139226ec2ccc62906ed11de4dd84770b1b10544e3447788ee26e44dd80e9881226fc4de858501d22e5223bc9bb00520d3c37889bd082e102405b89510b1a26d431a9157201e2b8413f83bb08ee4cac47b458da0e209144d8834d137610244df8585094226f41ab86d70c3e16344d991d90652272c4db856d0cba44c22c6c9bb081226fc4de848f0906272c4ea89c2805300a44dd41299396120c4e1867d137903a606281af01d100a60948029091e272a074c2ef261243243ca87210f9249d40744029825210244df89bd173616644e386d70b0615b42d48821005216322ccc4150251163624189c2825327145d3858d139226ec09485430b3104a64e38b9112ce26c483486dd0b0621fc43d87ed0fe21fdc828871f103a16ac09491968b1b2e9c4e4887d0b1a26ea5d3c46713892e6e95b89c8972b105c4b34b9184a2271c0d9858308ce27244dd92c10c06272c64a89bc825313740d9849b069a030c419906f1dbe03ac029850b0a9600bc041852f100a3f7c37a808722c604a439b4b8da10a105c5464b898772483a5c3d2c705aa177426c4b858a96087245fc91d117d1126970844897030d4c0ef8b5112492af617182e915792de68d186fa96e307fc20c4b698b76469a5a6c0b7167f423c2be4b3d818a0bda59dc389009d2ce603a9097194d2cc636c8b3095a706cc0d88ad2948b09341238417091e12445224aad907a1e348288aac9667123c46d4a4584a22912598c6dd15352b5627a838c9543161c86b43d784a22a8456a4097921e025c48783d6965f20f452e4aa184a22aec41e8aa103663b6a3cbc3c90f2d2ab65af8d85155924de3828937165728345408a91255e291a46ac46720ad16067cf8a5a821b110c086848b02e2160421c47dfa59e2354581444f88860f1c22787de9653475c52f48f791ee050c34447df8fbe0eca593c50b03e52c966a6806b1b592c66128840d078e344c1d945fd963217f2591ca95163f119c54d4b1ba4d214ba58cc6b30d761a7a43cc35b1a2621e247dc4e921ba4c7a1f0c3e1080d0ec628d83b091ef23dc47d4b17810a0f6258ac54b15e107460e88f651e220a147634b13a4960aca307c60f1f792c3e471806721522c0a586cd4b1a9a09746ae4a4594d626ec5278a0511be154c87a431794a626fc18b8a4496130a94336410f8bba043a578c4e50aea408480a48e391ba238a561c063042522d645a8a6e88fb11f447449ef93de0fc47da48d5947e0c6c4dc444f889e2b0a112c225044e232e00d88d482b3232c71c406d80da05622bcc6b90d5e15e237dc6fb0425222e17e888b255117b626f85ec95ab2b5441e8af0960f13e48de47698ed2297222fc0ff08bd17b632185ec95fb1d043e94af98b424a5a4ccc1b1035e2662560c47907652aa60d381b313e128f60d78aa888ff11fc1f245fd8d3e17f4453497d9d860fcc6f9494b9cee0fcc6f348fb9b9a371c1f88d52886f008421b88fa8163455c05847e9816e05dc3f4437d89c20df2389c5bb10de07b2135c26b0e25251e4b8896d12f225f49578976927b10542be4877943220f451240cd818603344bc486f8d3a0632429c49b093e12845bc41fd879607f23c2c64922811a9632e865b1631143629b850c8d23138c59e852e8cd728f475041878faa061a31bc6370f0918c65c6886e8ac318c456042238dd61472069c0d30445143e06d856085131a9428741ef851207ba332c4df1911128e0d490ec890319ac24042cd8d22128a0c3c62b030d07560ea82cc84af06a412b42eb86460baa31bc2ef15f109be54f8467153109b6137893d04d90446088802a87472bb4129409b89be026a131c455034906362be848f0c6e0acc27d857b0aaa15f4961818d128e42640c88852831b18dc15981e31a26007c2be84fb0cca46f4157835b128e0d3c6d286e7213202dc106820b031a21dc13183a2928f18dc15984fb237a4b0c210825303fe252a43bc3c70842100c1d089468c6f15f42478ff915fa18dc122856510ed043e137826d021e424a48fc06f23fd21de5148467123d18de57e857d0dce0d3c689835b10b213ec7ee934d227615ec8de8015099221dc31b8443089e08341e34877a13206340c781ff10ed2bf657e84fb237a15f4247842104a607fc4a64b0583ea094a581d2cf14312bf62be848f0cdf216457b40958cde02549d34af79452119c5124aed83ea4a3242cc859101f2bb457b880f1cc12bde147828d1cd9216642c890392063bd414d8e5e94131ac45044af58772101a576c29105160a4c75643a3803e0e8c1e34aeb840e42c40fe49dd945227749764ae7932a02944d74ad1840e4a32560c3a508ad2a9635390f292132bbc5688ac112122a92429c853084520be212882e95c30ed48ab4adb803e0ed456d842090a70ed44294ab3802a46fa558c039244d09ae1a8826a954f39748d08e6690df007c91e886e917722ec5588ab293ab17ac33e498f8dae16a248fca29154e) (ReplayFast.packedGroup 6 0x52474f43d7967e051a02ed0d315b1016e4cb91fb00b601740b843cba15e0b52099c13305a50e2679c8f1b1eda1d7c7b443119ef210f47bf4263892623ba0dfc15b267e06fa0eac239042506fe494831082c3065c0cd830282bb098c13f40d1855e2772033c0d1040e019a068c7350d3a1a4c0df806704a203440ff866126364ab2068c7350d3a019c12880d103fe1a7434981bf0d1a019c1e58495091e1594128824702ba13e458392c32636216458781d507ad057612381e904b60f2c07b825111f242c458c863515d5034644181ff0cc1019e07b825100ce155c4a488bd0425019e227869d035a03dc0339093032e05740b080cf00560e241e3869d00ce09441ad81ad0d261a34403820d0a860acc1a8830b251a2e32033c0d1087209441ad869d091e159412682470a861c343878353251a019a387cab910b20f5a033c54301f203bc49d80670d791c3634e82b28873034418bc0f704250346126844f04a213ec961857b0aaa03441ad84950912123c2b280f721b2091c106873501f203bc07a84391b3e4acc701831688730944961857b0aaa03442a3869d0cee037c43a870f126e2d4415a928d11fe10e43e9870d1b8a37046c6864509be171c0e4850b15f91c36466934f0e121c343888fdf102e20346558f270c8a211a3e9ce310fe6383c71d8f031fbe1f4a387c69d19de3e8c6e18f251c6e0154288934f0e121e9c7ef903922c6111415a8878889f125434e86930d1a12241dc816f037e03dc128821306b6344c123870f269a113c1a9835124062ae48518cbc8e1f094468982af076a110c2f3844e837f06fc1b3444f81ee0944206844e859f069418782cf04fd1c0601c873e8cc30824159862d90b228a230cc5e90ca917560d392d08a8313643d880d288d71a6c91444038d821ae43588011002a04e21a3c6ed11650b9636f834705ca187c380867285b32adc22b421f8042004c10f862c813b027444482d8811b03dc0468d9c846705ac01440fd888e0552046c1491e6901ae03083b700f9007643f8ee5003a3d44020870f1eca13a488289b0803b21fc772870f1eca13a44d887450df21d0c7f688a71e32071c65d8cb700d6387c07a90bf00963d8c28580fd1eae04547ae836f0a921d04747803d24c63cc440f90770cc20074119859f0a561504367861910721ffc2e285d500ce42da00ec0fd1eae04547ae89b10e863fb40358e1f01ea012c9318f3120ee0bcc044870f1eca15241da90031fe632e4211841f07ee100c1ed846b0922123c25884af20e60234461801c81fb26c43a187a701f901ae43f8ee50e1e3d9427489b10e8e204c3a587170e863fcc3d3803900d636bc1e08d051eba04547ab80fd914e3c6421d86871ec101ae4b3887f1dca00e43878f6509d226c43a388130e961c5c3a18ff31fbe229c78c8d051eba04547ab8621045e01ac1148f3080d732dc43f8ee513621d0c7f9896700721d2c38b874710261c3c7b284e91a0a3d7408a8f571d1e3f7c4538f190c420db4029806b1fda47048e19231271608c411989b3029e06a407e8b7a8e1f26c43a5870f0e86229c78c887f1dca21f44858daf0066014c44e80df00e922764538f19121636bc029887f1dca00cc2dd84f9237a3cc42098e1f12ce107c1fb8e8f13663d5c08a8f5d06de22749c549b3914e3c643d3839a92cf21fc77283b5077e3d5c4b38f62882716ec62e857d00962e0c20992432626124c56d487d9ea23d0c4d98f63042221f24d9c9b10e8a1be44538f19020e3d0a4d8c87f1dca26c470f803903b23a3c1488f42936326c47b1887f1dca42fc6058f50936321fc77284e325063a3a4b3d2570e861e9c891846523652576271847124ad235e3159228914f08146d78e8f02823d0a44ec10108763d82214c5c50d3a10a243fcf43041621f60a48dae8eb30efc026471581061d6438a8813238202b418f938c90f722741d846fba33e29ba33ed1a924ad16360d686e30a6a14e445345678d623bea2a0c4e912b913de250858516791316129823d847a084a23bc5b5083b344c66b424384162dc2085c03923e6496204ac5bb048616ec085809508450b2e8f486fa821716ec085857c8223107432486471e1d042e27884f70b76025432a886e812b16ec27c84fb09e212f407b8247042607a412d8095081a0f1c575857d25d20444857409583da123c08581ed01ee03e40af89fb09f613c410981e904b6091c27b8655097a0b2c23b9205032e03442b38094859727ec27b84f10caa2d5c088c6350951042e2dd857d0d1a08247fd84f909f613dc27884c5098212fc07b824d01ea03bc07c8247042607a412d865510b2013c51488831606496c46b810b059607dc0884321864200a223bc24715850b3e16789f286ef166c129431591c6220a15ec1ff01ea094c921862c84db0eec21141878b6a22f209cc44d027104a6248815e81d315041e34029825227240c389bb0a8600a44e280e90a8a05bc4dc860b11c6434a0c3c029138a061c4dc89d91079061e4dd81291392150c01489c50dda147423189c0825b21c40c3412980522e9a074c029138a119c23189c9138226ec2a182bc805326ec01480e90bd2105420489c7137e41c434d8128805326e40968477138203a423289c9036200a44d889bb0c16180c4d989cb137a46543c9881d0b121632096c477138203a423289c905d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c12191a701be04fc04f91df09c2066c03a870b0c721c243888fdf0f4a32ac17a8ab92372249217ac2a305e904fe0be81930486469c43f81df027e0f4407a8c0087a3037c12d8053006a0d4c1a7819b00ea18e438487111fbe1e9465582f5157248d217ac25b05520bd43a88ce285eb175c3228c20832721fc037920682fb21fc12d81e903260f440be82f50a5f2ed418bc0f716d10bd643f8acb06a60d3c5a842339732041a113c87f240d064e0be887f03be082c12191a701be064a0cdc053006a13842858b1a832744440c991df2762096a0c9c25b06a20d4c1a78bbb176a2eb45a8865117de2ebc15b82f5145905f60c9819b1112089c1058243234e0c5c5dd852f013e05f41198ba28a5f0c5c07a8b9c862f037c12d850b03be13841a7803500a61c2c03a8711101a14bc31c80f51701089e19e822718fa1d740ef422783be0d441aa83170a8e152c113820318a50c5e0ef83f300762224270899f03be222427083f310fe096c0f485730b3e0c5c8d3488990fe34ec43f888903be31e4101833c911321fc67781930336090c8d380f5180205f41198c4090ff077c3ae8211041a2ea40a48c5890fb485c8d8481587e220523aacf550eaa21ea0bbc4751a5504360bb809108ea47ac1ce84cf021920562a4808520ca20549c8487b85ea02245c245f38be612e4578439382d600dc07f85c905ea0e4c08e487989f621d62aa85bb0af51c9602a8b388be713942f990b5106d1c3e2278ea489330db424c40979226025a217c94311b50ede12880670af908063878e07009a10ec728842f1c3a37cc1008e49076e050c6ac42018ebe38440a182011ab110be3878e07085e110472b867b0e4910be3878e07009a10bc7f347259c6e0a8c9a6442f887639442208df31cae040427285c7088e10bc3e6882725d60a54714470f9be6110472b87eb0e1e10ec728470f89d2150202dc70f07da0fc439284e900b6390c21d84411be639443ff8e5680b71c3c1f6805b1d6605147bd480b854a439a02dc05b08820144220880b0286378a405c4411a7e211a02dc725101621d41e0843b108a03cc697805a90eb10ec4058725108a050c6ed484589d21ffa405c725188210ec76088471ae203d44229067101521162e38749102e2114405c5c51d511c9638783ed0e4a3bfc759870f07da202c1058dca901705047bd47258e1e0fc43928441101610ec43a804d0fe60ed46b88ddb1bc6374408084472026209c80c83051b8521d66c38c79108f03cc1e0805a9017050c0a48e9a8e4b381c3f98d59028637ca387c7251c9e15944f78ebb0e1e1fcc0a18dd68e1f3aec3928e4f0aca27bc78384e90e1e11047e487ff8a821faa392c0f5016e1c947da8ebb02f63e9c3ff8f070286082c6eb47ff852e46b2392cebb18ba059c220843b02f63f247e18fa70cf61c945a7804d1e0d1c9608085c72032209c3e6842f0286111c6eb83b71f7d1c3e21d8fc28a831d2440b874b053a171c3fd8fe48047008c2a0416183320582033c69700cd1656273906a886f13848264413802a10da1ebc3bb07ad0af615e806b81ea104a023c04700d50f7e1bd88be81ab03541ef447f8366266204cc09908fd034e2ca80d28d5309442a8409383a6024a185c351061516461a586cf0c3e1ab229dc53b0d51154604a91bc887315442ce4129a0fe169c2b1405180a23b1c3308eb7025239b42c8870f00a23b1c3308eb70e4a3b1421c8d7501e2010c1028e9f1cf2142c42387848253082c094470f8cc23adc02080351cda082c6ba444f809203d49b343d787fa497a028c66107ae014415e8df680a30f5c028820d1d89014602886611d6e0f5c1058d7524a61c3c0ff8e7880a30f5c27d86611d6e01441f7857b0aaa3afa1ebc3d701ea37dc73680950cc23adc028857b0bca155450b43d780a20f5c6fb844f16990f5e028844f07ad19863308725842204a2330c4391aea19846fb87250e7b03cc920472588721ffc6ba4661887235d41058e6d00723b14271805112160f04763931f0e861d2c3a387a71fe61c5c40986611d7203dc20f83f7073621d22c8c2031bed11c615b8cab1fbe20149a8405180a204a621c8d7480a304a40308eb91016242c3ff8471041639b41088ec50252017c73c80611d72142402884e30b3e3b1c2c88df700724e3c84e854b0a9208bc39245918252094417c41298ffe164475c880b12163b1c023825108e2082c736859f049216cc0948df7271e152c2a487259cfa08a475f4129816a02dc39281288b2309442c88df70ffe265a2c8c7ff041639b42cf84710b223adc08a890b1d7e1cf47634591841639b41088ec50b3e234c43a447188e2164475b447184223b141058e6d09c6167c42a8ec710f237dc1f88ebf022a3ae4238931e90f30944920459186f6202c75c8591041639b40308251003e21ec6fb82031d8e16e443c487b80c209444cb480b841639b475b82111d8a138c2cf880b209921e662683ef1d7e306c2aa83fd020621ea43ac2051cf11ffe3ff83c11d6d1ffe1058e6d0ffe202e40587a323491ffe1088ec51d3e19248d787fe908f0fcc1f68df726ce3afa3ffc3bb1d711fce28091388fa74ddc3de4751856e0072389c04326cd1c3e6338e9e857b01240f68c5d09f61d4412192c31b4a0af2386c0490cb119861da81151a0a3afa2abc3fd1969113e0b787128873) (ReplayFast.packedGroup 6 0x16ec3a6879b24a63504278820d237a32140ee8ca0832709b40c98c0884db002c6a2871101e6155c2dd826c8327002c6a281931a5a242c686820b09de32122abc0f312a9064e1058c850e22002c6a2890b1a1a4e4c2ab8d4118124c440c947118ea21c44690800b1a8a242c68691ed0f4e1e6c8d2448580163514242833d1a5912160058d45090a35041e283b909e216d45ea8d210cc21eac3db91bd0e1f4db46504485890a30243878bd5077606546908ca123da3fac9b647d3a02e4db2242c485190a002c6a284ef1a1a242c1da83bf17aa19f66908d410cfa47b2277c4ef0d091efe250849b082a102c5404485893612142048a77001635142dd8485081a15f427d88751a5a0af460483ef1a1a0834443886e8f0b127424d8a90890b128424e8a7f001635143c2848512791e16250849b1501002e3878bd500161d461058c848e5b139c1c1470f82923392019c4e7184d002e0058d0d262200ca330c4a1093e4d521e9c3ed26b500ce88c83d280170f4c01984e90cc2302491590bf1a82128424e849f0f4e3fcc3e68cc31a420454696854907b6002c216870e8cc30f4c250849f0cc2348402a931f0e861e9c1cc4661894204543308d2c8e2308446a043d397aa0f4c604871104063432388c3d3181200e427483c31a821c4469681151a421cb41028c8e8e5b1424250849f00ae0a0c8d4839e8e230f4c60484a10cc31f4c61543d387a6343407986610e2217146794711807a13a414b81e10e861f349ab870f887634e21e9c3d31a5a130e02180f326cd0f4e250849d0a920fb41e984c30f791c2e1288a5a8e1335246c083f31b110236041808501191b169378a268d7f3ba41f98ef28d6f03d45a645078b46453401285c90e5a1d042838af88d2b37546ef8ddd1ade355c40a8dc08d1f06d4999466b884a27f2328c1510945182636890f08757050c73542c59a9635746a38d591a9a0eac6a74287914a0a1c028828500390a1e14382c48bf7046c023407580ea211a086c07502190b3e03a82ce82bb01d40ae42d980ea0b62120c0750481025e03a8096876301d41d845f380ea1fa22f3c075158105d603a81748af301d44f9417180ea05c2049c075012515ce03a89588ab301d449d447980ea11e2168c07505a114fe03a85788a5f01d42ac451b80ea24aa239c07508e50c0e03a83028a2301d43df44c980ea1a3a166c075059912a603a88b8875f01d41d744a780ea1a52252c0750a7d02ae03a80aa80cb01d4032446b80ea146a223c0750991106e03a84a887a301d425343cf80ea1292031c07500c50ef603a841a86ef01d41e7436980ea0ef21aac07506d109fe03a827e834b01d40d2423b84764b921a9c27905223a2a1a8c2ed14d90d3e1498050866700a44728b28862f2af49d242e18cae14e40ce42d78c52459213bc6e30c060dd212dc01504d20b5a116c29b07e619ec2f9400f80ea13c4326864b0a6a132400788a88347481480790ae82ab2c241a04047808e09dc754404782aa39840238d6700660c5c750844100a2190c0d184b704b5011e18b8ea1045a3aac1e0913909fa01440238ea30c8610ec753800d088e2d249c08b4284b70b847484047862e3a8412d804682ab0ccc1168eab041a3aa426e83171d42013474883b51d4619240aa844708763a9a199c20b1acd0c5e18b8d6704161d747304317866608b4755834f1bda0fcc3ae83171cc10d3e3ae8e61045a3aac1a7875d1cc2083475481ff1ce6319c748434f9eaa1c3a199cea90eba0834730425b81ee096a116c22d1ace242c1168d6701e20ccc335833d812a21d2199c22d1ace242c750822d1ace082c2f28e6081e303c42dd857d016e2d340ca8493040a0ccc1dd84211b4a0dda18bc1ff1d223fdc73942f581ea2d342be85430d2e063213bc21104b7359c116c1491d21089e0d6862b208a35ec94881f90c1217ec44a41df85d2293a0d0c28b04ee0a3472e417d900e4a7209fc34d159d03462d992fe80eb05f40ef825b03d2084c11381df02fa04fc03a81a10d7e0d4435b83530d8a0d541a786570876110422d920316ae123c07b9139042e2acc93084bf098209cc11682b111b20342113c17d159604fc03a81a10d8a10ec248845b16ad077e09f804d00e905f60ef821100ea13d409f825b03421b14220843b071a116c00891a305ea2e745ec8c0717fa2fdc11385c70a2205f217ac211239e01d409f8441087613d41c680110d8a068422d91a305ea0c5c12d805301be0cf4618868717264d3a19ec21100ea04fc220843b09ea0e340a182f4862f050c61d42f580ea01645e2422781fe04045f385e717f9077e85f80748327138c92c417d888e21f209fc075077e04fc2208650827f1b1403a83b5034211745c68a8d082a469a03ac87f00ea04fc5e5820b067a21fc09f8c41027e21fc03a8bcb062e077c04f813f10fe05f403a8bcb041631e43fc92811a7e0bd46598285220d04fe09f833d027e064c62c81df013e089c49285e4844f064c03a852e832704fc1138317027e0cf40ef825b06a20d541e8846b07e61fd49068c9d03260772235c03b04b6142c3c243d18076096c2858c7d07e61e1217ac35106a6346a0c9c7450df2041a09fc07502fa21fc1058bb5174604fc12d82a905462f4c1d58bae827f0d441a986c5069e2ae4235833e80eb05f443f81df04b60d4c1a7803500a6)) (q (ReplayFast.packedGroup 6 0xfb404c829b00822f341068baa816302c40c38c49020230dc1e987b323a5040605580f3003e010c318810d088502c600580ab01e6007c0218187007e4d941849241078a34f469880991a4a043431840ab8066002c5fa8bdb007e0c246018143173e083c2948be081330f4c3d9928e806700cc1be809907e6126c0558483168d02ae24e8b44813302ac21d8098815702640c48033001602ac69193630fae1d340268c370fd631ba055c09906fa00cc0058115015601349b187d70e9a02c498f8c0c81634d8c3eb874d094212743f5810118d20e1c1318bab078631ea055cc3d028a334a04cc443031233ec24e849b08ea2a440c48cfb02ee325c041837d0a9611d497e839d090e002c27284af096202ac616803701320ff467b82631a0e02c41038cad08be3232058d15701620a8c8388cc506ea2d4204cc0990a36114c0d24487831233ec1be80330016318c25c8d0102ee11d464b84930e863fb48e082f3090e32b40898ba122ae0ff40af84af0ae5121e0058c6300660df40c48cfb090e12e468084930e92205c23a84a1093a126c26a856d09f22e3c5bf8491082227e405289ac89f311d433e44b9a6c64ddc3eb4487890e34049b187d70e9a124e3f58c2c890f127423a8b448313002c1be84a118561ee401981890dfa4d8c68083f1093a121c2418a74890f127424f849b16d62d9a0c4c4a118561ee437e93630f7a1d3498f804d03110eb6250849f13350df60c3837d1a12002c2438bd1097213d42808d3d18fe0eb43a187cd09250eb601c818700160eb466f44b9830e0df489c8d0889274d8c21d8d34890f061c1edc14318910df601d81870016127c24d92510f421f74234864719bd0156250849f00aa1eb41be84931a310df624f849b0c8647b423493731a29015624f849b0dfa1f749b184690c8634c2019c033030e002c02a8d09076a0efc68e82631a790156019800b0942127c1be83db090e0efc1e08d19179a01541cc87ad0dfa0efc9b1843b1a61121e68383c5090b2efc0a48cc487b70ed41dc8d0686fb0df41da800b0066190c250849d093e126c23487d91fe61f34615936319f634041fe847514fd0df600580330c86127c24d826319ee11a43ec87cd26c610ec68a42638c86127c24d8484831310ec63a4033801600ec1848189006600ec0c3800b24a21e6c3d3826307e634f468e83c50cc22f42131c49f0936098c204878508662d9a131c4a1093a127c9b88b5a831300cc00584eb0d0a061c250849d0772098c69e81891a49098e005803b061106261f983fd08ea2d72019c00b00764d940c38d3500661e6c3d381891a2a0ee41848d30831347b43308d31078a2f1a0c3c00b0312061c2dd8beb093e126c04a85510af62f94323855508d22fec3ec8ff326d90776250849d09360df20c3c18703ba1efc131437d882e10345be843310a5098e2aa80950af507762dd800b03ba0df427586850afa1a746768263005205ac61b41dd89f2061c0c4800b076a0efc0ee8875090d07761df83b509f2128424e849f093607745fc8d19010a190c23487d90fb63fcc414936d07b6326425c91c70cee17b20eec4f92272128424f81dd23da124e1cc8055179907763d687ab0fba1edc9b691db03ba326a243c49f093634946888643090b1de48f6437d830e128424f809506fa0f141dc8bbf19ee01541cc87ab0f6e16d48de90430727325c9b68cfa86fb061c00584a11a0e190c1be84090caa2a121bec49b0caa2a5a14dc49f0936190c2348d8306f9061e14d81870bea06240058c2d0d462f6a19ec5af25850a6e19e8c37030f17d419e81890016061c2f78037053633ec184c49f0936124a14dc00b03120cf42fa818709be17bc342829b0e921ee49b68309192d0a6e2f7818709be1a1404284a1093a205c1c987bd07b612e414d894f19d50a6e14d861a8727137c342874d07260c264a78ceb0612318c27d85bb23790e4e29084df0d0a253c64b849d0dfa4034680803719d612140b5829b0726318c0148cad20ee13ec13182f30afa15fc08985b90cfa111c2438635151117be0c38bf5007e137c60a85bb102e15f433b820917e20a6c32185ee830f061c355c14517d5061e0c381451999061e35180851a0e16d4250849d23c6061c33b854727360f6c31c87b9198a205c14a85ee8d4713ac34245f5801606242fa833d0d4613e489c804d01920a743f585bb0e92205c3a18ff309f220b42be91bd0cee17bc31c939b1a4a4db464d46a397b6128424e804d188630dc6068187010a13b42a383db15621ef22fac00b093e126c2fa843b187a190c9ba45f580160624026911309f244e426f843b0bea2f845ff86a3173d17d60a185f48d471504909467d8942127424d8a7f081e2a422fac059178d155e504917689df40c48f644938bea4942242cc9719f633ac3e987e687ab1bac1ba418981ea0622131c49d0936098a0c4c5bb013e159462e81838afa03b6355849d03060624351849b092612345c7901f1355002e0058d45090a03b4604826d8b761ada0c9c15f020612bc1d740ed832632140768d2d001621e46a241dd8b7615420c9c0ed1a5a064c5ea8485001635140ee84f1183619f20eec0ed1a5a002c43a8d4481db12140058d45093a077468684f9009a0144642843b1a724d5c07687d119e61edc8f0870e83bb064c5ea800b1a8a0fbc1ea87bd1fe6) (ReplayFast.packedGroup 6 0x1c5c40983b19a0a0ec474b42fd85fa0a1a1e5c20d03fe3a6c73886430bbd0ec61d885270bd219543218115169210ec1d9c3c11aca3a5432184df01fa3a621d8c3f107e63a5c749843b022a3a640068e94875f17a442c82b30bd23a6c32a91b6875b0d140a388df016e38dc1d68205041638847078dfd0c9212b4271880d0e9a488402343ad816e051c1a288df1aa2050c0234035807600d40208d4887432a141778a52873f406c1d9851f079502ee1cf846305d202ea1cfc4630f010e6602682b283ef4d34121413383ee04ca17cc87120fd034634b82430af902ee16f8afa81531acc36084471179003e00784110175023606f808d0151003e05d800f035a144c35986c10b260b8446d400f81a214e4450824d040e003c07a85130d82057c2c983ff170e298417c8ad5002e181a17cd2b91c490346123824d001e03d4128939b0d8e4bc406883ff05f1003e35986c104a2003c32986c885f34bcc34588c71c4902ee123815f09220944363839701ea0be42898251087202ec07b88f6872f110445042f984a2144c2ce855b049a160c29382f9005229e452881b1089635ac98382e905c63ff450e826114650be612886c7049a1f844504043849216fc128865505f212940218213223642ca021c2510b7616fc7ac85050c4e010c32a801f0e2604a4303439383be286a1c3c6db0d1d05c624a8c5c81bb102c1da83bb04a2106485780dd002609240d184510be5037612880b708160ed41dd8419215e0ee485882510492068c06e845102e10df635c862907610b1684082c4869f403c059433d85220d3a184c35114350bde7ba85cb06210b9628790910ea50b7611785770f610a6e59a846308ce2cda000c0010a0d04fe000813e841f00042c841dd80020b920c9c0011479062e0009022830f000417b4183800220e2086c0010c450406000873a81db00040c540b180021c0a055c0010e6d026600086ac80fb0004412406580022002030c0010ff9015652882dd1465010e128885d011e0be48129225083100060218143000205145db400180aa00cc0008043028a3322019c0f30065017e1da90028087000402a8c3300ca00cc5d28149184500ce1dd8061132d002e27985171809001613a91ac800300040058c4323da1eb43ee800b093e126c00284688017002c0008033028a3362005c043090a010c0008d0723da01543d587b7021a4092000c00b0002017c2db84f3067a344c29f83552691019607a805480bf0194624814519bd000603283c500020f6c5e840018002019402a809f0b6e478c0ee80ed016d0006032800100bd01961088043090a139c000800b01620e0c3cd87a70cc210f45e3405f80aa03d404f8d3518ba16ec0c140438086002c27e900300a9010e1e0800b000210fc10740018002015403287cf0f520eb404c8c2d191a050c5df91ed008603cc02f8d07078a01f204cc0650f9e1ea402a800b09fa42fc89c810080cb0004250849d093e4d5c216842b001212dc1cf87ad0fba015424f849b08d230b485f8c43000b192461140018942127424f8001085a10ac002829a8003128424f87cf0dfa1ea43d08397073212cc0004055830e019404c80ab00aa00ec250849d093e064c216842b0537002425a8cb10731064e02a8065013202ac01d84a1093e1f3c37e87a90f421eec1cb418780ca0264005843d00aa30f40a18033178e34c41e2818680cb002c14d8193087a12bc1fe810308d60f5c032820f987a050c5e340658016064c14d83fd020612bc258847d00ca0ebc20a895300aa02ac1848c4907e6120c10743098016064c14d83fd020612bc258847d00ca0ebc20a846b12a60f5c02a80ab26b2050c1f98bd08133002c21e80ab00aa00ec61983091a2a026468c43099866061c1e281431785061e0c9818701550a6e0c984830156015410783ef07e634a40c9800b0d2e24f40c3c491030d083e0c980ab094212745ae84910812061a0c9c49d09362a440c9849b14ed064e10780ab0936064c12889e4832702ac18480a500aa0fcc107800b093e126c1be801f0536269c21189530742064c6248d1d07ba00cc69e84f30aad0df6250849b1502126c2068a688613083c250849b13ee0c244b5840d13d90c26055849b041e278c4f8429b8942126c4fb8b5f014a2692131c9e514ed083e245878483270154055800b07de0fcc4a98d28801f1a64269800f273506261fe80610325061e250849d090627ac5a58b45082202944ce405580aa30b40a28cc482ef0aa49a64101a3da19845e640ab8d562f6a04cc4e1214e4d5a02ac441001500ce2779210801700cc0558099001610ec5ff400b806602ac5ed800b093a40343eb874d00aa1fac5f0405581321d64026809900160ed41e080548157026421d8099217e02ac08081431885040600591db0fb21f349b18143187902ae04c80ab00ea2f1a055c09900164d8c3e6882700ea002c2e38099217e2f345d2861b04ea0a748e48baa80ab109402a409981560264616810101e6050c5df4101820202dc055410d8122023c1c941018016061c04c8d09015605ec675867b0922127424d8a91091a2a62058c035007e2e9204cc0b1015602640808ba50016127c24d85d70f421f742348647176d040600580352642050c3cd93650f4e19846198c3715e630f204cc187020200d40a1809918910406005818717a2))) (q (q (ReplayFast.packedGroup 6 0xb43758535033a133c248826d002a004c00890bf08823cbc329844d08060df402e841f091e120c0e0824701de10ec1f281a50ac605940b083070302216447186c50712052417d405d849600b437583bf09ea0e34008865306fa100c797844d002e06742678491002a004c026837b0a4e10444b4848f0962120c02e8407034a0f2484f814b02ca06044a6830b04d60c4c4808287062a0bd41ca9191014a1cc43e083f480bb00b420880db239900b61df8423048e0efc467824b077e108c126853504da13d41c68017009a475485f862904ee00b4220843b2702116c8078115032e120424b890f062601741cc80c9053a0cf474e4399a0ae434c385926d14c1017656986c512122aec8bd805c805b0efc27a8535001e09b421d860b07323cbc02682b104ea18e41c6802d002e00548ea9381201e0454445856309b2170c02680c90bc601440a2808c84970efc27a838d0026327c9cd838b258a145428b83af0766108c12580f901de09341f49177091611041c68011009a0ac41cc8511099222aa1d9c43b076610441df84f5193e093407780f9075e14541c580e1071a11041cc804d056200442888491091e22aa1e1d29314210ece1df84f5075e013464f8517083e0ecc1e191cd05ca110463943c387660efc20f84f5193e14644a691cc876713d41df83af193e41c419486f1066e0ef424186748763053c0c943af877e013427a8c9f0a321454962939b071a005c00a8441075e093421190710de2099c4a28a1b13d20a1a1d7c441077e13d464f8517258a4e6c1c680130762123c1df84f5071a004c9cd92c5193e145c22083b107660eba18ac31513250ece1238f5b009a124442c88e313fe1b145138a1921ea00a21d8c04d04960fa42458489068a19ba1d7d1cd09ea0efc1c680130846107c64f851727361d4c24183e8872b27444e689d7036a112218ac991131a262c4c3856d10d50c06248802885f71a5402c8d5a85eb2b8c5668449154509b617a83bf09ea0e3400b826d100e16d48f18477231621a42aa848f04950bd61df84f5071a005c13688070022145c8d18c9f0c520da48f142c7828a368214ec29d067a0232136c5b506b5099e13f8301079d08761de846b078d04d61db895302de04d2104c85905660c5451441e1891e24f2065c0cb08d10616129820709a104d62be812b92a621ba085c267224214ea079c76b26a503c60a780ed0f0e0bea070c45b08ae04d45c4409f818603ac861912880eb027c0708075041637ea070c09f0002110421d9139011a1fac26d854100ea389a04fc43b013e0f04108890b000203cc026913909fa02340708eef1de63bc40788115001a3baa070c3c1121644e4085812b022a0382095c90b1f1221147c3410b89b6013404f83c907e203c43ff8f8e81e71104079410589d2042a079c0f3011a08440008655020a3e343218a7a820b19541e0804d108a04445a440f38782084448580011f1e3e4c220808d09be01343ff8ef281e33bcc77683f11bf5038689c83c10876136c1e1804d121603847778eeb1de2003477940e1807a0a740f087450a821be47c08f8d01a3190c65340958c86016c8be408d800202341e08094811b000406880e11f2e038c6df843b1f22023439e8e2c811b013477a8f9509c600f498f87430e961d1c3d38ff30e2e204c0788d05011903c634382051e41038e0a1800081c3000442a809481a300041e18095828636fa046cf8b022a3e12000c0011d26023404a8e9d0b76082406883af08820142068c5bb041201342208655076e063204ac08d1d36000474980951cbe10ec0268441076a0ecc0284095811a000474981d7012a37ac22080f500a217141d740959d3613740008e9307a600e46b2925707ba1d0c3a5874708823fcc38b881307620142046c0011d2642fc1df8759088216fc6f582071cbe06143c180511ce2171c27692590e861d2c3a387a71fe61c5c409808d1d3a341474b81150d0e3a52046c41d041218e442c84d68003038c10680e11bd6000474e80950abe35941bd8e9b01e6041474b83ef24a61e9438c812b1cbe03444a4820914c20234078412b81c237ac1eb810589c203846f580011d3a02546b288350f4a1d3443c92591cbd03ce00085bb1d3903860008e9d0b76000474e80e1085203d4136895301e319540c640e180023a7421485b505e90006070855f1aca03c4396879d0df21e943a680011bd6041402480f30122023c74b8e7b01ea17141e58e9100a21d540f38e7e820b3a6c8da8e5e81e700043868dea81e30834071c75d1cbd03860008deb01e603841f680f080030fcc0008d6501c3082c2154001885a3a6c1f9803b09ce0dac60f925304061e6c72f8fdf07b607fc07180e11ce20724285812b00a632ac6688395024a187c1178001042a08a48378e970ec21d94042877701da1bd408282c6800310b474d83f30406397c0ff8e710a160e54929879b1fbe32ac30f803b025616842d181c909ce0f6c071879f10261e9438c8fed06d6307c73d854b010608743c8938d0002060a0c4c3bb031110b641b87a50e9a4c7c1068e5e8857179472f43dd877e0ed474d8bcf1d29012e048804b0cb10f6e0ff927d1ce10256105890b012a3a4a078c7131d2d025672f809501e221d46f583d796aa3a5a1e9ce9b0fe6397c89c84fd00a206141e084dd236a1d0c3a587471fe6) (ReplayFast.packedGroup 6 0x294450381af018a0bbc5ef858b0f2a1e343909051046e07a4109806f10a109c6009888684db15b4304426b80020a5c7b8425f852a0a4c735424b82860b1a119c4e10465087633a821c83f712f426381fb128908ee315853906d1068e20681a3078d07861748a5e806b00d43938d81005e37fa0aec8e3068a057201bc91d1bfe00dc73141d18c1624020e2c62b10c907062fc859706a906761f188cb07c906361238a02830b29e4128897682fb1b6c36b8a5a82db1b541af884282cb0e2c85e415d8782475427e804d02b905862e3866482bb084415988830caa18b20acc5a708dd00263b38fdf056e173c0048b2682af011c408829104f63b5a032c7c900c904ae08087630469047e052802881e7008410f827081e3150c46b406780ce1a5c07886551665019e34b80f10caa16ec34e8067031903c62db80f100ce03c4095854301e31a4c34683bd09e2327c2db848f08461a5c34e81ad04a20d6c0be80670836123c21740e1851e0a3402840db8b7604d2049c0010192050c03fc75d1b65009e5bb8b6d16e62d8c4d089fd0f8a48da002c409000a0e9c0138b890445009e21e8093004e01fc00283b503c20eec20b8415201e011c07880db01c103c6000863301b717143444093800a120c2048092804f00142418409004e024e99588e926320e74257815c804f009c20b8954804f00141dd8027076a078447b80c9012600141dd80db076a03c2049c0050776105407080930c6503c613a91ad028636ca065c10311d24c641ce815c812710f4807407f8626105c20a90710746124421e831320e200141dd83a7082e007c013848f095e01fc36080930332032c35a8c5d1675032e18985790195024e002807f08aa1b0435c84af062641c41dd83a708122e2420b8027091e0694049823d2545024e189809307a2032e15588ea81270694187823b012501fe257831320e200142048417003e009c1da83a5091e120c28d845b082601fc0cb80f10bb219c426c861318ba032a078c27f061a0c3c2ee92f50ab624ba03fc8eb0bfe0d3c1554027882e123c00283b50906102403f90b301e6009c30083e30195009e07980f100fe42cc2478005076a120c20481e10dd6124431480270a36238c0ac40f3a0e203c603f848f082a102410682230e5203c4378824508e503c61548f5e819710f4807849103c2009c55c8e2481471e6447483e5263217dc0d2407f800a0e9c10580a303fe0aa483883a5039e13fc2ff84d9054e182c20a848f090610240f0825301a620ec0f183e510b602d40ab83330882056431983ea800b1054247848303c2455c20b8165003e065c0cf843d08ae4e0424884410d7205b430982d9000a0aa497381c520e201fc1058185078d01fe69590010666056431981ff0711001621e8417003e05b430982d908ae1b0435c84af270205940cf819722ae4ac40988415091e00144688273059e41c40b04005887a105c0b68613088212449c0816522ae123c24180cb18ba00a40d3801f05b209d422b86c10d7212bc0cb811f0bd2105420481e1088a01fc2b18215000a07444f3819d0382092c0788e411f6e3ecc7d780f31e55092e7a78f471e92386c78b80f389d21b0a078c0290ba603cc8d0834b0fae1db412f82f304962ddc5b189a10f962c7406280f08497053c4828b7516de2d944d186d70cc613da0e0c197038106760ce81c18472129a002c3df06fe1e6c3e680050382399c0a28eee838346848b38e5c80ff00a40d3801f05b2151c13a85610812078422283c91ffe0f94336807f038246b41ef837f0f361f34553837f0f361f340a28eef23423b520e0c27503a207040ce8143040a36020e0c1c1028a388a0e0c2750bd207040a28f7c838305ac01e90e10722257c35286d102861a0442087210f16214456b8b5c819705b413a843d0882120c20481e1088a070482980cb03a246b46f283f31cd507466f78e631d6a2b74904902c819711040658037123a00fc6ff40cb888a12ac0f0844104ea0514065856903a246b41c1879b0f9a092c8d08ee307e637e2125cf0b07e638120e8c275058607443eb874d12423ba20e8c5e905ed032e0a183c5164a03fc38491ad124237243a585d30ff6032a0e0c43d082e007c0b6861305b2115c36086b9088212440f0856303820f1405b88f683830f1c81a8689028a38920b6c43d088212449c0841722ae4ac420a848f090610240f087290c020f8c06d816d0051067677e8ef91db21d7c766416d816e30643448e25158a2624148926f014a46b47224165887a11620b0c22104a5052e2ff853a81c3036c30585ff0c26120c20b8491088210f400f80290ac213642a380b720e21584807840903c20aa4194864f0192091457582130016038422c8617023e22b447d938f0d4a29c45218a070da2175409f40db8bd2123c24184150922017601481a7143a046c53c8a7d14ea1b44193816c804f009c2cc83f8804f123c23080290bd2120c013811b00b9009e5668ae5004e2b7a02ec345008d00b626384bf193d005e33a83bc802716fc13683bf09ea0e3400a804d23aa092c01686eb0026110424783970ca60d1c3128b1304d6005c02e855303a101763628892802f0a1c362917e8027092c01686eb077e13d41c680170a6a0674267805d040e004a02ec3bf09ea0e3400b800f157d004e1df804d09ea47541c680170496)) (q (ReplayFast.packedGroup 6 0x14dc2048307122e1804194833505ea193a11ac1c11519074e1e185871aee23c20e0c5bf0c1608d40e98543003e13cc3268243083e070443882110c06092c1b383430922108a125c363037a22d405e42438a864734287841e846b08d40e9c5350c9619340e982d105c108d63058235049a092c19f85350a86192c3268243115e0b82121c6710485092e1088235049606b4305824d017a23ac17c9170849706b41268543017a003c199887106a9090e0078354847f164c57a423b81c601fa11ac64b2315087607a8e24837306d40dc897e814710cc0514201928a2ae20fcc5870dae16aa0fbc90d1b3101fe1068d7d002601fa0c5c4411b65016602c843b1b71061e22086431b7d05de93882dc82a31f7c33488e2825b0c9c2fd41278dc6163478040098b760022080c0eb0e3e040208dc14f0cba062a074c4e91f9502f643383ea8153019c2b34019817a059c00c8a8b024e046c096898101d202a454d82ef05da0b9c52d8a27147207ac1228a490762283a054c11b02a2296c17482e3144e28e4305862b231202a20a8ca6b017a059c096898101d200645458463152a10248388a830626120c0628651152504b605480bd14f2123c54e8483082209345498a8314b60a34440411b80322a2c08d84651535046e096860b144e02f408d8000825b05bc53540bd80520064545849101790496197904504c24b240fc8fd10ce204b205ec463152902a654a801908c62a2a00cc019164629ac2a1851d00322a543768a5b107a0ba488d8a268033124401481a701522a7405e8a5b0b02054451c82e3107a2a5409290eb0f2a1e2c00c910d15ae0fc453c415181522a7401480bd14b643ac3ca878b026e054454d82d7030d05460548a9d005202f452d846705de2a54241900f105e2a4a092c483152502f60148125144e046c0548a9d064e05dc0e186f120e20d0c05e8a3905be000205eca270c6a04dc946901b04b607a412a826705fe160c11f81a5141e02f4103823704461d8454d877105da0a7a092c17701522a740148125147205443c3878b0906061e807866b15250496092817720e20ca4524834901522a7401484831526093453c898114d6095c2048a8282a3054480d4177952a119c54d8a6b02c318a437692b4815302a451381610c0a1b8c1ba4161963e123c54a40a9891e0584373802902ee0c4c18d8a490cd22c8c314860310c64ca4054827e82ef2a5408d8489152610c413b8b3082c3123c54a8a5b05d220f20a8c25504c2461c52441418a6a08ea074c11f14f1032e15b8a1c811b0a1c13d829305ed01769cf8a7a804f07fc106820b049a41c41828951049e009c026848f0922154c0a38e131c8a356c71587b51ca9009e0ff820d041609141269071060a093c1898409004e05dc9a68655091e120c248832900ba00a453e81a70d4a29e45038a4314f61b442c380cd029e061c519928d1229017632a805d00a2023406582f50c920b0a065c1431ab9017632a864f0586190c17a4027804e082c10683c70812070c3789071060a2544127848f0906124406588f700ba186407440cb81960672074c34305e601741638a1c804f082c10683c7071e1024122824d03861bc4838830512a2093c19a833706520aa415186550906110c10e842508f2179c1cf857311ee00a453e8027034e1b3c3528a7502a229e45038a330b0e03340c340b99bca0a5470540b58352029413640959066451411a409181ba03a202fc4cf119214ba00ec2e31615002602f859f049e07fc12181f70416024404a8009016a02e415482a3161a058426e801d040209740a18de6817302d4026827503c6017c2cf906d0282356c6a58d5109ba48bc4028767049602e46ae424b83ce10fc6a687751aad05060b084dd0882092c3a7814105ce0b8c02880470cf62d02125c1411bcd08060a08de882c305046fa40b98c8a311a00ece1508e2007205ac5bf00be00361008e548013025410585bf001205240a28d70801307fc12181f70416025405a8441001205140284009801a142c02f82510b3e191426f852b100a0024026906d076a10540c282c3164a0a8c487843b08b22a32006cd931b2a01341da81851b1e003421d8d90816b052404ac1f70416090c0ff844104ea16fc2cf843b01c636ec6df8db91b16142c3218160812307dc1058249048607fc12781e50b7e01343088489092a1054372804d0816061488d805f04a20c34026911b076a0bf4151833101222d441624091823e251a02fc2bd04a207dc02189e1018e07fc4aa8941048607dc0c2820b04a2012405a809104ea16fc2cf800100be4d04151808d22fe139404a805b0a62202440b919b0495017e0fb824304a201242d9850100be17044aa81ff24c6490c2df8043061a0abc128801f058202e2157c3d108820aba186d28d151909f6189917124cd002613e8008820b0fc408242418392126211cc239048103860708902806f0f7c01b41fb899a07ea185c69b11a102a62d680a884b7008412d430788e6136217ec1ad0bf904e609c827e85f70bf442c42f784fa0a5472e427b80a2007413d8286858f0b1c1968a4285eb047c4c2898112da25c42b686d10b0e0f9c34142c794fa17ac53d42c3823e260a15bc11f12dd0a3e49190d6851b4a248754185830a09c43824185830a105402641858b7e103c12782490b3e09c453d8a71030a) (ReplayFast.packedGroup 6 0x3df407a806d087a2c440cd88ed009e091c0d1409d849a025c52282510032059443b826f013a2cbc54b409d813a119c52c409d85d60c8c5524097812e055404e8f09148a10ba04ec14b012f025c126827500620edc04e85270a8603d41238207041a042c0518031148a03dc06f870511fa013c81b805e81472914128801903a600a204ec09d048e0934051809702fa07a42068a4504a2006401488f107860e844fa8872814702740be824701f203d40188155076e140c2068a4501ee068c1e38705215e48142918e2510be04dc051409d81ee084c0be81e3039e091c07a824d006205541db8503081a03dc1e380b716a247449468225013a12240ce40b7848e03d4126840d076e05540188a45026a1c14712847d09122c8405b883d165504d6123824d081a0edc0188a4504a20854114821d026a1834556817e82fb4eb40aac24d148a025c0c388e102fa436452c824702a9061e04b817d02f6061c52290d9031a431c2c38247142506360148325051d061e52290d9218e161c0c6417d84a2006404b802902fa061c2b6904b14a1061e04b817d14be29f4233917921a620f4189833313b6089c0ff904482fb2914128905682f7094400c4165948a059204bc251092a15f404b8495148a09440b283790aa5025e04b80f711250556522825100322a8450640b38ada20f452f4097837600c452280f5012e233c21788db0c1619548ba8435041a2b4405982b0812f025c07a803101ee0edc0b380e30151029e52c8a0d150229dc0bf87971c49025e12386a90062025c106810b0452087407a816701ee037c32792870191025e35481670062037c07a82470452389404b8f7d1f2638ac7c4803b09c2029c8134097848e03d40dd8097148a0cec88d8164815336f46d981f71a9d003e007929c806303dc06f801302aa0edc1da8441015245f40bd8f931b7a3e0c7cb84df0e4a00c4000417b82aa004c2208655049a2e345708b50815309c452280a902cb094446a805c815303dc009844102aa05945708271076a2914126843b08ae2d4405483130002050c6dd81870ed105961388b8c82ab004c22086550297291446d4139891e12444558345041104d65968aaf16c22dcc0d8893882631b7c0be8a5c82270944033857c8217183c0368568821324b431580052311006e081847d07ca4bf41ce81a50036008409c40d980b64a2a06ac10908d9033e14c919c817b020c8a1821a816f280c5288a5714a64abc51f409387e611ea027ce0d1e3e0fcc78e402d8e0e3bca015c29104f23a3200ec2b305620ca40894017826a108a005c17b0555001621e801709e607042df801d00da013c0eb802d005606b400582d908ae116435886b90d82065c0c7819f000a1084320823f1a560b3c15540178382081c00e928d002e2ae4049401d83822a34108823b003a123c05b802b035a005c10884f30382081c1009045066602f200ec43d0906123c0168409002e01b405b8969009e16fc0e084f3019e488c13a80930c6626bc31b8ae715fe26540628585237646b443682ad0039033e02781d70056005c0e085bf0016081c1558ab911c60e22049c02d009e075c1df8211012502de248806d002e07042df800b0842094c28789a90ea501b602781d7005a0efc0158017042207042df800b040e149c12380f901ea105c0368b8b016e101448780ce816f22ec2c3829b21b21124225828b16a21af48228611126501b600b82110382081c9468b510475017e35f8dfa809f084410680c8805b005c02f81c1118e00b424881c10b7e00ac00b8211040e123c0b29045042e02f2016c1c109e600b401581ad0b7e002c0278b5680570704103802b251a005c5a8805f842208ea015c02b0469013e21e82d88057110400b802b0d363d6a015c02b009e070427985bf2746081c185802d128a005c10881c1118e08ea027c331065e08340e08017042216fc0058207082e007c8e680b7009e017c0aa82210295017e0cb819900d900ae34d8017068207042df800b0056473417280ae8057005c2df81c1082e0b342488340802f0704279824d048a017c085802b0de2070c2418017193e0014121402b8b7e093421081c100560efc0c8402b8216017c06a820d049a007c10881c10b7e002c2798207049608d406c813110ae4ac413990bd0a760aac19a80b7009e20c41f0802a849707040c8cb57038213cc64f85150b7e017c0b2838b02160354106800b22ee02cc00b83650555042e02f8245038216fc279810b06ca0cac19481650c2a12a42ed847307fe43ec843410b8026017c122820d049a007c10884f3038216fc103907108461084125819120f242f4085819702b60b6c05b804f0d69092e35d85930b2e177492d4191848a08a410a824d0b7e41c421184210382002c2938af50322067c1b386cd0d62117445d85bd1fea2e2a02fc69b038216fc005824d01aa1b9c00f909920e2064421184210a1a08fc02f843d0ef5035612580d50d360704103928d04ad092e1df824a81ab0704103928d01aa095e8388a8c81ab13cc0e085bf040e093400f928d048a0834108800b0616251416a82d30c021b0419a80b7009e1dcc121842101aa125a125c4f3038216fc103824d003e002c0168945061641c4979415589e614dc0aa4201a446180410042438b7e094c0e090710d360c4c3788305003e08442798527210a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc6dd84e9000636cc01c931f0e861d2c3a387451fe61c5c40986f9088236fc0248db70c86341465383b51b69001e00380588093000c6d981151b6a4c7c3a286f909d203446df403b87e22c5a003c18b0007000c0598dbc80070dec0018db303fe1d746be400380fe36ec6d982130006157c2278db707da0e143cd87a51fda1cac0038dbf00760c14022403b87da19ec04d4007800201249a090b303ce011413a8da101fe21ec08e8d9902ce2122001cdb31b76362c6a78093042a159447e850b0392139c5d988370f361e743d38fdf1fe61be40018db520720e6c21b91af0c4218742c285a31b0a4c9c3b180850a920f6404c865f0215000e6d98d4f106e1e9438c879b1fbe36ec6c5803b0426024c10a856511fa142c0e480a90b42168c8a0863d0c72190c6df800100ca01140b593910006001c05f8081035e04f407881f080cb000427f838f1b662ecc1858da101fe01948f88db680cb3fcc01d84e706d602142a48c2b07b2042c862865f00ca0fea054cd8b1b76142c3ce86f91b66139c2964093829a36cc6a78d990a96030403f8dbb0106139c2b288fd106e0ea437b80a901261e6c3cf85a302d605a47f6881304364e34061865d20150306060814d9b3236cc6a780830076139c2b288fd106e1bdc05480930f361e7c0a78fed0e2a086c0618b528183159447e8db3250235f40ff8d8b1a9e3664041854b1b6600ec273836b0aca23f40608213029a086c5c2823105e606e41169015162a0114054879b0cee059c0f78343054636820dccd991b66353c041803b09ce159447e883701521e7c0a7871516a6024a0a6c4e71781030610682031af90136000843b088201346dc8dbf076a1b2c6da40bd8a6a189c32b4087810e15ac04ac0c3029e053404a40ab818a29ca050d0690fde20ac33387ed0efe1fdc36983491a4e461c0a793b90cba213c05086810b92073405580bd016101de06f8076817b030405e41278c0602cc09341b591222b1a07ac1a901e904c62cf8130821f1a6c087406780ce478a0acc15902fd005e2dd8016835b0cf460882951cc502ae1a680c3015506961249204834739a41198e5a801f003c0dc4017801e005a092c00f127d007e00f81248343007c17c40cb801e032a0cfc00f04c502be00780ae833b003c582419b801e13120ccc00f08fd033600780cc82eb003c0ba4197803e25120c8c01f1131051e0078146831f003c4b1418d801e225a0c3c01f0c5d06060078b5882ff007c303417d803e1dca0bdc00f04a50596007898482c7003c4b7415d801e25fa0abc00f12e50556007898282a3003c4b8414b801e25b20a0c00f12f104e60078974826f003c4bd4135801e107a099c00f084104860078976803f003c00f40c786563f440d5402d818e0f52015c885005600b2022c0451b61044e06f801882170dac824883681bf042c536811306ae49cc128897508ce29a4207824914c2037c248811e81bf25d453680df070d042e0b185bf049e180c305812104a2042a090c5bf12ad044e1278a4e818f00141114077801e108a02fc0050425013e0ff812f10b501160a280468087093c0908113018e040c2df8077026618e4374851d20fe195402182491eb201141e081fd0b1e16fc2dd804f00be2c4439f870124f104ce0908133172e03da099c11308160944037813301ee2a14095898282670924089840b0206094423f806f17be1e5439089d3127e03da090c0c7049e23cc06385bf0b82093c081851d1eb202ec39140c78ade031c09080f782062a5c52c86db04a201bc08988f1081603da090c56f04a224fc089840b0ade0814081830d0ade031c0378b5102422e5c095c1b7207e2142090c4671509044e08188db0b7e255c081c1032272094420a927f002613f4260804d049e195424884b1091e0ddc09c818102b9040e2df84150206093c9398f590caa0744939410b89220eb2081c415081e093c12885bf041609244aa85bb02063894530410384a20f24527897514c628140da80f9813e247c99240f794b225fc3508a80819f19ec06740f5814a44da078c34d025503be42d82a3026503a6284850b1e51037e06180c5155502de151909a8167019c0f640a785c60b2204ec1570342000414b82811da9025e14e800080db13b407440318242048c37f400f801e027441e800f0062291453b400f814e0274036824d0226025c5228495016602dc869872301e21f5446b800f028102de189815110c500c6089803101ee000407a814311f9029e036860302f6052c05b8a45081a02cc1268113006203d412380a6816f02cc41e809c81670274036824d012e291424a896121a60c8457b409d849a291452c824d08ce2974036824d08c609dc52a406d812e0274059806d05d22872059c06d049a2942051c2e914490276036824d148a2462036c097049a29140368ad304a200645128a2b192a161c12389fe80db09345228251003201b4051809d0bd207841748a59036623d43538c948147094400c856d03c1027604b824d00da23cc0b7839280db09340898031148a03dc036809d1b7a3e5c7be931501f203bc0188113043a03d4206847d034a040c275824d148a094406f824702de2a34379813719ea129c029804e813b01b4128816502de154a036c25100320934522806d0166415a036c09d0c72093408980970062291407b80df1b7a) (ReplayFast.packedGroup 6 0x84432a810920e2253c182848f08821244241802b081200fc00d8075111e0b7c519402b891e34dc97a8075008a00aa03ac057019639148d68e0880e738ac72c8e091c8a356c14991f4801b0f04105807501b6195401f8073035a203c006807f07e60c1405c407f926200fa039c3c1041601d4088865514520acc01f830500e600dc7318205034501d601f807507820cf43238649235a3eea03ac3c100e600fc19e8075235a3aca03ad1ef040a39d4285869080e7051401fc03f00de01ae3ae8020807f01bc0108001007e082c06d8ef309ce0e0c3cd879d0f4e1be410282111d923bc4285908d02220eec7758687087a3bba032c08d04ea0bec11540518002191c0284061a40a084a02ed18704aa0ac202dc22f00850026004805c8033002400c405780121b12026c009015d012e004819c809300240cd40458012154a021c00902f500f600489d6807700245744039801204d201ac00915c500ce0048aee803f15b408f8164801f05f4169400d867a097c788400980660924127859f022610540068a531406055c52c8a51036e003c4ad818f00121fc488b849514bd003e0ab81b70e361c7c3e187f112ca445c2448a5e801b167c0898415001e00cc124824f007200a401a8a8102ba283453b80090f26003424a88f1139e028c54c801f0b4a291a006c00f06c22f7c1ac86d5152e0c4c0938a988013167c004800d0b761c7c3e3913710a244a487e83f112ba0eaa01ac035006609240218763007a052c0a0803b2181010e370859f022610540078e3e807b00f40a4883c807b1b842cf8113082a003c01982491cca274a01dc1e9009100e62cf8113082a003c0198249049e16fc01d803d0086011401c871f12b6029439a8704808b059c54088c1141a231453b819f0b1603d4039871b20a21f0c8608d85225243f4299854f011202540c9404382ce010c5068a99033e238439c404382ce1b848258a7d1426047c0668edc807b059c2cf8113082a003c019824913a61c7c3f8879321d63154124803313a61c6c828859f0226317401a8415001200342df85bb1502283453b819f013e43043f18d5b079a15c491740398fe2315201ac59f02261054019824f0b7e01bc0218029006a00e401dc15d21a6412c233831302ca049c0aa40398b7e093c019859f022610540378043005200d40cc824913a61c7c3f8879321d600e439a8f59150e2a644ed812a8073066462a80f6806b294c0ab8a5914a203148b480e514be1b6439a8a5c8067102c06f400d8b3e044c0198415006a16fc2dd803b001a00f401985bf0b7600ec006840b082a00e400485bf006a016c7ff824f008a01240f483f1019206d498f87431fda086c8e0932505e62a0424a8a530632434a01cc5bf0b76011401c403b806a037401d40498b7e00241094033806601140484033806a16ec2df80d9008a10642df83c700660692022c0350b7e010c0818c5d01be0f04004803d1c861d74703403d823e067c233846302aa14f409b40358b7e00d406f804302062aa420580430052040c037812114ee29c4428871f0fe2119c8af8a7b0e6a29f201ac009007a06142df8045006a381c2f28e42808b16fc2dd8fb90bca3c3201ac24f14a2092406f8415007a102c0c285bf0b3e00d477f938f140e29c4090800f0a9203e201ac0350b7616fc2b4859f0406409c6c3879f0702204c76982290b2a3c1a01ec0df030a024201dc59f022616fc62e80430b760f1c025805b00733e4c0a48de080670ff42f0900f0ae612bc2e081328043008410880028043001c0228ee900063dec9d080b31efa00ec0268f770072388c02482051e3a0004010803d045e427402b80331ee900867bd80490a920dbc9d081c700024a0c3a18fed0e82170c62e804302f640940de80210116023c799907705e609cc2ac928d0a8a0cd412b4039809a000c003804501663f3c7be8f770a9200ec77493a11ef6081492c8105271e109c78e87430352142c7ef8ff31856453c428803922061882026c03b000e000c022804d1e6602cc7be854b0986388c77493a11ef606247ba850900730db401c820524b23c743a1805704823fb47ef938b03e6170c84480fb056a33a2026c007008a3ba400184c31c4600e49d08f7b0be208a478e822f0a16427402b80608077001c001804501663df47748f3b0076130c7118001050a40b43a18fdf009a3ccc2f882291e3a08bc310806183123dd2026cee90986388c0598f7d1e760004142902d0e864e847bd81c70a96081478e850b009a1d9c1b885d301aa415417990911e65016614280008077001c79d8003008a3ba49d08f770076388c0ca8f3300b20a0c01e800080b3001c711874318ba001c7bd8003008a02cc7be8043003216842d180490a920dbc77493a1038e33047f6874120ee207c66d85d10b9a09641178f6700c205ec38d833501ce058a01dc007008a02cc7be8f770a920dbc79d8ee927423dec0e38cc100723f3c04280590e861d2c3a38ff30e2e204c615803b015a33fc8158575018a196c0d480eb0b4616848a7871b00c214242e6874080b34c7c774404d83123dd41b685090e82172418840498a16081478e40458416000a003c0750007000c6d980451b7a036c889806b000e353a022c0031b6601146be804d03fe362a022c0031b6601246a7807f1b7613a42208dbf0c860c1406780448093)) (q (ReplayFast.packedGroup 6 0x1ae00f827500b323cc0004049803e010c109822f03aa07d413a833f05e601241a28037034219540bc81be806f001c58080031de23bcc76884dd0a9608643ad87570f5e1e8c37c80371dd212ec1c14037800e3bc41da8eeb194e4e1c088843f1ddd00c600380031de23bac07e8eee803f002c017804303fe0a8c0f2807f055205bc00ecb5100030264000400b8192001e0eb801f003a001c0058c5c803f00dc00f80130e4e023c0018007000a1d746d18dcf0c8e1e3a00fc0b303ae00dc0478003003a09d400381c700ca3f340ec87430e963fb400c80590c9e224c0da9063010647041178043066e0cd401481a7029e007c45b812100620272030d11b11b501660eb8037042600740ea807280a31534089404783aa00ca01dc48f14dd0076017808f003900e639a907f24a9007600e8007006e000c1488d62803b09e402c40078072110401c8007011200ba003c0390882075c01d80b30072004c152827500da076c3a4877d003a038c003401d806e004c32a81d7042600641898275010e0d5c1948335066e09140148033034e161c02382e702aa292c54f80c30da20072023c2f1028a0142020c019026204e45188a4f14da06bc8b59244807300dc3ae905b000605146b4403780d600bc01c806f0056011c01c83c1007201bc015806b005e0cf4002829104f2081403882ed006e018404d809f1d0639bc020873e81372b244054037807201bc015806b005e0bb4102833d000a00da038c03900de00ac03588f30072150c39a806b040a01e40388f0502c215140ba40718072150c31c806b005e01bc01580378522036c0eb80370ad20a0c3a286f900e202842f240719bde3acc3808e74807301ac017806f007201c4003918f067901c601c806b016600bc0378071008e0004010829709863dac2f24071860a00e6035802f00de00e40038441067900e605981d7007208442b4803700de0a0c3a587a301460084038809a814701ac184403980d602cc017806f0072011c000802104d60a5c1018e208073084401c86ed0036015621786568073084410286550c0601ac01780430072426c8a480a300aa026a01cc94d0071028e05981d70ad201bc01b82830e961e8c05180710041028e0358077125a240204dc06f0135011e1458046813f075c1a9888c80d701ac1e0806b042201bc0158275040a0eec8d6809e814325f4083894a813f0284324809e81430514759406b80ee123c0359071048a0cd40198a61003200a45379135027101ae108911b00de02845a8806a8143446c10289de813f03a4348409d869a030c080409b8bca0082038c91b162100960618587069a1b4418f802501d61c6c38e90510efe0434058882b046e048c04d4025863e030c2c3834d0da201c401287650f0e210409f82370137213414440258e6603b409d8024812718440174053848a00ce049848f1426024c02180530c7600bc248809b140e00640a580330051026e04980430036284204cc1430055024e0218093141a28140b084631415024e0498a0c80bb197402e409785c6029c8c9867280bb01742f4907c80a7014c5098097091e283204bc093140a150c39a816100a6118c55a40539402025c00c8053141a197404981b3275e0c4c84a8a0680a700a450080970032283418f889f1136014c0a540978032025c2b68a06812f1b44500809709221a0c41f881d029628142048099126a16a204cc0b5140d025e1899070812b0cd4017409388ce2842048d11b005d023e0a480e2811b150c08488e700d3150c106820704222b441b9806916f1022e05a8a7a81130cf404b408780962d42029c14f0da21cbc0294085a57605da040c1870a4901fe09780ef01a6065a03ec337005d01d631d802e808f0a44023407380860ca411c4065855602740174063825205fa030c06106563172030cc5d02b606ac357830f031a3174122815b03561abc1878bdd018e4ebc0b88061011e07ac134802f0c02203c032406198ba056c0d586af061e09145ee84c7037a018c62e815b03561abc187808f0076409402f403d8776149201dc859006b0acc0174033864e19fc2b68841120d00be039802f02c606bc019803b0812044a019c073006a0184017816307ee013401e8483014a00cc44087e50e3e44da039ca1d005e286c2048a1f02c601cc0528061035202aa039c301005d0186017848f1455014e02981171005015e83f80051e5d014e83487ef0cce06dc0508119004900be57b802f00ae01ca017c02f005228940b1801920d21fbc3338489024e288c18980cb179100be0298a1902c6059c017806080e728940b1801920d21fc440e805314321b748cb8061848a27fa029ca2506ae2bdc02d89ff107a285495e8463144100be00c8587144a06dc834911510c21fb43f88d79218e207426e80190b0e4144419805320de152c0e5877f005e01cc3768a250dba00a44518a2b0b12054c0309155021a0c4c1444073824e0ce4014401d8cba053c1a4801d057e0aec07692ca803b19741a4807d003a1e2415c918680c320cc0298083005e021a015c03f000500760d4811a8037009c3788245038641c418281090036007483f82130caa0184253817308820f1c0a3864e803b006c0849071129e0c142478013000a01cc00e903b011a12440154073800a004c221402b80ae032c039401b8422195430581c30de2) (ReplayFast.packedGroup 5 0x8c06290a9092a02ea011c0b3015200fc137831d006d008600780b300b6421400c80a9015e01c402185a10045001e00780b300b6195439a85a700ae001c0068021005a00fc02c804704fa2372010c05b009645241b9805f0bba02e403c817c800f1cd431c80b3006201c402184dd00ee1bac11180bd00420b2c00380510a121bba018c1df001d00b604c8a2e8047006446d8a4f146204e4536848f09060774537865b14cd003e016805b001e004c1068005040e00c400fc02b00e6007400f93210f363f7c31080228063003c10380050026016c022803116a202bc04e809f1221003e0168001005a016c022803d0062021c5a88213015e027404f804100fe01ac0078083076a2442022c045000200b2011c3b9000d003e05f8023001d0116018805b16a202bc5464031818e00b601e802d00622d440364031805a00c2020c06b03fe027c051807f013a02dc1068823009e02ac04080228067010c2b68a60805b00b41068090805b00f402d8041091e00b4031803300ce011402140338032011c01980b1042602b40f48a4f027228c404b8a6480c7010408492b880834c5402d80912572081c0349149011203040af403d80c6010401f8b510082036c108820b040a016c04e809f00f602ac04d80b70046061c01e4041842208141058a4f0362018c9398a6d00e2236c2478a6f08ca2994946804104aa190c0328483062605b4533406384220242018c05b015e4212010c6eb017a18e40398021002601bc32a82cb087e00c2030c84b00c500560a28649002900be030802e806700cc042802e818f0de4017405d80ba00ba027c04f005d031613a810e8183166c01940bf83f600ca05dc2750fbd02e613a80f3006502de16e8032816b4c740174023804600ca058c23d006502be5768032815b45bc01940ab81a600ca054c27511e5029e11783028147035c01940a1845e060204fc12f005d02760198265005d026e94c802e813309d450a408984c200ba041c2a7005d01fe0f2802e800f001c7754073800e3ba2038c0071de101ae0f1802e80b3001c7734049800e35f2021c0071de500e600382a0803f001c764401d800e3bd200ac0071cd1003600a803f0086081403c800d003a1cd432a85a7068a0cfc10f81c509221c8c00f85dd080202ea00fc735067e195401c82210776056200ec00d002a23cc01f400d86f20054102804300f200fc00682a516a209940fd800f0c26008a00ac0150e6a016400a8735001607fc02181e5054601fc00e4015809207fc00f827500864d341e3806b0caa487c859801500e202dc8a4800104ea47c447b831680e3169c32a80390b624bd2036c0e30005))) (q (q (ReplayFast.packedGroup 4 0x1483880950052009c029831300ea006c00681a70026001c037800a800f006436885870056001c0fc898f0c8a18fc2b681831485004e00c81550116292a006c00300a600140019071012a00a403a81a7003204e44588a410cba053c01240078032208440c881b0e421dfc4158fd500ba0542002c007000a0574233800f02a900160018007041a001400680530032161c2938d791532000c00c86d100a6161c002820d0a4e005c0078a97151a2b442d5929f146e2074021801d0cf2083a007c003000a150c493400d800601f401a4007800e05740488124800f000c029802f002e02440038a8d08ce003c0ff807f001a2a7c03e86e70126064434f400f8006003454f807d0169003600c81af0b0e32543824007812200bc546800703fe4a3494f8000800f2a5c00a80008007003c001820d040e001c2a180050026016c054801e800f000c002820d001e001c05488db003a123c37d4007800608441068007011e0122003c00f011a00b2001c007001a003c054820b000202a446d8003091e29bc527932f0df60d740a1876f00710036007800703fe082c0598655276e008400680010e6a003c01681e106e6243c09680288043077c0364007800e003c0598021001a016c054803f00b2084c023804b0046123c204804d11b9008e054805901c2) (ReplayFast.packedGroup 3 0x2cc01380330031002e001800700360d44002400780ee0014003801100ee002c003c00300ee001c2a181610e6a2a642318a8e800f003400380050022001c005800d91b6001e0018007275e00a40968004800f0014007800d000e00460ff8a8d251a27a4000400f801a001c005c00b000a081401f830d13d1003646d800780060014006820d06ca001c28e938904160d8c00b86550cae0f1c05e921f0806014c0508011014e0182006c003000e150c1b2851d0a8a002c002803f05be28dc2318a34800f000c1b2800f00a90016001800520e2014c04a831300ea123c014800702ca2934061814f0946029453e40078006)) (q (ReplayFast.packedGroup 2 0x1c2478019000a41c4189800102ca1b44005883f103a014c2c380090b51002e001848f02ca006c0aa85eb0032132c004c56d0241000600180070016001400d848f00122a7c17680008013002c00c86d10002000c0d7800700161024002801b091e00641768009150a05242ae400b800e00ec0058003000e) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27514 : (runProg 6 (evenMask 217) (s27514,get4 s27514 0) p27514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h36 h44 h74 h84 h86 h88 h92 h102 h104 h106 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z999 84),(R (R Z5315 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2007 104),Z6090,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3002,Z6908,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z199 1),Z4140,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1294,(R (R Z5393 u22 22) u86 86),Z1294,Z1294⟩,⟨Z2347,Z6228,Z2347,Z2347⟩,⟨(R Z3200 u46 46),(R Z7096 u74 74),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u1 Z415 1),Z4496,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1480,Z5606,Z1480,Z1480⟩,⟨(R u113 Z2577 113),Z6547,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3326,Z7255,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4796 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1735 u36 36),Z5833,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6754,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3591,(R Z7654 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R (R Z5334 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6122 u74 74) u92 92),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3035 63),(R Z6971 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z249,(R (R Z4258 u22 22) u86 86),Z249,Z249⟩,⟨Z1314,Z5420,Z1314,Z1314⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6347,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7118 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4592 u102 102),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1512,Z5707,Z1512,Z1512⟩,⟨(R u113 Z2635 113),Z6599,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z7342 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z4874 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,(R Z5957 u74 74),Z1796,Z1796⟩,⟨Z2860,(R Z6806 u92 92),Z2860,Z2860⟩,⟨Z3637,Z7697,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1167,Z1167⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6158 u74 74),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3082,Z6995,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4297 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨(R u113 Z2527 113),(R Z6453 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z7160 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4640,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1550 u86 86),Z5752,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u84 Z2692 84),Z6707,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3467,(R Z7576 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5082 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1857 104),Z5994,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6833,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3675,Z7774,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1262,(R (R (R (R Z5373 u22 22) u36 36) u86 86) u102 102),Z1262,Z1262⟩,⟨(R u44 Z2248 44),Z6194,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3137 63),(R Z7042 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z354,Z4368,Z354,Z354⟩,⟨Z1398,(R Z5555 u102 102),Z1398,Z1398⟩,⟨(R u49 Z2544 49),(R Z6488 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),Z7224,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4724,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),(R Z5793 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6733 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,Z7622,Z3539,Z3539⟩⟩,⟨⟨(R Z889 u22 22),Z5136,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1913,Z6035,Z1913,Z1913⟩,⟨(R u113 Z2953 113),Z6881,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1006 84),(R (R Z5319 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2061 104),Z6099,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3006,Z6915,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z213 1),(R Z4156 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R (R Z5404 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6246 u92 92),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3208,(R Z7101 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z426 1),Z4546,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,Z5630,Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z6563,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z7270,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z739 15),Z4813,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z1753 106),Z5855,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2824 63),Z6762,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,(R Z7665 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R (R Z5338 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2102,(R Z6128 u74 74),Z2102,Z2102⟩,⟨(R u127 Z3050 127),(R Z6979 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4266 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1332,Z5462,Z1332,Z1332⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6409,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7125 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4605 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1527,(R Z5716 u36 36),Z1527,Z1527⟩,⟨(R Z2668 u36 36),Z6623,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3418,Z7353,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),Z4892,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z5962,Z1809,Z1809⟩,⟨(R (R Z2883 u24 24) u40 40),Z6812,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3644,Z7710,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5360 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2192 44),(R Z6163 u74 74),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u44 Z3091 44),Z7006,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4302 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1366,Z5531,Z1366,Z1366⟩,⟨(R u113 Z2531 113),(R Z6459 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R Z7176 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4680,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5759 u36 36) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),Z6714,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z7589,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5086 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R u49 Z2921 49),Z6842,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,Z7816,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1273,Z1273⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6199,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u127 Z3154 127),(R Z7050 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4408,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u12 Z1406 12),Z5563,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2548 49),Z6494,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R Z7228 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z682,Z4757,Z682,Z682⟩,⟨Z1659,(R Z5805 u102 102),Z1659,Z1659⟩,⟨Z2761,(R Z6738 u74 74),Z2761,Z2761⟩,⟨Z3559,(R Z7634 u92 92),Z3559,Z3559⟩⟩,⟨⟨Z917,Z5146,Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z6054 u92 92),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,(R Z6888 u74 74),Z2965,Z2965⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5325 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2065 104),(R Z6106 u74 74),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3010 106),Z6929,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4176,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1302,(R (R Z5408 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6302 u92 92),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3216,(R (R Z7107 u74 74) u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z450 65),(R Z4560 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,Z5659,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6571,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z7292,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),Z4823,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,Z5864,Z1782,Z1782⟩,⟨(R u127 Z2840 127),Z6773,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,(R Z7677 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R Z6134 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),Z6983,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4275 u22 22) u36 36) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1338 u74 74) u92 92),Z5495,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6414,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u127 Z3249 127),(R Z7131 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4613 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1533,(R Z5724 u102 102),Z1533,Z1533⟩,⟨(R (R Z2672 u20 20) u36 36),Z6663,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3455,Z7422,Z3455,Z3455⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5073 u22 22) u86 86),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1815,Z5980,Z1815,Z1815⟩,⟨(R u88 Z2892 88),(R Z6818 u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3651,Z7739,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,Z6172,Z2230,Z2230⟩,⟨(R Z3119 u92 92),Z7024,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z335 79),Z4320,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1387,Z5537,Z1387,Z1387⟩,⟨(R u113 Z2535 113),(R Z6470 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z7190 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4696,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5777 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),Z6720,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,Z7596,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5104,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z6023,Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z6853,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4036,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1286,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1286,Z1286⟩,⟨(R Z2318 u46 46),Z6204,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3165 127),(R (R Z7056 u74 74) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4436 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1416 u20 20),Z5581,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2568 113),Z6526,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),(R Z7235 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4787 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5812 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),(R Z6745 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,(R Z7641 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R Z940 u20 20),(R Z5161 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1934,Z6059,Z1934,Z1934⟩,⟨(R Z2989 u42 42),(R Z6893 u74 74),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1045 u22 22),(R (R Z5329 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2076 104),(R Z6117 u74 74),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3019 63),Z6960,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4188,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1306,(R (R Z5414 u22 22) u86 86),Z1306,Z1306⟩,⟨Z2401,Z6315,Z2401,Z2401⟩,⟨Z3221,(R (R Z7112 u74 74) u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u12 Z470 12),(R Z4580 u36 36),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1504,(R Z5675 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2624 113),Z6591,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z7331,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z4855,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R Z5882 u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6781 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,Z7688,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1156 88),(R (R Z5349 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R Z6140 u74 74),Z2135,Z2135⟩,⟨Z3071,Z6990,Z3071,Z3071⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4282 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1344,Z5510,Z1344,Z1344⟩,⟨(R u49 Z2518 49),Z6446,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z7144 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4620 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1542,Z5745,Z1542,Z1542⟩,⟨(R u84 Z2688 84),Z6671,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3462,(R Z7567 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5077 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1850 104),(R Z5984 u92 92),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 Z2899 104),(R Z6823 u92 92),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3666,Z7766,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z113,(R (R Z3986 u22 22) u86 86),Z113,Z113⟩,⟨Z1242,(R (R Z5369 u22 22) u86 86),Z1242,Z1242⟩,⟨(R Z2237 u108 108),(R Z6186 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7036,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4348,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1392 u92 92),Z5541,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2540 113),(R Z6483 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z7217,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4712,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),(R Z5786 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),Z6728,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z7606,Z3521,Z3521⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5116,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1896,(R Z6030 u74 74),Z1896,Z1896⟩,⟨(R u113 Z2943 113),Z6861,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4048,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1290,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1290,Z1290⟩,⟨(R u110 Z2328 110),Z6222,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3182,(R Z7067 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4458,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1470,Z5600,Z1470,Z1470⟩,⟨(R u113 Z2573 113),Z6536,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,Z7248,Z3320,Z3320⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4791 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5824,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2801 u86 86),Z6749,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3577,(R Z7646 u92 92),Z3577,Z3577⟩⟩,⟨⟨(R u84 Z952 84),Z5184,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2001 u40 40),Z6067,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z2994 106),Z6904,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1000 84),(R (R Z5316 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z2009 104),Z6091,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3003 106),Z6909,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4152 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1295,(R (R Z5394 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6230,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R Z3201 u46 46),(R Z7097 u74 74),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u1 Z421 1),Z4498,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1481,Z5607,Z1481,Z1481⟩,⟨Z2593,Z6548,Z2593,Z2593⟩,⟨Z3327,Z7256,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4797 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5837,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2806,Z6755,Z2806,Z2806⟩,⟨Z3593,(R Z7658 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,(R (R Z5335 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6123 u74 74) u92 92),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3037 63),(R Z6972 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z256,(R (R Z4259 u22 22) u86 86),Z256,Z256⟩,⟨Z1319,(R Z5422 u102 102),Z1319,Z1319⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7119 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4600 u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1513,(R Z5711 u36 36),Z1513,Z1513⟩,⟨(R u113 Z2636 113),Z6607,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7344,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),(R Z4875 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,(R Z5958 u74 74),Z1798,Z1798⟩,⟨Z2870,Z6808,Z2870,Z2870⟩,⟨Z3639,Z7702,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1181,Z1181⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6159 u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u44 Z3085 44),Z6998,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4298 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,Z5517,Z1356,Z1356⟩,⟨(R u113 Z2528 113),(R Z6454 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z7170 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4644,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1551 u86 86),(R (R Z5755 u36 36) u102 102),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u84 Z2693 84),Z6710,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3488,(R Z7577 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5083 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1860,Z5995,Z1860,Z1860⟩,⟨Z2912,Z6836,Z2912,Z2912⟩,⟨Z3680,Z7805,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4014 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1264,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1264,Z1264⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6195,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3140 63),(R Z7043 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z364,(R Z4386 u102 102),Z364,Z364⟩,⟨(R u12 Z1400 12),(R Z5556 u102 102),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2545 49),(R Z6490 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),Z7225,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4726,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1646 88),(R Z5794 u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2750,(R Z6735 u74 74),Z2750,Z2750⟩,⟨Z3540,Z7631,Z3540,Z3540⟩⟩,⟨⟨(R u84 Z904 84),(R Z5138 u36 36),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1918 u102 102),Z6036,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),Z6882,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5321 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2062 104),(R Z6102 u74 74),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3007 106),Z6916,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z221 65),Z4160,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1299,(R (R Z5405 u22 22) u86 86),Z1299,Z1299⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6248 u92 92),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3210,(R Z7104 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z446 65),Z4548,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,Z5646,Z1495,Z1495⟩,⟨(R u49 Z2598 49),Z6566,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z7281,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),Z4815,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1758 106),Z5857,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2826 63),(R Z6767 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z7666 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R (R Z5339 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2104 u42 42),(R Z6130 u74 74),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6980 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4270 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1335 u74 74) u92 92),(R Z5465 u36 36),(R (R Z1335 u74 74) u92 92),(R (R Z1335 u74 74) u92 92)⟩,⟨Z2454,Z6410,Z2454,Z2454⟩,⟨(R u63 Z3244 63),(R Z7126 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4608 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1529,(R Z5721 u102 102),Z1529,Z1529⟩,⟨(R Z2669 u20 20),Z6626,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3420,Z7356,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z761 15),Z4894,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,Z5963,Z1812,Z1812⟩,⟨(R (R Z2884 u24 24) u40 40),Z6815,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3645,Z7731,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1218 88),(R (R Z5361 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 Z2193 44),(R Z6164 u74 74),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3099,Z7007,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4306 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1381,(R Z5532 u36 36),Z1381,Z1381⟩,⟨(R u113 Z2532 113),(R Z6460 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z7177,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,Z4684,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5763 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z6715,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,Z7591,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5087 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,Z6018,Z1873,Z1873⟩,⟨(R u49 Z2926 49),Z6845,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3688,Z7852,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1282,(R (R (R Z5379 u22 22) u36 36) u86 86),Z1282,Z1282⟩,⟨Z2295,Z6200,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7051 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4426,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,Z5572,Z1407,Z1407⟩,⟨(R u49 Z2549 49),Z6495,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),(R Z7229 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z688,Z4764,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5807 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2764,(R Z6739 u74 74),Z2764,Z2764⟩,⟨Z3560,(R Z7635 u92 92),Z3560,Z3560⟩⟩,⟨⟨Z935,(R Z5152 u36 36),Z935,Z935⟩,⟨Z1923,(R Z6055 u92 92),Z1923,Z1923⟩,⟨Z2978,(R (R Z6889 u74 74) u92 92),Z2978,Z2978⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5326 u22 22) u86 86),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u104 Z2066 104),(R Z6108 u74 74),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z3011 106),Z6930,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4178,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1303,(R (R Z5409 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u110 Z2390 110),(R Z6304 u92 92),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3217 110),(R (R Z7108 u74 74) u92 92),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4568 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z6578,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,(R Z7320 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),Z4825,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1784,Z5868,Z1784,Z1784⟩,⟨(R u127 Z2846 127),Z6777,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,(R Z7685 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1142,Z1142⟩,⟨(R u106 Z2110 106),(R Z6135 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3062 127),Z6984,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4276 u22 22) u36 36) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1340 u74 74) u92 92),Z5497,(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R u49 Z2509 49),Z6438,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z7134 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4616 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,Z5730,Z1536,Z1536⟩,⟨(R (R Z2673 u20 20) u36 36),Z6666,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3456,(R Z7424 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5074 u22 22) u86 86),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1817,(R Z5981 u92 92),Z1817,Z1817⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6819 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3661,Z7742,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3911 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5365 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2231,Z6174,Z2231,Z2231⟩,⟨(R (R Z3120 u92 92) u108 108),Z7025,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4332 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u92 92),Z5538,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2536 113),(R Z6471 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z7199,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4700,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5781 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),Z6721,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,Z7599,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,Z6026,Z1892,Z1892⟩,⟨(R u49 Z2932 49),Z6854,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4040,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1287,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1287,Z1287⟩,⟨(R Z2319 u46 46),Z6210,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3166 127),(R Z7057 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4448,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z6531,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,(R Z7236 u92 92),Z3316,Z3316⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4788 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5814 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2776 u22 22),(R Z6746 u74 74),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3572,(R Z7642 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z941 u20 20),(R Z5163 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨(R Z2990 u42 42),(R Z6898 u74 74),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5330 u22 22) u36 36) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6118 u74 74),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3023 63),Z6961,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4253 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R (R Z5415 u22 22) u86 86),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6339,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3222 110),(R (R Z7115 u74 74) u92 92),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4581 u36 36),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1506,(R Z5678 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2632 113),Z6594,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z7332 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),Z4857,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R Z5906 u92 92),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),Z6784,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3632,Z7689,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),(R (R Z5350 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6146 u74 74),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3073,Z6991,Z3073,Z3073⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4290 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1345,(R Z5511 u36 36),Z1345,Z1345⟩,⟨(R u49 Z2524 49),Z6447,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7149 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z567 12),Z4628,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1545,Z5748,Z1545,Z1545⟩,⟨(R u84 Z2689 84),Z6702,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3463,(R Z7568 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1851 104),Z5986,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6826 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3668,Z7767,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1248,(R (R Z5370 u22 22) u86 86),Z1248,Z1248⟩,⟨(R Z2238 u108 108),(R Z6188 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7037 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4352,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R Z5545 u36 36),Z1393,Z1393⟩,⟨Z2541,(R Z6484 u92 92),Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z7218,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4713,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R Z5790 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),Z6729,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z7609,Z3524,Z3524⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5125,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1897,(R Z6031 u74 74),Z1897,Z1897⟩,⟨(R u113 Z2946 113),Z6871,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4125 u22 22) u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1291,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1291,Z1291⟩,⟨(R u110 Z2329 110),Z6223,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3195,(R (R Z7070 u74 74) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z406,Z4460,Z406,Z406⟩,⟨Z1471,Z5602,Z1471,Z1471⟩,⟨(R u113 Z2574 113),Z6539,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3323,Z7249,Z3323,Z3323⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4793 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨(R (R Z2802 u86 86) u102 102),Z6751,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3578,(R Z7649 u92 92),Z3578,Z3578⟩⟩,⟨⟨Z961,Z5189,Z961,Z961⟩,⟨(R Z2002 u40 40),Z6071,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2995,(R Z6905 u92 92),Z2995,Z2995⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5317 u22 22) u36 36) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2010 104),Z6094,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3004,Z6911,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z201 1),(R Z4153 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1296,(R (R Z5395 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u110 Z2377 110),Z6231,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3202 u46 46),(R Z7098 u74 74),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u1 Z423 1),Z4500,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1482,(R Z5615 u36 36),Z1482,Z1482⟩,⟨Z2594,Z6558,Z2594,Z2594⟩,⟨Z3328,Z7264,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4798 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),Z5853,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2814 63),Z6756,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3594,(R Z7659 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R (R Z5336 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,(R (R Z6124 u74 74) u92 92),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6974 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z262,(R (R Z4260 u22 22) u86 86),Z262,Z262⟩,⟨Z1321,Z5426,Z1321,Z1321⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7120 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4602 u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1516,(R Z5713 u36 36),Z1516,Z1516⟩,⟨Z2645,Z6619,Z2645,Z2645⟩,⟨Z3412,Z7350,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z757 79),Z4879,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,(R Z5959 u74 74),Z1799,Z1799⟩,⟨(R Z2880 u40 40),Z6809,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3641,Z7706,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5355 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2189,(R Z6160 u74 74),Z2189,Z2189⟩,⟨Z3086,Z6999,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4299 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1361,Z5518,Z1361,Z1361⟩,⟨(R u113 Z2529 113),(R Z6455 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R Z7171 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4648,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1552 u86 86),(R (R Z5756 u36 36) u102 102),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2694,Z6711,Z2694,Z2694⟩,⟨Z3489,Z7587,Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z5084 u22 22) u86 86),Z811,Z811⟩,⟨(R u104 Z1863 104),Z6006,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2917 49),Z6838,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3682,Z7806,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4016 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,(R (R (R Z5376 u22 22) u36 36) u86 86),Z1265,Z1265⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6196,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3151 127),(R Z7044 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4388 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1401,(R Z5558 u102 102),Z1401,Z1401⟩,⟨(R u49 Z2546 49),(R Z6491 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),Z7226,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨(R u88 Z1647 88),(R Z5795 u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2753,(R (R Z6736 u74 74) u92 92),Z2753,Z2753⟩,⟨Z3542,Z7632,Z3542,Z3542⟩⟩,⟨⟨(R u84 Z905 84),(R Z5139 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1919 u102 102),Z6043,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6884 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5323 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2063 104),(R Z6103 u74 74),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3008 106),(R Z6920 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z225 65),Z4168,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1300,(R (R Z5406 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u110 Z2384 110),Z6255,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3211 110),(R Z7105 u74 74),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4553 u36 36) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,Z5650,Z1496,Z1496⟩,⟨(R u49 Z2606 49),Z6567,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3355,Z7290,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),(R Z4817 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u102 102),Z5860,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2834 127),Z6768,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R Z7675 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨Z1075,(R (R Z5340 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2105 u42 42),(R Z6131 u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6981 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4272 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1336 u92 92),(R Z5477 u102 102),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6411,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3247 63),(R Z7127 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4610 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,(R Z5722 u102 102),Z1530,Z1530⟩,⟨(R (R Z2670 u20 20) u36 36),Z6627,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3451,(R Z7411 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z762 15),Z4895,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,Z5970,Z1813,Z1813⟩,⟨Z2886,Z6816,Z2886,Z2886⟩,⟨Z3647,Z7733,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5362 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 Z2199 44),(R Z6166 u74 74),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3108,Z7010,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4308 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,(R Z5533 u102 102),Z1382,Z1382⟩,⟨(R u113 Z2533 113),(R Z6463 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z7178,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),Z4688,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5774 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),Z6718,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3496,Z7594,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5088,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1874,Z6019,Z1874,Z1874⟩,⟨(R u49 Z2927 49),Z6846,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3697⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,⟨Z1283,(R (R (R Z5380 u22 22) u36 36) u86 86),Z1283,Z1283⟩,⟨Z2312,Z6202,Z2312,Z2312⟩,⟨(R u127 Z3163 127),(R Z7052 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4428,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u12 Z1410 12),Z5573,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2550 49),Z6503,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3297 127),(R Z7230 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4784 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5809 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2767,(R Z6740 u74 74),Z2767,Z2767⟩,⟨Z3561,(R Z7637 u92 92),Z3561,Z3561⟩⟩,⟨⟨Z936,(R Z5153 u36 36),Z936,Z936⟩,⟨Z1930,(R Z6056 u92 92),Z1930,Z1930⟩,⟨(R Z2986 u42 42),(R Z6890 u74 74),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5327 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u104 Z2073 104),(R Z6110 u74 74),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3013,Z6931,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z233 65),Z4180,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z5412 u22 22) u86 86),Z1304,Z1304⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6310,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u110 Z3219 110),(R (R Z7109 u74 74) u92 92),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4572 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1501,(R Z5670 u36 36),Z1501,Z1501⟩,⟨(R u113 Z2622 113),Z6579,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z7321,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),Z4827,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1785,Z5869,Z1785,Z1785⟩,⟨(R u127 Z2847 127),Z6778,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,(R Z7686 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),(R (R Z5346 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),(R Z6136 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3063 127),Z6986,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R u49 Z2511 49),Z6442,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R Z7135 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4617 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1538,Z5739,Z1538,Z1538⟩,⟨(R u84 Z2682 84),Z6667,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3458,(R Z7426 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5075 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1845 104),(R Z5982 u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2897 104),(R Z6820 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3663,Z7745,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z5367 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨(R (R Z3121 u92 92) u108 108),Z7034,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4336 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1389 u92 92),Z5539,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2537 113),(R Z6472 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z7215 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4704,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5783 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),Z6723,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,Z7602,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5111,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,Z6027,Z1893,Z1893⟩,⟨Z2935,Z6857,Z2935,Z2935⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4044,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1288,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1288,Z1288⟩,⟨(R u110 Z2326 110),Z6211,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3175,(R Z7058 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4454,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1452,(R Z5598 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2570 113),Z6534,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R Z7237 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R (R Z4789 u22 22) u36 36) u86 86),Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5815 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u22 22),(R Z6747 u74 74),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3574,(R Z7643 u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z948 84),(R Z5164 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6063,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2991 u42 42),(R Z6899 u74 74),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5331 u22 22) u86 86) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6120 u74 74),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z3024 63),Z6968,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,(R (R Z4254 u22 22) u86 86),Z244,Z244⟩,⟨Z1308,(R (R Z5416 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6342,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3223 110),(R (R Z7116 u74 74) u92 92),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4588 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1507,Z5700,Z1507,Z1507⟩,⟨(R u113 Z2633 113),Z6595,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R Z7333 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),(R Z4863 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),Z5954,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,Z6785,Z2855,Z2855⟩,⟨Z3633,Z7691,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1161 88),(R (R Z5351 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z6147 u74 74),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u44 Z3079 44),Z6992,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z300,(R (R Z4292 u22 22) u86 86),Z300,Z300⟩,⟨Z1349,(R Z5512 u102 102),Z1349,Z1349⟩,⟨(R u113 Z2525 113),(R Z6450 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),(R Z7150 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4632,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R Z1547 u86 86),Z5749,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2690,Z6703,Z2690,Z2690⟩,⟨Z3464,(R Z7570 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1854,Z5990,Z1854,Z1854⟩,⟨(R u88 Z2903 88),(R Z6827 u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3670,Z7768,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1259,(R (R Z5371 u22 22) u86 86),Z1259,Z1259⟩,⟨(R Z2240 u108 108),Z6190,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7040 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,Z4356,Z349,Z349⟩,⟨Z1395,(R Z5547 u36 36),Z1395,Z1395⟩,⟨(R u49 Z2542 49),(R Z6486 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z7219,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,(R Z5791 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2743 113),Z6730,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,Z7611,Z3525,Z3525⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5128 u36 36),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1911,(R Z6032 u74 74),Z1911,Z1911⟩,⟨(R u113 Z2947 113),Z6872,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3729⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4126 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1292,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1292,Z1292⟩,⟨(R u110 Z2330 110),Z6226,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R Z3198 u46 46),(R Z7081 u74 74),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u1 Z408 1),Z4464,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1478,Z5604,Z1478,Z1478⟩,⟨(R u113 Z2575 113),Z6540,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,Z7251,Z3324,Z3324⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4794 u22 22) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5828,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6752 u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3585,(R Z7650 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z969,Z5192,Z969,Z969⟩,⟨(R u104 Z2004 104),Z6078,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z2997 106),Z6906,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2029,Z6098,Z2029,Z2029⟩,⟨(R u106 Z3005 106),Z6914,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4154 u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1297,(R (R Z5396 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u110 Z2378 110),Z6232,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3203 u46 46),(R Z7099 u74 74),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u1 Z424 1),Z4508,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1490,(R Z5623 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2596 49),Z6559,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3345,Z7269,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z737 15),Z4799,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1752 106),Z5854,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2815 63),Z6761,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,(R Z7661 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R (R Z5337 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2099,(R Z6126 u74 74),Z2099,Z2099⟩,⟨(R u127 Z3049 127),(R Z6976 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z269,(R (R Z4262 u22 22) u86 86),Z269,Z269⟩,⟨Z1323,Z5427,Z1323,Z1323⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6406,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7122 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4604 u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1519,(R Z5715 u36 36),Z1519,Z1519⟩,⟨Z2647,Z6622,Z2647,Z2647⟩,⟨Z3417,Z7352,Z3417,Z3417⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4890,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1800,(R Z5960 u74 74),Z1800,Z1800⟩,⟨(R Z2881 u24 24),Z6810,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3642,Z7709,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5359 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2191 44),(R Z6162 u74 74),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3087 44),Z7001,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4300 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,Z5519,Z1364,Z1364⟩,⟨(R u113 Z2530 113),(R Z6456 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z7172 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4676,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5757 u36 36) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R Z6713 u74 74),Z2700,Z2700⟩,⟨Z3491,Z7588,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5085 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1868 u108 108),Z6007,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2920 49),Z6840,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,Z7815,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1268,(R (R (R Z5377 u22 22) u36 36) u86 86),Z1268,Z1268⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6198,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u127 Z3152 127),(R Z7047 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4400,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u12 Z1404 12),Z5560,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2547 49),(R Z6492 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),(R Z7227 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z671,(R (R Z4752 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1655 u92 92),(R Z5803 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2755,(R Z6737 u74 74),Z2755,Z2755⟩,⟨Z3553,(R Z7633 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R Z915 u86 86),Z5144,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1920 u102 102),Z6050,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),(R Z6885 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1012 84),(R (R Z5324 u22 22) u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z2064 104),(R Z6104 u74 74),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3009,Z6921,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z226 65),Z4172,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,(R (R Z5407 u22 22) u86 86),Z1301,Z1301⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6291,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u110 Z3213 110),(R Z7106 u74 74),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4556 u36 36) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,(R Z5653 u36 36),Z1497,Z1497⟩,⟨(R u49 Z2609 49),Z6568,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,Z7291,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),Z4822,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨(R u127 Z2837 127),Z6770,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z7676 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R Z5341 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2107 u42 42),(R Z6132 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),Z6982,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4274 u22 22) u36 36) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5478 u102 102),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6412,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u127 Z3248 127),(R Z7129 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4612 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1532,(R Z5723 u102 102),Z1532,Z1532⟩,⟨(R (R Z2671 u20 20) u36 36),Z6662,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3452,Z7413,Z3452,Z3452⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4899,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1814,Z5978,Z1814,Z1814⟩,⟨(R u104 Z2888 104),Z6817,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3649,Z7735,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3885,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5363 u22 22) u36 36) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,(R Z6168 u74 74),Z2229,Z2229⟩,⟨(R Z3118 u108 108),Z7013,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4310 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1383,Z5536,Z1383,Z1383⟩,⟨(R u113 Z2534 113),(R Z6464 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z7189,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4692,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5775 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6719 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,Z7595,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5094,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1885,Z6022,Z1885,Z1885⟩,⟨(R u49 Z2929 49),Z6847,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3699⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,⟨Z1285,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1285,Z1285⟩,⟨(R Z2317 u46 46),Z6203,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3164 127),(R Z7055 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4432 u36 36),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u12 Z1413 12),Z5578,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2551 49),Z6522,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),(R Z7232 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4785 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5810 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2774,(R Z6742 u74 74),Z2774,Z2774⟩,⟨Z3564,(R Z7640 u92 92),Z3564,Z3564⟩⟩,⟨⟨Z937,(R Z5156 u36 36),Z937,Z937⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R Z2988 u42 42),(R Z6891 u74 74),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R (R Z5328 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 Z2074 104),(R Z6112 u74 74),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3018,(R Z6959 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),Z4184,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1305,(R (R Z5413 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6311,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u110 Z3220 110),(R (R Z7110 u74 74) u92 92),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4576 u36 36),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1503,(R Z5671 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2623 113),Z6590,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,Z7322,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),Z4836,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z5874,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2849 127),Z6780,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,(R Z7687 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),(R (R Z5348 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),(R Z6139 u74 74),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3068,Z6989,Z3068,Z3068⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4279 u22 22) u86 86) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1343,Z5504,Z1343,Z1343⟩,⟨(R u49 Z2515 49),Z6445,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z7136 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4618 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1539,Z5741,Z1539,Z1539⟩,⟨(R u84 Z2683 84),Z6670,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3460,(R Z7433 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5076 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1848,(R Z5983 u92 92),Z1848,Z1848⟩,⟨(R u88 Z2898 88),(R Z6821 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3665,Z7757,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R (R Z5368 u22 22) u86 86),Z1236,Z1236⟩,⟨(R Z2236 u108 108),Z6184,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),Z7035,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4340,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1390 u92 92),Z5540,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2538 113),(R Z6482 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z7216,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4708,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R Z5784 u36 36),Z1606,Z1606⟩,⟨(R u113 Z2733 113),Z6725,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,Z7604,Z3519,Z3519⟩⟩,⟨⟨Z864,Z5112,Z864,Z864⟩,⟨Z1894,Z6028,Z1894,Z1894⟩,⟨(R u113 Z2940 113),Z6860,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4046,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1289,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1289,Z1289⟩,⟨(R u110 Z2327 110),Z6212,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3177,(R Z7066 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4456,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1465,(R Z5599 u102 102),Z1465,Z1465⟩,⟨(R u113 Z2572 113),Z6535,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z7247,Z3318,Z3318⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5816 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2800 u102 102),Z6748,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3575,(R Z7644 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z951 84),Z5168,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1977,Z6066,Z1977,Z1977⟩,⟨Z2992,(R Z6900 u74 74),Z2992,Z2992⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1063,(R (R Z5332 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6121 u74 74) u92 92),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3025 63),Z6970,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,(R (R Z4255 u22 22) u86 86),Z247,Z247⟩,⟨Z1311,(R (R Z5417 u22 22) u86 86),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6346,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,(R (R Z7117 u74 74) u92 92),Z3225,Z3225⟩⟩,⟨⟨Z512,(R Z4589 u102 102),Z512,Z512⟩,⟨Z1510,Z5704,Z1510,Z1510⟩,⟨(R u113 Z2634 113),Z6598,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R Z7341 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R Z4864 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z5955,Z1791,Z1791⟩,⟨Z2859,Z6791,Z2859,Z2859⟩,⟨Z3635,Z7695,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R (R Z5352 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2170 106),(R Z6148 u74 74),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3080,Z6993,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4294 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1351,Z5515,Z1351,Z1351⟩,⟨(R u113 Z2526 113),(R Z6452 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z7151 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u12 Z577 12),Z4636,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R Z1548 u86 86),Z5750,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u84 Z2691 84),Z6706,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3465,(R Z7575 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5080 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1856 104),Z5991,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6828 u92 92),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3671,Z7773,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1260,(R (R Z5372 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2241,Z6192,Z2241,Z2241⟩,⟨(R u63 Z3136 63),(R (R Z7041 u74 74) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z353,Z4364,Z353,Z353⟩,⟨(R u12 Z1397 12),(R Z5554 u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2543 49),(R Z6487 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z7221,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4720,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),(R Z5792 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6731 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z7620,Z3536,Z3536⟩⟩,⟨⟨(R Z888 u20 20),Z5134,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1912,Z6034,Z1912,Z1912⟩,⟨(R u113 Z2952 113),Z6873,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3730⟩⟩,⟨⟨⟨Z194,(R (R Z4127 u22 22) u86 86),Z194,Z194⟩,⟨Z1293,(R (R Z5392 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2339,Z6227,Z2339,Z2339⟩,⟨Z3199,(R (R Z7095 u74 74) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z414 1),Z4468,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1479,Z5605,Z1479,Z1479⟩,⟨(R u113 Z2576 113),Z6546,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,Z7254,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4795 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5829,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6753,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3589,(R Z7651 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R Z5313 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2006 104),Z6079,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3001 106),Z6907,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27514 ok27514)
