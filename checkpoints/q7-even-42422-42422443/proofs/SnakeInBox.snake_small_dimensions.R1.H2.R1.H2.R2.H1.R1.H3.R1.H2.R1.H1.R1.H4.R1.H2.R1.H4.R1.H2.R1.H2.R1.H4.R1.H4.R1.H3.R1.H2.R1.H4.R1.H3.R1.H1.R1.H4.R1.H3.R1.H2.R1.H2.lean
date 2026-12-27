import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s12151 : Store4 := (node (node (node (node (node (lf 57349) (lf 33539064504349) (lf 3482023) (lf 8322482288)) (node (lf 9731940491) (lf 5302231057) (lf 810727101253779472) (lf 91264968343572)) (node (lf 221199) (lf 15772246187) (lf 7516717084) (lf 909820589123387434)) (node (lf 11289920815357093109778) (lf 3490079) (lf 98963563315252) (lf 11289920815357093109778))) (node (node (lf 872488965) (lf 1441187619047669792) (lf 3359103) (lf 747672310840082440)) (node (lf 1140973581) (lf 66526426882121) (lf 810727102059282448) (lf 891813885987192852)) (node (lf 160535408967684) (lf 7852679219) (lf 837768490630152232) (lf 846777892263657528)) (node (lf 4094107701) (lf 3440943) (lf 900822185156345914) (lf 4094107701))) (node (node (lf 11208351879) (lf 4899528713) (lf 10939760668) (lf 1044909888126124040)) (node (lf 1243022086335799314) (lf 1089999768121016482) (lf 79170877620240) (lf 108859436351508)) (node (lf 3825541129) (lf 13872496543863466164280) (lf 109957203165224) (lf 1044936276405190712)) (node (lf 101717107957927) (lf 3506497) (lf 8322121792) (lf 101717107957927))) (node (node (lf 5033271307) (lf 15705137290) (lf 100066497396790) (lf 801717707270930444)) (node (lf 12349259912) (lf 66528037642281) (lf 7516520476) (lf 801732000922091558)) (node (lf 1433647) (lf 3285391) (lf 8322416680) (lf 1044946172009840714)) (node (lf 12416639157) (lf 3490139) (lf 109959485194312) (lf 12416639157)))) (node (node (node (lf 155655) (lf 68723839311925) (lf 3252619) (lf 6124949611188743929864)) (node (lf 5301985295) (lf 7583932489) (lf 79169937702928) (lf 91267250044948)) (node (lf 1237135) (lf 13429734148749317144652) (lf 109958679560220) (lf 1044928579823796266)) (node (lf 6863008549520194945170) (lf 3260709) (lf 98964100300852) (lf 6863008549520194945170))) (node (node (lf 106501) (lf 15302459524) (lf 3473791) (lf 8560054936911655288840)) (node (lf 9731940489) (lf 778327) (lf 810727106085814288) (lf 1044936275599491092)) (node (lf 56628540153895) (lf 68727597867061) (lf 98963563118632) (lf 891813888537444408)) (node (lf 7852236853) (lf 3162419) (lf 927843786141843514) (lf 7852236853))) (node (node (lf 1122313) (lf 5973286921) (lf 10939269160) (lf 846753699786293260)) (node (lf 1237015) (lf 7852630117) (lf 927820696129224720) (lf 127550328864788)) (node (lf 32438747488267) (lf 8255332411) (lf 117653516156968) (lf 1044938474623008828)) (node (lf 101167352135830) (lf 3211591) (lf 927851479636213832) (lf 101167352135830))) (node (node (lf 11476770955) (lf 59928551710733) (lf 100066497855542) (lf 8560136003903971360780)) (node (lf 6107389979) (lf 108807456308923179341512744) (lf 98960341893148) (lf 8560199068592405823526)) (node (lf 11745452199) (lf 3293449) (lf 900815590502498350) (lf 7785513042)) (node (lf 94905178124558541550665754) (lf 3162467) (lf 113257751363660) (lf 94905178124558541550665754)))) (node (node (node (lf 1138821) (lf 12685099188) (lf 3449251) (lf 828737101985120264)) (node (lf 13892722831) (lf 1513271052682756168) (lf 79173158928400) (lf 93466273333268)) (node (lf 4362346513) (lf 7584210991) (lf 7516815388) (lf 846774594265645106)) (node (lf 8929061901273685835922) (lf 3211559) (lf 100060658925622) (lf 8929061901273685835922))) (node (node (lf 1155205) (lf 98531217821732469624815622) (lf 89619861962768) (lf 8560117987306438590472)) (node (lf 3422724115) (lf 1892581) (lf 79169937997840) (lf 909830483788398612)) (node (lf 1035927981531652258) (lf 8121147447) (lf 102262634922024) (lf 909828287046959160)) (node (lf 12349513906) (lf 3522871) (lf 109956263641152) (lf 12349513906))) (node (node (lf 9731907719) (lf 15638012041) (lf 837765199141748782) (lf 6272640659568023879692)) (node (lf 1237127) (lf 7047274567) (lf 79173159616528) (lf 127551134302228)) (node (lf 12550791339) (lf 1711436586065756220) (lf 113257751363624) (lf 103361878523964)) (node (lf 35737953558581) (lf 3195211) (lf 7896134315027861192776) (lf 35737953558581))) (node (node (lf 11476885643) (lf 7449731143) (lf 102265521143866) (lf 76973599293452)) (node (lf 15944730714125) (lf 15638249672) (lf 98964368424988) (lf 91267250618406)) (node (lf 96218677297294) (lf 3293453) (lf 98963563216948) (lf 127551134335080)) (node (lf 846779546229620890) (lf 3211625) (lf 8322416716) (lf 846779546229620890)))) (node (node (node (lf 1204359) (lf 516143) (lf 3375485) (lf 74774575480840)) (node (lf 13892706439) (lf 48934106587159) (lf 79170877325328) (lf 1044932977064558612)) (node (lf 6778429481) (lf 7584194665) (lf 113258019799068) (lf 1044932977870307378)) (node (lf 64325524299827) (lf 3195179) (lf 100063612108854) (lf 64325524299827))) (node (node (lf 4765048839) (lf 1035945575462789254) (lf 95668450738204) (lf 8560136001704948105224)) (node (lf 12013723795) (lf 1925351) (lf 900799098364952592) (lf 103361341259796)) (node (lf 3825541159) (lf 66528306077753) (lf 8053588008) (lf 1044936275599753272)) (node (lf 65424633258007) (lf 3375425) (lf 117653516156992) (lf 65424633258007))) (node (node (lf 13490069641) (lf 99740291233316286277107722) (lf 95668451344430) (lf 6567806579146423091212)) (node (lf 12416376969) (lf 15638257831) (lf 4295295004) (lf 8560054953404329705510)) (node (lf 1548459) (lf 3162371) (lf 117656066375720) (lf 108859436662854)) (node (lf 35737953542185) (lf 3293521) (lf 927851482723237960) (lf 35737953542185))) (node (node (lf 42333143932939) (lf 13893157006) (lf 10939662412) (lf 765703198936973332)) (node (lf 10478020867438799962124) (lf 7315742795) (lf 102262098051100) (lf 828755795830571050)) (node (lf 32439150206995) (lf 3293461) (lf 900818889037381684) (lf 32439150206995)) (node (lf 1548349) (lf 3195245) (lf 113258020143182) (lf 1548349))))) (node (node (node (node (lf 90117) (lf 68723570860085) (lf 3277173) (lf 801731999512805414)) (node (lf 9731940485) (lf 7583948873) (lf 819734300642738192) (lf 91265370996756)) (node (lf 86441664369572614215221262) (lf 68727060930667) (lf 8322023452) (lf 8560199070791429079082)) (node (lf 11289920815357227327506) (lf 3178789) (lf 98964100186164) (lf 11289920815357227327506))) (node (node (lf 1409359877) (lf 581699) (lf 3383707) (lf 8560036922513145774088)) (node (lf 1140957193) (lf 12765696389844703002650) (lf 7379508356586416799760) (lf 909828284765110292)) (node (lf 1368103) (lf 7718199347) (lf 98960341893160) (lf 846777892800528440)) (node (lf 3825639445) (lf 3457327) (lf 7600959380553625829434) (lf 3825639445))) (node (node (lf 13355835527) (lf 57730333745223) (lf 95668450738216) (lf 74774576201736)) (node (lf 1243022085866012676) (lf 1876069) (lf 79172890886160) (lf 111056580591636)) (node (lf 7046897705) (lf 13872496543862660726840) (lf 109958679560232) (lf 101162855268408)) (node (lf 101717107957911) (lf 3522881) (lf 113257214492736) (lf 101717107957911))) (node (node (lf 5033517067) (lf 128656686538890) (lf 900819991971561526) (lf 828739303156154380)) (node (lf 1507464) (lf 62129453998121) (lf 8321826844) (lf 828753596807315494)) (node (lf 25841409253391) (lf 3293443) (lf 8322482216) (lf 127550328864850)) (node (lf 12416630964) (lf 3539291) (lf 109959485259848) (lf 12416630964)))) (node (node (node (lf 155659) (lf 68723839311901) (lf 3375481) (lf 8559919828922833928200)) (node (lf 81605370723237347941498886) (lf 5167980561) (lf 927820693310242832) (lf 828755793682972692)) (node (lf 10335993998) (lf 13429788191944845590604) (lf 113254932774940) (lf 6936804531906789441586)) (node (lf 8929061901273753084066) (lf 3309861) (lf 98964100481076) (lf 8929061901273753084066))) (node (node (lf 172037) (lf 1630279) (lf 3539327) (lf 801715508247674888)) (node (lf 79724123619464) (lf 778319) (lf 837748699823554576) (lf 101162317971476)) (node (lf 10847144912192706764806) (lf 13724918087124272316468) (lf 100060658843688) (lf 891813889074315320)) (node (lf 7852171285) (lf 3359031) (lf 102262635184186) (lf 7852171285))) (node (node (lf 40134926016521) (lf 7047028745) (lf 109962102112296) (lf 76971719688204)) (node (lf 5838921751) (lf 893029) (lf 927820696397660176) (lf 7248478228)) (node (lf 1342130966965370923) (lf 8255135803) (lf 7516815400) (lf 103361878360124)) (node (lf 101167352037526) (lf 3227975) (lf 109958679593032) (lf 101167352037526))) (node (node (lf 13624254603) (lf 7315496973) (lf 100066497888310) (lf 909804096448970764)) (node (lf 12550627475) (lf 108807751456828358694338600) (lf 98961147199516) (lf 1044926379995103270)) (node (lf 11745452175) (lf 3178765) (lf 837768491032854580) (lf 127550597431384)) (node (lf 94905178124558541550600218) (lf 3309923) (lf 117653784674380) (lf 94905178124558541550600218)))) (node (node (node (lf 1204357) (lf 532543) (lf 3539321) (lf 846751500763037704)) (node (lf 11745222795) (lf 1513252360850833424) (lf 900799095143464976) (lf 828760191729549332)) (node (lf 1368227) (lf 7449927727) (lf 8053686300) (lf 891810590539431986)) (node (lf 1482805) (lf 3424553) (lf 900819986133090358) (lf 1482805))) (node (node (lf 1105927) (lf 118211393167559) (lf 927831143100301328) (lf 828737106011947016)) (node (lf 5570207763) (lf 1925349) (lf 927820693310537744) (lf 103359596429332)) (node (lf 1035923583015338118) (lf 7986667575) (lf 102262903357480) (lf 909828287583830072)) (node (lf 12617949362) (lf 3359035) (lf 927851479636181056) (lf 12617949362))) (node (node (lf 13490004103) (lf 127556839325832) (lf 95668450885678) (lf 6567788564747913576460)) (node (lf 1499287) (lf 7047274535) (lf 79173159682064) (lf 7785512980)) (node (lf 12550758539) (lf 1711436586065690684) (lf 113258019799080) (lf 1044943972181098566)) (node (lf 35737953558569) (lf 3244363) (lf 927851480441536584) (lf 35737953558569))) (node (node (lf 13624369291) (lf 13893189830) (lf 10939727936) (lf 1044912086612508684)) (node (lf 18143888187405) (lf 15638233288) (lf 102258876825628) (lf 8560090984400371990570)) (node (lf 1433745) (lf 3293455) (lf 98964100087860) (lf 1433745)) (node (lf 103366643826858) (lf 3309929) (lf 113257214591054) (lf 103366643826858)))) (node (node (node (lf 1204363) (lf 11806208975238779568160) (lf 3391869) (lf 6272640657369000624136)) (node (lf 13892968591) (lf 14430027926) (lf 79172353720336) (lf 97863783038996)) (node (lf 160535408967720) (lf 1657386792662171752) (lf 117653784674332) (lf 97864320385074)) (node (lf 3557187605) (lf 3309867) (lf 102259682181178) (lf 3557187605))) (node (node (lf 9597689991) (lf 1646665) (lf 100066497314844) (lf 846751504521461768)) (node (lf 12013756563) (lf 1990887) (lf 900799098633388048) (lf 103361878130708)) (node (lf 2751782921) (lf 66528305946681) (lf 8322023464) (lf 101162318233656)) (node (lf 93696104730989123407855654) (lf 3408193) (lf 6040420416) (lf 93696104730989123407855654))) (node (node (lf 900799099506311300) (lf 15705161931) (lf 95668451377198) (lf 765688908372852748)) (node (lf 12349259912) (lf 15503777959) (lf 109955994943516) (lf 765703203366191142)) (node (lf 1400973) (lf 3187075) (lf 7516930088) (lf 1044946171204354122)) (node (lf 66524816023605) (lf 3162451) (lf 109958679707720) (lf 66524816023605))) (node (node (lf 42333143965709) (lf 113813011087502) (lf 113260637323342) (lf 801731996492808212)) (node (lf 270363) (lf 7315742763) (lf 102262634922012) (lf 8560118005998136262698)) (node (lf 32439284424723) (lf 3277079) (lf 927840484519936052) (lf 32439284424723)) (node (lf 35738222026805) (lf 3244397) (lf 117655261102166) (lf 35738222026805))))) (node (node (node (node (lf 155653) (lf 68723570860061) (lf 3309941) (lf 1044926379995160614)) (node (lf 79174300680324) (lf 5302198289) (lf 837748699420655632) (lf 1044926379994693652)) (node (lf 1269911) (lf 68727060930637) (lf 109956263641116) (lf 909820591002435626)) (node (lf 102816619602099) (lf 3195173) (lf 98964368621620) (lf 102816619602099))) (node (node (lf 73733) (lf 614467) (lf 3408255) (lf 747672312182259720)) (node (lf 10035172900632860393480) (lf 12765696389844702937114) (lf 810727102864588816) (lf 101160573141012)) (node (lf 30239724216359) (lf 68727597867123) (lf 900818886352863272) (lf 891813887195267128)) (node (lf 7852204085) (lf 3506479) (lf 900822187572265018) (lf 7852204085))) (node (node (lf 11208417415) (lf 57729259986953) (lf 98966985670696) (lf 747674506507747340)) (node (lf 10182836931262867980292) (lf 7315726437) (lf 79173159321616) (lf 1044946171204288532)) (node (lf 7046766601) (lf 8389615707) (lf 109959484866600) (lf 8560181066288524214332)) (node (lf 101717107859607) (lf 3547567) (lf 117653784674368) (lf 101717107859607))) (node (node (lf 9597722763) (lf 7315497035) (lf 100066497495094) (lf 8560117989505461846028)) (node (lf 3959660571) (lf 66527500509225) (lf 95662612267036) (lf 8560118003799113007142)) (node (lf 61026049810447) (lf 3318163) (lf 95662612414510) (lf 7248478290)) (node (lf 1531963) (lf 3318163) (lf 113255738097740) (lf 1531963)))) (node (node (node (lf 9518817189505810874372) (lf 68723570810909) (lf 3408249) (lf 630578721870413832)) (node (lf 9731956875) (lf 7583932433) (lf 79170877227024) (lf 846770192460890132)) (node (lf 2214830097) (lf 7584211047) (lf 117653516156956) (lf 828760193877082162)) (node (lf 8929043885775664726162) (lf 3326245) (lf 98964368916532) (lf 8929043885775664726162))) (node (node (lf 9463472261) (lf 98530627489893313900199942) (lf 95668450910254) (lf 828737103730245640)) (node (lf 1204243) (lf 876647) (lf 837748703850086416) (lf 101162854842388)) (node (lf 10847144912193109417990) (lf 13724936101522781798452) (lf 100063074762792) (lf 909828285704781880)) (node (lf 103916265447603) (lf 3424567) (lf 102262903799866) (lf 103916265447603))) (node (node (lf 79791760605864921497911300) (lf 15638012103) (lf 810743601377476654) (lf 1044912086343385100)) (node (lf 10256777044238822162438) (lf 958565) (lf 963849492611383312) (lf 7785349140)) (node (lf 1342130966160039946) (lf 68727732084845) (lf 8053686312) (lf 1044938474891575356)) (node (lf 100617260679318) (lf 3260743) (lf 109959216463944) (lf 100617260679318))) (node (node (lf 11476787339) (lf 1695823) (lf 102265520652346) (lf 1044912086343942156)) (node (lf 12550627467) (lf 15638249700) (lf 98963563118620) (lf 1044926380263669798)) (node (lf 11745419407) (lf 3244301) (lf 837768495059386420) (lf 127551134302296)) (node (lf 103916399648923) (lf 3342691) (lf 7516930124) (lf 103916399648923)))) (node (node (node (lf 1335429) (lf 516155) (lf 3187075) (lf 1044909887320129544)) (node (lf 13892706443) (lf 12470512451469747699730) (lf 79169937801232) (lf 846774590507466772)) (node (lf 1400995) (lf 7449731119) (lf 8322121756) (lf 97864320221234)) (node (lf 3825639475) (lf 3506473) (lf 100063611813942) (lf 3825639475))) (node (node (lf 2617319431) (lf 963883583378350214) (lf 89619862257680) (lf 846751502239760392)) (node (lf 3422740499) (lf 1990885) (lf 79172353916944) (lf 103359999082516)) (node (lf 1035927981061849222) (lf 66528440295513) (lf 5100797992) (lf 101160976007224)) (node (lf 12617973941) (lf 3391803) (lf 109958679560256) (lf 12617973941))) (node (node (lf 9731907717) (lf 50033081294923) (lf 95668451098670) (lf 8560036924712169029644)) (node (lf 1761431) (lf 6912794663) (lf 98959536488476) (lf 6567806593440074252326)) (node (lf 102816082649227) (lf 1007711) (lf 117653784674344) (lf 1044943972449714246)) (node (lf 66524816023607) (lf 3293515) (lf 927851481917931592) (lf 66524816023607))) (node (node (lf 13624500363) (lf 113813011087502) (lf 10939760704) (lf 1044912087149379596)) (node (lf 85835946946058649289785356) (lf 1925227) (lf 102259682131996) (lf 801734199945347114)) (node (lf 1425552) (lf 3490065) (lf 98964368523316) (lf 1425552)) (node (lf 103366643761306) (lf 3342697) (lf 113257751642190) (lf 103366643761306)))) (node (node (node (lf 1335435) (lf 1441187619047702584) (lf 3416479) (lf 6789149491433807593480)) (node (lf 7600842263877932630150) (lf 1761430) (lf 79172890591248) (lf 97864319909908)) (node (lf 160535408869380) (lf 1990771) (lf 8322416668) (lf 846777890921480248)) (node (lf 7852171315) (lf 3326251) (lf 102262098100282) (lf 7852171315))) (node (node (lf 11208302727) (lf 5973286983) (lf 102265520603164) (lf 1044909887320686600)) (node (lf 97866870866067) (lf 1892515) (lf 927820693310636048) (lf 108857557303316)) (node (lf 7046766631) (lf 66527500640313) (lf 109956263641128) (lf 101162855104568)) (node (lf 93696104730989123407855638) (lf 3440961) (lf 7516815424) (lf 93696104730989123407855638))) (node (node (lf 1138699) (lf 13826089098) (lf 819754099167117364) (lf 8560054939110678544396)) (node (lf 1228936) (lf 1908841) (lf 5100601372) (lf 765703203903062054)) (node (lf 1548429) (lf 3219847) (lf 8053801000) (lf 111057922883658)) (node (lf 66524279119913) (lf 3277139) (lf 109959216578632) (lf 66524279119913))) (node (node (lf 9887797105876965343236) (lf 5302231113) (lf 10939760760) (lf 828753594659684372)) (node (lf 270359) (lf 7449960491) (lf 102262903357468) (lf 8560136020396645777450)) (node (lf 63225878470707) (lf 3490077) (lf 963869282075770932) (lf 63225878470707)) (node (lf 35738222026781) (lf 3285391) (lf 117656066408534) (lf 35738222026781))))) (node (node (node (node (lf 90119) (lf 35738221977629) (lf 3342709) (lf 630578715964833800)) (node (lf 3154255887) (lf 7583948817) (lf 79169132396560) (lf 91266713174036)) (node (lf 1269903) (lf 13429788193594314408036) (lf 927851479636181020) (lf 1044928579286925354)) (node (lf 102816619585683) (lf 3227941) (lf 98963563429940) (lf 102816619585683))) (node (node (lf 1409392645) (lf 680003) (lf 3441023) (lf 747672312719130632)) (node (lf 9731956873) (lf 778331) (lf 810727103804112912) (lf 101160975794196)) (node (lf 25841275035655) (lf 68727597867109) (lf 98961147199528) (lf 8560181064089500958776)) (node (lf 4094074901) (lf 3522863) (lf 102262903504954) (lf 4094074901))) (node (node (lf 13356032135) (lf 7047159881) (lf 102265520603176) (lf 828739301008375820)) (node (lf 1243022086335799300) (lf 860261) (lf 927820694115958800) (lf 111058459639828)) (node (lf 10920940896786378440712) (lf 8389615675) (lf 113254932774952) (lf 8560199080687033729084)) (node (lf 828762948696850582) (lf 3162439) (lf 8322416704) (lf 828762948696850582))) (node (node (lf 10403029131) (lf 5167996941) (lf 100066497790006) (lf 828739305035202572)) (node (lf 6107144219) (lf 108807751488355205487820872) (lf 837768490630152220) (lf 8560136018197622521894)) (node (lf 11142328850567594819598) (lf 3211529) (lf 900815588086579246) (lf 127550597431378)) (node (lf 33539064487979) (lf 3514795) (lf 113257214492748) (lf 33539064487979)))) (node (node (node (lf 1106053) (lf 12685107381) (lf 3424633) (lf 747672307484491784)) (node (lf 9731956871) (lf 7583899665) (lf 79172353622032) (lf 1044928579017981972)) (node (lf 4362346525) (lf 7584211023) (lf 6040420380) (lf 828760195756130354)) (node (lf 8929061900174174208146) (lf 3162407) (lf 98964368982068) (lf 8929061900174174208146))) (node (node (lf 1122437) (lf 98531217785703672605851654) (lf 100066497421366) (lf 828737104132898824)) (node (lf 1812111379) (lf 13060808272824844976194) (lf 900799095143661584) (lf 891816085010481172)) (node (lf 819750800901554310) (lf 8121147479) (lf 102258876825640) (lf 8560199078488010473528)) (node (lf 103366442524850) (lf 3506487) (lf 102262903865402) (lf 103366442524850))) (node (node (lf 9740205152082650513412) (lf 13490512009) (lf 819750800632234030) (lf 76973598736396)) (node (lf 1237139) (lf 1908965) (lf 79172891181072) (lf 127550597431316)) (node (lf 1342130966965346314) (lf 68727329366077) (lf 963883575726948392) (lf 1044938475428446268)) (node (lf 1515577) (lf 3162443) (lf 109959484899400) (lf 1515577))) (node (node (lf 13624270987) (lf 5302214727) (lf 102265521111098) (lf 76973062422540)) (node (lf 102264984453258) (lf 128108541542600) (lf 98964099989532) (lf 1044926380800540710)) (node (lf 96218744414351) (lf 3260685) (lf 98961147297844) (lf 7785513048)) (node (lf 102816351084699) (lf 3178857) (lf 8053981260) (lf 102816351084699)))) (node (node (node (lf 1138823) (lf 516151) (lf 3219847) (lf 74774038609928)) (node (lf 11745222791) (lf 48934106587207) (lf 927820693310341136) (lf 97862440861716)) (node (lf 1466531) (lf 7584211053) (lf 113257214492700) (lf 1044932977333436466)) (node (lf 4094074931) (lf 3162411) (lf 963870383332311094) (lf 4094074931))) (node (node (lf 4764803079) (lf 1035941177416278150) (lf 10939072540) (lf 846751502642413576)) (node (lf 5570453523) (lf 1876131) (lf 79173159223312) (lf 1044938474622779412)) (node (lf 8486322024707295297670) (lf 66528306077785) (lf 7516717096) (lf 101162318184504)) (node (lf 1499191) (lf 3350935) (lf 113254932774976) (lf 1499191))) (node (node (lf 13490004101) (lf 99740291179273090748661770) (lf 95668451278894) (lf 747674511742386188)) (node (lf 14429905047) (lf 15638257863) (lf 102258474024988) (lf 6789167522324991524902)) (node (lf 8633913991695749628042) (lf 14093861976347205419070) (lf 117655261069352) (lf 1044943972986585158)) (node (lf 66524279136297) (lf 3211601) (lf 927851482454802504) (lf 66524279136297))) (node (node (lf 1155085) (lf 13893189774) (lf 113260637044812) (lf 76973599457292)) (node (lf 10478020867438799962132) (lf 8255283307) (lf 927843783054671900) (lf 7453313361573549899818)) (node (lf 1466419) (lf 3277077) (lf 900818886621462580) (lf 1466419)) (node (lf 102816283967642) (lf 3178861) (lf 113258020077646) (lf 102816283967642)))) (node (node (node (lf 729663413244969092) (lf 1441187619047702560) (lf 3506557) (lf 6936723444023752441864)) (node (lf 1187857) (lf 14430027926) (lf 79173159026704) (lf 846777889042399252)) (node (lf 1315106070263562244) (lf 7852679251) (lf 8322482204) (lf 8560136028093227171896)) (node (lf 64324987412501) (lf 3408175) (lf 102262903406650) (lf 64324987412501))) (node (node (lf 13355786375) (lf 7047028807) (lf 10939269148) (lf 1044909887589253128)) (node (lf 10182836931262867980292) (lf 1990891) (lf 963849490866470928) (lf 1044943972181000212)) (node (lf 57727112241161) (lf 13872496543863466164312) (lf 927851479636181032) (lf 1044936275868319800)) (node (lf 93696104730989123407757334) (lf 3473729) (lf 8053686336) (lf 93696104730989123407757334))) (node (node (lf 2885787659) (lf 128656686538890) (lf 837769597188259894) (lf 8560090967907697573900)) (node (lf 1507478) (lf 66528037642313) (lf 117653515862044) (lf 801732000385220646)) (node (lf 12617859212) (lf 3260675) (lf 8053981224) (lf 1044946171472969802)) (node (lf 66524816023593) (lf 3391835) (lf 109959216758856) (lf 66524816023593))) (node (node (lf 9887797112474035109892) (lf 7583948877) (lf 79167521783824) (lf 846767993437601812)) (node (lf 778273) (lf 7181262891) (lf 5100797980) (lf 8560181056392919564330)) (node (lf 11289920813158069854226) (lf 3359007) (lf 98962086920244) (lf 11289920813158069854226)) (node (lf 68723839311931) (lf 3457393) (lf 117655798153302) (lf 68723839311931))))))
set_option maxRecDepth 524288 in
private def p12151 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xccc06581be8b130cc40df45838b061cfc19d87708b070cdc19e8742897312e42c185df050e175a2c1c285051e17d225cc4cf09920a0c25c42f3813609e2178c2f105620bca1d8c3b107d515ce1a383450b5513be2c5858309de15cc087858f04160c1421283450b110a661db80e7068a040c14c82a28f57034c06f47a3843e03e43c5c37d0781109e0728205084d1e0e175842b86ba0e12214c20b043d109e1a381ea884b087c1a983fd077509561ae83f881070d2c12a82a48103020c040801e8393034c0e44423860a039c1a2825506a610541524421821203720e5c0d30395107e01e8132883b0b6c11c441b81ce105e1a282a4882b0edc20f440985961c341cb830a88070c540b34401868a0a8a1f3c1f506f50a7e119829e82ab045c0aa4367804a0d9a1f2c2190f450f8617f878a8793088c1e443c580561e0a0ccc2cd033108861098220837f085c0df41678432059a12bc22504ad06ee10b81ba843b084c10e421b8426086a14ac227052908b6111822c845f088c11742a5854e0a921e1c3c507850ec61e283b0874f0f141d3410387ce040a1bec3e706f90ede1f383e086eb0f9c1ba438d876e0e32045c3e5011500361f2800c87b30f941ec437187ca0dc21ffc40107fd0e8e20083a287fb107420d43df883a0f7a1dac41d07690dfe211837e86c7108c1b143b388460eca1d5c423075503361fe80cc87db0ff420143d388120f4a1b6c40906d90f5e20b83d6855f10541574359882a0d621edc41507b50d5e214835687d710ac1ab43e9884a0d5a1c0c42706ad0dfe2108356855f0fa4157437b87da0aba1b9c3eb055d040e1c0810286c70dfc08140cd86f60332045c373011500361b1800c86bf0d7c006435986b200323d2c2c9033107a610a81e883d708540f542a3854e0a8a12cc22504b11e5608987a485830454160477585fe1e52386c2cb0e1908c61118230826b044c09a4137822604da0c4c1170311063608b818c825f044c0974191822e06420c5c1170315063e08b818e82af04540ab441182261dd21c9c41107250eb620883ac880b0de42024097812e024c00f47a985b20bba0e3c0d3038d103e208840e8f4f0b64176439d8e160a7a160c301058107d61db839c82ab064400f815501da07d23d2c03d02690fce1f9836987ca0da2098c11305b204c23d1c08702cd1e8619483508f3f1e643cec05f029d1e6e17d805f0f1e053c3ccc3d106d50a7606a829c8f2f041406e479580c6053a3c9c0b3005606ac3c187918efa030a1bcc3e506f11c2e16d870a8f1f017c11b478d85960bec02f870d029a0f441c1478b80c605321d4c415075106f610b81bc8267044c099470b82261c2a3c4c311024a059a3c3c09b04ed1e160358260823f0b1c08f423185aa00e4118439980e20af415c815706ef03ac00f436782760d8608e804d070a0b0e20b8366806700cc1678738806700cc3178145004a0b0c08e838906c20ddc39e87350d4e02cc0d580c2872f0fec1c3435b828a047211bc02104d6028c03e40338e7a1e2439d803305860d6c11282f9046e093c392826506320b44184838f855e0fdc20a83e8846f0be4132823686b700cc39e872d00d6198c014838f0dc60e641cb835b07061e1a1ccc0330e5a01d437c82fb00ba005c15b82b1029a0584099438f806601ac331802900ea1be417d82c305a604f408e838306b60fa415782270e6900ce39e82c305661cec353802b0f1200cc37182d30f1e0e0c1ad83e90f16089417c82ae80671cf401982b7071e1e24353802b0e760b0c15982b107321e1409986f902c20bec090838306b60e5c0a680630f17098439643998d4e00ac39e8033071e0b0c08f838306b60fa41cb82b70e760ac41cc86f905f61e2c396822500c60abc0a682d102c21c9409b824f01ae08e23c5c2b304c10e6601982b705620e62386c02902410e3e0d586a6833306a4090412b85f60c22019c78d0052198c39d803302ba1c72019c78b0df21e3401f872505a200f4371803300320bec001873d05860adc15a813d0352046c1c1835b071e0e5c1d4812b029e06640db81e503221c323c5c03d0dc61cf4161813d03521cec3c5811a8f1b1e3401e878f0dc50fee20483fa8f1f0b0c09e811c8f1b0064019803f0e4a1cec1c1835b07d20e5c1c7803d0dc60b44111800f0e7a0b0c15b82b5027a04ac0db878d0df20bec15783210e1a06440f2814f00be198c05480848f1b1cec3c5c38906c2100c39e82c30f161e340ac871c8f1b06a41a7832c8f171cf43c4c31f0e691e1615b82b1027a1e123c3c7830d4d1e16371839982d204ca11bc73b059e1ce416182b100ba089418c823706120e6412b4237802e09b413782370e491e0e16681ab0241035e06b829c8f0304843bfc0c50efb0e243bdc3fd06ed1de603e828706110f3e1e7841506d51dde01882288eeb0b640e280450269097e180807504bd0ab615682e8878f10541e741e786b60f1a0ccc0050332079a1e8c415072d0e6e1cd83d087e30bec0a643dd86c20f721e4c2d1045d0d761ae83f083cf079c190818087370d741e4436586ca0e6a1eac30b07330f3c20a83f686cb0d941ea43918722105c1cc477381a2033c00f470b808e04d210fc213043d06563b9870b034a0654388477383421dca385c70b0ee706a40cb870e8e171c2c0ce87228c0f009401580290c0d) (ReplayFast.packedGroup 6 0xf7e27883de89e7009416583970239065e27981968bf70514305429b81aa0a6a13dc09b04f513c610584e687bf139c1ef84f08b5b1ae40d58750892f0a3413f84968b3f1b340ce869689f306940d0874a8833106414cc29909f2082c2d6429983fa0a6223dc7890ed5024e0498073021510d6106859e802f10d4140847a8023005c008805a89e706740d481ab0d29065e0cb819b034e1c420cbc6bb032e1a72273c4e707be0804279432b863e02cc19545eb82da04ca185c2f904ca0c2a2e8c0e7082514be165852e8b8b0b840a3452f805214ba133c6310cde099c3ae42ef857a0adc1764235822a08d216bc2cf05ae0934177459b85960e5c1af4595840a166a1acc05f06b10dbe1b780c28a7708f414b85d08a370584314440d806202121aac02d08190a9e1fb812a81ff0a7415482a70bfa171415482a70a36082c2fd835501fe17ac18284248a5f1de43864091812209e2294c0310a51026604c801e8a5301ac04240c7805e093c063440d80d6007a201c06500d609da12cc2f904b10c1e1a782c9060d01d603a87d4879f10343d0429f8112100a119c233053e042413c42578fa20f3c12b43eb85be14a211ac11302e1010e021823486db044410f42ab86da01fa0b3c2ab04320c541f581668a3b016c01d803f04f1031e01f805a8183031c00280c089af07fc26b42db89b214ec102852e853307fc28e404785b6011a0ebc2a705310756059877a83a707540e981d70b7d074e0e981df0b29075e0eb85908c7f051c2d2c3930779141e06c810a84fb09f428345a3863e1aca2d0c657027a19d2096c039025914ae2d185a104fe1692283c5070a1209fc28241d58a9a14d40ea852a8c7b18f409e8620801b017c1e280b1044600e4006422581620892318c26b04ca19aa314c78f0f321fa2312c6250dda04ec31f4625828a04f431246238c5e092c39c461f80c61e0a305c13b0ca91826304813d0c15187616387708c37187430d81430272188a30dc61b0c6118760a0814502761b9230dc13d0c39047e169813d023d171e314813d0c3516be18f832c8b5316a431c813d0c3d16a609d81450dcd14b6317813b0dc512de0fe84b68a3f14b42af450385ca0b8c2f744fb828a04ec36c434b84de1ba210ac215069509f613e82890506142a13ec51104fa145a25bc0e5082512ae08480aa890f0d1407382a2890b12140ff820b09f5121628f81fd0b5d10ae21581b4882b080c25b408383fe020c20a87ac876b0ed42204203890a121c10284aa8403080410185028b1700b4042448583fe082c242442b841e162a19fc37f069a0cfa00ec015003a0212007c00f0f75046e215811a8b3b00a4325435f80520d7a27ac1ff09e9165e0fe85a88a03067434d4361804a0d8227ec32f0662165a20cc5c70a0208142ce43df83f6081c10484fc8313019c032810a817702ec0f6818886970aac041834b07bd0fa63d78347040a10641a843df87be0fa21afc2cb02390336066835e8fe30274085458b832206c21d8c03f04e9085e10b83330762162a206c3fd081906fe1d681be87e700dc1f983e68fdf02ec085479d8f3a0e1a3f6c10f0fd7082c10d47d387be0eea3e1c0290f8e0db408e479180560472296c53703aa14b2023c04702650d0e10d83c306850f5619483d487e70fcc026478986721dba0c0c32101620602112c0290f21062e112818a8b1f00a43e642e9858a0ba223ac2c50fa511c6014811c81d30b143e1408381d2020a236c2190f111106102858e8853043c214443f887e11b423881fd088111b60ff820b087910fe2368475040a10fa3f4c05f07e11ee616787b88fcf0b3c3bb41bd866206f234cc7e70e3206ac34c47e7833a066c36845e784ca09bc2f347e3852e02da3bec1fd01890d6e012835a87eb1df43f1438d804a0fd41c6835a8fcb02cc06147e38056030a3f0c26f0ba91efe16287be86cf00d41b347c18f8204723efc26f045d1f7613783f7078e095a1adc2c706b51f6e2078380845f00e416a822e8fb300fc11a47d7868a109220ec04708391dee1bc80c28ef309a403082f90ef10dbe3bd836e8fab0c0413047cd858a1f34215811c8fa709ac18c83088fa30184134807c8f870be418c87c284af018417c825685d3092c174425784d2095a3c8c7910e190f5603082f904d20f5412b47a382a603b40f8417f82fe0ea41c14413821e1e8a1e1c3c308251f3e009801b01090ba618c82e8872f0e5c18447cd85a20c6411f82e88f9701341f982e88f9309bc12b477586e208da1f3c2d105d1095616282d1047e0c64174825506110e6e1cd8256857f0afc0ab418b85fe0f9c3ba41378316062415d8019026d1f1e02f807c8f8b0c0403a81568f87099418447c188560ba23dfc2fb055d1e0e17f8256823f0b1c3c1811e8f7b013c161838502390036006838a8f77005c042477987060e2c1c383c706e20fec3bc82568f171e2c07b47b984a21ede01782288f6b05740da479d87f60c1a2b6c36d00f91016102830a87d70e9c1f5432b8186101419544f183fa15b203fc05f00fd13a617d879c86db0db41c344e789d2139c0ff84f086470cdc27740b7864602dc14a47b381861dec1c48120880f0b34190832b080e0e3409047b1807a04ba3d7c215068e0dfa3d6c34706a5023e06a80dc811b0234047801e8b570154028801e8b1f03941a381e88b17)) (q (ReplayFast.packedGroup 6 0x9ee1b6870b04f50e7e29084d503fa148a19dc33b067a19d206dc0db02e10e6e17d8396810b0624042439785960e5c09043958c6606ac308437b85f613ca1bac79d02390dce39783370e650dbe2a284230a81063605c818c86b313e41ac416782ce14b21b6c09b02e10dae05c81908213042433343598e3a06a439e418f8172063a1abc5a70b8207f428a40618e9a1d1c030866886a312c41a6c2870b6d0d1e09e86f086870ae43ca81708673079c11743298416165a106c20d0ade13ac1058584841b0ca42e0820d09fd0ca61038574864301d43c340b981721fba0f6c1ed04210c4e27783130a4a0b842bc431385ca0faa131c2630a06152c16f854c857f151c2a58287092907be0f782bf0321058e15d816284c714f42e682e10b9505fe162817e815f09141314027804e02ba0eec10d06d904a61058128824b159429a81250b2102de0d381a90d5902960528375072901b603680b683b70c840ee81db062615320eec53503ba16fa190c527062615ba16dc32105b6082c0fe85328643138c26b84d886370ca41a04205840a15aa0dcc1b9086901861348060862707640ef84ee860718f40a2813b0dd50bfe31b824b0e910726309813b0cfd03ae07585aa82cf050409c8620811302240b34185830a072217ec53d05fa159a11fc2c7047d098e163802504c508fe09f823e84c705141f9407380e6098a031c2ff00c609bc1cd87de85fb04942c942ef8ee6037a176c66d067219c215ec045025d07260f081c88557160c23d41098cc60cdc33240db8212036a04ec06d01390aa615482ab0e9e0cec3a442ab86720cf43a542a98e461c7c19b871c854f1c8c0d5869e84c303640c4423f806a0b4c3e5423180760ec2114c79f0f8d089e16582cd0da508963e3835906d5086e0f681ef02bd086631f822080c301840be4217804e0dbc3e841f3814e042a0f4c59f0356066c38a41c781da0dda0ddc07304c103c6069810a8123024428e40c581aa037a022c0450082042a03ec00b000a01f2057c0af01e203120bfc319025505f638680290ad905ee1c2835d07cd05960b4815e82c70ad41764149859e1e9a093c17102e9040e14b823081e708fc3f040cd82b205c2061c1ab0a0102de0388506816b0cbc150834280ff07843d5402381ce10043e987ec80130b3c018824d04510006000800901850076011804e802b00ac3d94003816a06dc066801703c6064c0e7815d002a000c08b8113022a049c00e86870cf6191433c82fb05921c34190838307120f441ed83ed09d20cb41a380b70d01007600b80cd016a06dc0f1820f039e057400a8113029201fc239847d08de040c1dc83b3003a110203fc149016a06dc066801703c6064c0e7815d002a000c10c81170226045419881630ca61b7c301826b0daa06ec07982fb081201fc1d6834d02c9058e05883f5078902de11380b7055e0c4c0f94149816a06dc066801703c6083c0ae8015087a05f40bd8630824f044c0938688803b00740a4816282fb045c08981150ca61b7c13586d50cf6009c15583c482c700a4322414980560072093c127022e044c3708657044a1bc2093c117022606ac0cd86e08207005c0fc821c816b005c066815d002a0a9c0f18193024e02d408b81130ca619140818656824f045c08986df0d0e1bc4081c0b1078a0c840bf40b58052005c22e870d041e0e2c235843b08c2117c1b8842907720ecc21381d1013e1f1c182846680ff0bec10c802905961c34204838307160e1c1e8837107f613a403f8309068e0394188846d073e05f41da4015802a071c11a8003024e04940b08017041e05d4177821b00b21184235843b08be119c10b810f08520394188816302920f0405a83b8819b0bbc001816102ea005408980590c35005615b8015045102d61a3801703f20ecc0f4821b085e000c10c860701fe11a43d78103065e02d406641c7838e0a9e0898117039b034c0e641c783c607440018125038e119c17781130c360164231828908c9071e0898117038d08d60ae80168437045c08981e1038d085e0898115040313ec2e341fb8dae04f437d41f584160d4204bc1610006025a0f9c2a9042d06e60fd820082fb0e941d1810303720d5a0b2c165070100760ce8406802f05f400e843f002e10da00ec17d087e005c224801d088d005e15b8113057a045400b815f01520bb42d4401d81ca045400e41d1800605840ba401d803a104a0bec117022a07ca0a6c3a707c504a60878424803b01dc0af4017822a00740af4003800605340b9812902fa005a0d8c5fb0c1105f613f828d086505360018173086211e40018129050e11da094c09b046903d615387e88007116c21c8003089a1154229810f03a20eec1fe820b068a1e8422c4003822e06cc22d84530872043c10d87eb077e0ffc1dc83b307820df41de840f0326082c22b842d0226083c22880e50882109c0d881e108860bbc227845905c205ec0be833106820c9c17e8003061a04a430287ae80070dcc1bd837903ea0534001805f018603d217ec2fd06060c6a0d8c1170361086e08b81cf036107462298209022e044c10d81cf03a2071c227463183560f14015877e8c1700bc02d45fd810a00b4047457584121452102c2050ae91746170834289e3082c2e8436d8f160db20ebc21303ae0f0421440f7821e039c07b4351868a0d42153c3d1054d) (ReplayFast.packedGroup 6 0x38a059c34501ce043c1e083bb06fa0edc1fe80f701f2105c15183530f4202cc10b4107845205e411240bf816202fa04ac09504e9040628c81ff09ed00fe01f824f00b503ce0df83a081a300bc08040a784ca029a046c0d503120232053c6c5005609943b081ab059204843ad838b005606ac0ea4041808217aa046c0030bf901c63ed8340809b029c03887b90c32013412686c1006e08ec113808c814f01c43dc80a6813f009408e836707060a1c19c404d80e21ee430c804d04921b32026c0710f721864068804d006a027c34440d180e21ee430c82cf02761ea4344404d80e21ee430c87e70c9e028c303804d05860e141af86d280e3041c0688619005e1b44369831900e2016c363803f046203cc360407180e2193c083877705661e12083c0710c9e1b4406886190476093c00186c10da6041c076c31904de0994074810507f101c636886d304d60c6403880ed0b9501c636880d10c321b4c18c826b058e00bc11d824f00061b0436680710b1d03b612386cc81a31b4c36880d10c9e03ae0a2835b070a0d7412580ec81a31b4406883190da5034636880d10d8203ac0ad86d30d220bec0a284f304ca041e29486c681d705cc07540d181a21b42075c04701d5029e30c814902761a22038c0c300e2050c344810502161ab2038c26b005209bc363826d044608ac11d82dd05a21f3418c80c304a6050c3448003005e1ab401e810b06ba0364173833500e211d41fb83d1055e029c34887e909d20d2404440a780da05a41808107014d01c617a82fb00e601c4348410b807a0744014838507f2048409583090d220bd4036816902b2055c00f87b1030e065a082c3d70521040601e805a81db0b1c18c826b055a166a075c689027e0b4c369838d05d10146051824906c1010e20e836d00860142070c19d023d030e09e858e81770bec1c7812a814302dc2774085826a0aec1b5403986ae00e427a84fe8073082c2ca402d83c21e5200ec01d0e3200b41238714805b00b4015869c805b007438c802d0dc204f416982c70f8200740708718803b007401686e10f7218ac09d8035059e09343bb866101461c6c16580bb06c1007604287130f7218ac120802d0dc200e434e801d05860e1405082cb0e3502863c8869c810b00b4370813b0f7218aa016c02d02921c62016c02d0c56051401280cf02d21bd40b0835b07061c6c1e882fb0186052c330815d0e220c6429b81ff014100b638d80cf007a05a437a8161022602143878143005a03ac330815d0e2206bc0ca816f073d00b601686610d3a068c3c64085819e05cc0b4816101b20fcc37a805701d6021433040eb8fd20f441fb817e81c30c6438d40d1858e05141ad824502f5033e0018174818705840b480c280b7000c02d40c38fd21bd205dc2490e2902ae0ad8126814f0f6c15e40a185960dd204fc2cf0f51027608080a101f10206040829a81230bec0a7408d804a1ef2041c19f03010066009801900b501c604e810a80b3030c38d819b0da501560a2861680a310740b8400380e2016402880030f6e0ad403f80df019e10aa028c07100b21edc15b82b505621ee402a80510006029c0b9813301be072c177818d01da080a040c29d0fb101c6038800301c203440678235010101c600184ab01c1008e16683608007000c21080dd019e034401181f080c3099430f4023800610840ae80aa8007000c06c802303c206cc05380a902be05cc08580b900e1008e02c87b90006005c04f81e30152029c07880eb01321edc15982b50376063c0cb831300c1000e14e800301b207840fc80590f72015402881cf041e02a40538173021604bc3db82b1056608e40dd8091011a020c13e80bb047a14ac082802304fe09c419982150bb5008e11e85d30a76176401185b2820b0bf41a585c881771d5c3a987930d7d020e0418263048e03fc13e852b01760b8419b83350baa17842b4831507d102ee2ee85e30bbe108c2eb4083810602ea046c26704c6023205dc53f0a86136c1b7853c811b1d8c3b687930d91020e04680830542137c2ac854f0aaa108c2ab40838ac6157c1828082811b1534150854880071ee404681e30006084405380eb01e1000e02c8003088a0414225408d80aa02ec08b821103da061c04680f08177036405d81f2820b0fac0f440ed820a08440fb811502a61dca075c0ed01d50bae06980dc83e3005c04080aa82df07c43d183768107157429c85630aa215340418530813b05bc04e41ef8c26051435b411b858e046c175400f801e0d52038c07103dd05fe135817e83af043c0eb42ab839e0aaa153c32106d902de1fa80b7054d101e02b8053003d0fd60d181a1034a1aea1b9c3730e59080e0ca87a301320aa427741fd882a080c25681fd09210bfe1fa82fe86a30d442de43ff850e17a21fac247049218e21f9c03d0c150fae123869884e71e1c023827287cf0f9c14682810be90f9e267827f0991041e083827900e50f8e04a827886ab07443e7835487bf180414385f8826f070409b43db808a07143f843bf8c8204ec3774205828a04f431341b9827a183a04cc09909ce0f7c0dc409987be08142734095812a02620e6c1cd03c50cce27e8599066617fa1dac57909460a342bb411f866e047a1d8c4bb051a17821d3c5e50bda0a1c260427b84f605d206bc0d703c50e9636e813d0e110e8e179870b06d9))) (q (q (ReplayFast.packedGroup 6 0x15c09083830716079c1bc80010791019e17c802b04ca0c641cb81a702ba005a031c0770e7e1bec3978727014e018c13780390a8e04b425e8147021a021c05240618152003c2c5806900ca019c008825100a600fc02e806d028602541c1838700c20f441fd87030ebe057416580a701220bec00b8405007102560d1802b02420f14165877080c302a4007858b00ca019c008803f00da050c128806900ba0e0c1e380610e0e1bfc05382f90f91018602981a3005602a4007858b00ca019c008825107160de43f2838707f60e0c1e383d1007e01b40a1813900ba0f843b382cb014e0184185803904b20a7c0a6848680db09d415f80f1092e147a029c03f0152162c008825100a2003c00480530d961b0c35e86c905f209940a1825480a702a4028858b0012004412880530152162c008805104a20024007806d09de076c19e80ba80db02a402887b480af00240d3872080a706840ae809e803f04542de40198056167200bc00300ae00bc00b805b0022006401d8507003e014410d80ee803f005c1f9809500ad005e02b802f002e01b4028815f00a605d400f816902d602e404ac1b30399017e0e0805e80af1ee402b4085810a093c17980ce810b00bc001851c80df0f9c2f74057836a015a036c06d04c2057a02fc053025e05b428380410109015e15480a08083014c02b81c6806f0a9c0b483a28047000c011403382d205d2011c037004618bc01987b90f6e093c02087390e4a0d4401c873b021e088418c83c10be2179c1db841b074d00de39d826b04ca00dc331404183a2008c317802f049e010429487cf01290106011862f049e1c9401780410e721cec33181350e5a017c0e882ee80bf01bc13c404180461ee4317402380821ce4024802280831cec00180eb06b6198c1c383fb01d200de294872c804718bc012802302ba1c7439d82cb0e7a0d640cc834f07120fb42d78734804718bc33180a305ae1c9401b80ed0e7a008c0b382d9008209e439d805f020b06ac004405f84d605f4297805f0e5a097c37c40ed8c5e188c12082d70e4902ee05386ce815f0a2c14484d0815706d40d980b903860642044c1a703520132035c0030fce09442108149015500861c18790801301ac13680210c8e022400486a10fce094430880370d4e08ec01886a5009a0a5c18f822d079a0f743f182950d2602b408b83e280d7008432380af0d4601ac12e40af815e022401086470fce1ee411d824d0d4e1a9430886a1006e09bc14b822d07960f4c30f80ba815f099435540898d52008432381370099008605786a900421844355802f007e1a84061867d007a022402d40af80421ee430840218d560b2c13580af0d52028c01081590d161f0c09d81490cf9008635580ed0d4609ac05180770d3e057c010838b07b2097c13686a704920a4a010c0210f4a0132076c6ab015e1aa4051802104ae09bc16b86a0815f03b412580a300420514057823f0d4219f40238173093503b618c86aa8177056c34540898d52093c35086ab047603b435186a100061a9c085800f0c8e1aa4168822306320b1411d813f02b21a2c0bf80bb01860fdc1fc83d106ba04143f484e905ce0d2419a8088827f01d40af410b84d6191c0ae810b009904de16e86a702ba042e05b81b506461aa207bc0bd0729001e05182cb08e20d841c580070ee900e628985110a2a13fc01c83450a1d00e60018489022203dc286832f042604dc11083b90776047c1fe8311061e1394285809b04ee00e43d084eb00fe042a01cc20d007205440c283a2826f077c26e40f78a22000c24480f704660a3c28240f7800603da09ac7dd01d104ce0ac836c825b0f841b2806081ff0b5409640bd834602f2038c0ff00e104c607f833e825703fc1c0412781fe0d8a08fc0ff06fd046e0228134822b0a3c25840f381e60f92089c02b0f01042e03a83a2820f04e40a186ec81f304e40a1865481ef122428582870a21031e322813d0c9902f60d2804c813f02f435b405184c2162a01fc02f007d00d605e86b7059e00d43d480bd0d6e014401a86b90d620994128861304e60934357826f0a8e050434f841101b90146028807d800614a201ac0bd0d6e014435c82cb0cfe1ee430981c9004a00d43f3800904761abc0ad868d05f604741b0809f070613cc0f38281045d014605e86b70c9201443dc861280a302f435b805105ae1aba028c6b900a20d7c0a0869f0092072438680bd0d6e031c03e868c818f00dc11180a30d7209ac028835f02821a7c38681930092072401482fb0f3618a408381e502c204dc34a407d82d204c40e0819680a3012435c8029017a1adc16782cb07060e2c1d4837104d6028c3bc82370f1e01f435880070d1a014411d8361039203dc16c8169058204c43e2831d036e07040f281830d2901461c583710d7208dc00382cb018e014435a40c7809202f435b82cf0f52072205ec0030d72031c35880bd04d614a432440bd8d720c6416e80bd03de184c0018495014619240ad837b0d19031e35c831905ba02f40f7861305f2099427940bd8006031c35a82470d720c6416586af05a202f41738337009902f616882230d720fbc05e868d0f7e168c02640bd805e042c34f801701f204f4036867f02d200f420f87b1003e0e640e081c5017903e635c858f01f1042e123833d02860b441fa811a81f3056c32440f78092) (ReplayFast.packedGroup 6 0x5c242815102bd008e0018037019e007c24281510476008a01bc00300a608ec1788037000e0254076804b013100de11d8003019e0564011c043016d000e11d82f1019e00dc001803900460a3c0a74023807208ec17880cf006e000c00f808503be008c003821d077a0e4c0288283024604cc14780ae8047007c0ef80cf0006084c042806303fe0824019828f02e605440c280ef02360cc41a2802301fa03ec026834100e2102c18783ab015e055c2c4404d868a0cc40fc8327064a06cc0bb81bd075e0eb41db812b08020a94186879303161a3a011c331003e077c10982190442021c09183b9069e013408f830f0045018e14780a8807308ec17880cf006e000c00f8085021e00e4105806303be08640918283051e05cc026814c80c7007c10380330416043416d828702a206141d185528073007c087823b05e2033c01b8003010a001c10f83bd072600e40918051051e007c08680b3014101460ef85c48073007c087821f050604cc14780390299000e00f80850042000c0ef822104320f041dd8123076e0ff4028828500ea145c03185f680eb007c02681330532001a031c20b000e04cc2f980e703ea121c3c981dc80a3077c001823b0176040c10580070266014405a8081026d0146181808f054204da01bc01f010a012401b80210006012c0ef80bb0206082c04780b5026d00de1478036807302cc0a44037803e01240478249051202940a98039023a082c087832f00c5007e028803700ea007a048c09101fd01d6144828d027d014601b8047025e0a2c2de4037803e025c08280cf013600dc3c380d301e201d406e80df0082078402841058806060204bc097051a0502079c165019d02de179816e814f02f40828742814700840b8817480c302dc0da8033821601842c684ed0b0200cc2c3406180c2059c08b810b022a00cc051406182160a1c147828d0b0a05ec2bd8039041a08cc214857d07820df4053806103ae15fa053c28f02f60a34277858500720834143857b046615f421483bd081e0cbc1dc81110426029c3eb857e814f0c6418b8130810b0b9404240978b860a04097405780ae173a042c095004101fe312834f00cb08141df40518422057a027c001009d008e0578149068a04a2009c07f00ca02140078023007e00bc06782f304be004c06f809701a60d0c12d4023807e008c3dc82cb00a204241b9826f0a5e0f54053408580fe0214065c17f0bde0ffc09640a78f721d0409a803f0e550196004802b00fe1ee439f82c7030601940d5832b0e6d01fe00486330f2618b200fc01f0b7216fc19785bd014e05f403f859103a600dc0658565024a0c44079407f8b8216ec1a285350b7a16fc170801f0b720cbc06980df00fe073c085820d079e0c6a00fc187003e16c20c3c0a704660d342de415782460132085c57102ae0a342b7401b87be042a009c0130035060e00e86428167082c059410982120cec176414184fe0502061c64b0d961af436480c30d05027e367813d0d0d017e04f84068007000c02f41818006103200fc003003d01be001806e8083027c020417f80060f9a0bec00306a105ee00183b480af000c02b4179800609ea0bac003057d05ce00181fc82e3000c24b416f800612e20b3c0030951055e00184a082a7000c24a414f800611fa0a6c0030995052600184c68283000c259413f800612ba09bc003099904be00184b4825b000c261411d800612fa08dc0030919045e00184a4822b000c240410d8006127a085c00309a5040e001848e81df000c24140ed8006133a05dc00309a102be001848a8153000c24840a7800612c2052c0030989028e00184a68143000c24c409f8006074204ec069028a001a04cc01700d318ec01a87930c69011e2f085b50a12176c2e58033821e13c4034820b04d21f5a012c0990c19001e00b874d006616a400380030a520b2c01985a90c72009408e8383078e008400386e70e8e029c02382870c3e0272023c025023a0e0c1e3836702b60a0c30f86fc806718e400180470cd200cc37e851b02e900ce0018032808f0b2c31c80250006056c37e809f02420e0c1e883c7008e028429480a68143000c30f85290e8d027e01a81ab0e9d011e00185290e8e0f841378161008e1d1204ec15b0df9001e334874d002e18e417f80068037000c0e8801b05dd01b6166806c81330514339405580aa1b3a04ac2df05c6014a048c3910fd101661088058810f0cc41a083c30441017e088810f091d016604c8016809b05441b6403d82da03c408d402189c2156c001849b0a9601ec29b84f10ac10076010801d005e1ee402d8771007a0d1a010c76f0f721dc40108243007e1d62010c00f0cee007400184930a7a01ec26d401d84a201643a1804d000607443b88021003a1bc200ac0b1002901660e782510ee201940a18052804301343b7823b049e1ee43ac877100da04f401081e702061da200ec05f003a01640588077802a0132036c2cb0c390056163801480d310a43e9841a80cf194c09e865e80cb160c155802280c7077c2e84061821a027202bc0af0761014e001855f093a0a342a640518e4e0cdc395401185d6078a007c0490152162c007805100d20194008823b04a200fc13a80530056018403182c700ae1cc437b82fb0632057400b81a702420e1c1fd83070e65015e163802b007e019c394826f02ba)) (q (ReplayFast.packedGroup 5 0x360058033019e078400381b302b20032005c193001d002600282010c4a1fa40d840078012002c019803702ba022400380130b5a0c64010400f800a0042004c0050012002c0084009801600cc01b800501ee029c05e80090356199c0758740801700640188017032600dc00280cf003e05840ad801503c21e5c210800f0026002c05c803d008a0aec0aa400f8032056c00a81e100fa05e4051400b800a01940078625040200ac1e282fb07060e2c1e8837907e2052c005877c8033005c0c98037000a033c00a80f302be01b4303816b02a204841c5838906f20da41f681e1000600641b5831d00360194011832c80370b6c0278068803300d400782da802f06b400ac00501c5004e002809c801f001402581450371001600280cf007e0bcc051400d8746028a002c017005e001402d80d1007603340674005819e08ec00f8017007e00dc007804902c200140ac8019002600340c9811903c606dc00a801b027a0c6401481ab0b42007436e4029818e19e400ec26b01e9006e00d81ab018e1a3c35f80910d09006e37787090b4202443ab4015806e027c0d5801c801b007c0ac801903f200cc0d6821d07720ecc00d8183005a005437686730d9e1d5438b80290019005609e8687002a1b7a016c707027a1b6a00dc06d003600b402083a504d600a401c80c30cf2038434740418daa04f437940398e1a0e2c1bc8383075200a404180bf01ca07ac21382f7081100b606385a10cb2196c328865d0056038200dc01f05f61e3406385a100ce0f14058838302260f4425b814a8033073c0ec80f9020e1e340214005807e0bcc00f800503be032a002c16d02d2003c00b803f05e6048c0b0801f03f2012400980d90a0e010410e803907760b1c1fe805300be01740498051005a0064002812107060e1c1e883fb00360fc40748319009a1c12029c01f002e07e40248013043a0eec1fe85070082048c01c80ad005a01460c98058805b01040248013002e07e40078033005a0ae4039801900360c6403b804d866e01ba00dc183066e006c2b9835280330064133804d0d96060c3c98764809b0b1c090838707f60c64074839b0e0100e60a385a50439005e00b803f001e033c0af815105e6007c0b98419050e00e2025c68502761852021c1fb028604e436c40398652040201bc2cf0f4e00e401b87b901b6033a01cc15900c200de03582cf019e00dc01c815102be1e9c06640398f7200dc06782cf00721e9c0b180cd0156037201cc7b9002100de3dc8420804701fc2d440038046023c01180d5000608ec01b80cf0072056406281e1073a0db40b740398046035c06240378046023400180cf003e) (q (ReplayFast.packedGroup 2 0xe0c1e8800903c21c2c1c58379039e07e400f821d0772084c06e80c90022011c02b830500aa009413f80c1004e000403d80790116043c0934011800a094a007c00b0066000c0ae800d019e05840ac80050c0e01b4090838307a200240f0870b0246073c0fc801f043a0ef41d680dd0192094c2e685890b25) (ReplayFast.packedGroup 1 0x2a00040058033000e06ca000c037001600cc002800f0006057400680cf02c20564303806d0242)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12151 : (runProg 5 (evenMask 217) (s12151,get4 s12151 0) p12151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h76 h82 h84 h86 h88 h98 h104 h106 h108 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R u112 (R (R (R (R Z2502 u80 80) u104 104) u108 108) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2505 u80 80) u104 104) u108 108) u111 111) 112)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u105 := (R u110 (R u106 (R u98 Z2167 98) 106) 110)
  have u122 := (R u110 (R u106 (R u98 Z2179 98) 106) 110)
  have u74 := (R u110 (R u106 (R u98 Z2180 98) 106) 110)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u106 Z2375 106) 110) 112)
  have u102 := (R u112 (R u110 (R u106 Z2385 106) 110) 112)
  have u78 := (R u112 (R u110 (R u106 Z2387 106) 110) 112)
  have good : Claims4 f s12151 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1506,Z3830,(R (R (R Z5872 u120 120) u124 124) u126 126)⟩,⟨(R u86 Z276 86),(R u40 Z2034 40),(R Z4754 u78 78),(R (R Z7062 u74 74) u105 105)⟩,⟨(R u15 Z732 15),(R u113 Z2745 113),(R (R (R Z5145 u78 78) u96 96) u120 120),(R Z7463 u108 108)⟩,⟨(R Z1260 u17 17),Z3465,(R (R Z5556 u102 102) u120 120),(R Z1260 u17 17)⟩⟩,⟨⟨(R u1 Z36 1),(R (R Z1631 u24 24) u64 64),Z3880,(R Z6774 u108 108)⟩,⟨(R u40 Z357 40),Z2250,(R Z4815 u96 96),(R Z7109 u74 74)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R u49 Z2921 49),(R Z5223 u84 84),(R Z7641 u118 118)⟩,⟨(R u18 Z1299 18),Z3539,(R Z5663 u102 102),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u40 Z1825 40),(R (R Z4186 u78 78) u126 126),(R Z6882 u122 122)⟩,⟨(R (R Z482 u12 12) u42 42),(R u113 (R Z2540 u97 97) 113),(R (R Z4871 u102 102) u109 109),(R (R Z7144 u74 74) u122 122)⟩,⟨(R u18 Z984 18),(R Z3093 u64 64),(R (R Z5272 u84 84) u109 109),(R Z7686 u122 122)⟩,⟨Z1369,Z3618,(R (R (R Z5724 u96 96) u102 102) u126 126),Z1369⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z1922 u97 97) u102 102) u109 109),(R Z4426 u96 96),(R Z6970 u122 122)⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z2665,(R (R (R Z5070 u78 78) u84 84) u120 120),(R Z7331 u122 122)⟩,⟨Z1129,Z3324,(R (R (R Z5311 u84 84) u120 120) u126 126),(R Z7816 u122 122)⟩,⟨(R u76 Z1423 76),Z3739,(R (R Z5787 u120 120) u126 126),(R u76 Z1423 76)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),Z1513,Z3854,Z6715⟩,⟨(R u15 Z320 15),(R u40 Z2042 40),(R (R Z4759 u78 78) u102 102),(R (R Z7067 u74 74) u122 122)⟩,⟨(R u79 Z751 79),(R Z2776 u22 22),(R (R Z5154 u78 78) u120 120),(R Z7487 u122 122)⟩,⟨Z1282,Z3493,(R (R Z5579 u109 109) u124 124),Z1282⟩⟩,⟨⟨(R u18 (R u1 Z41 1) 18),(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3884,Z6790⟩,⟨(R u88 Z391 88),(R u63 (R u15 Z2420 15) 63),(R Z4825 u126 126),(R Z7115 u74 74)⟩,⟨Z926,Z2978,(R (R Z5232 u84 84) u120 120),(R Z7658 u118 118)⟩,⟨(R u18 Z1306 18),Z3553,(R Z5686 u126 126),(R u18 Z1306 18)⟩⟩,⟨⟨Z141,(R u40 Z1836 40),(R (R Z4210 u84 84) u96 96),(R Z6890 u74 74)⟩,⟨Z512,(R u49 Z2546 49),(R Z4881 u124 124),(R (R Z7164 u74 74) u108 108)⟩,⟨Z1037,(R u63 Z3137 63),(R (R Z5279 u84 84) u102 102),(R Z7724 u108 108)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3644,(R Z5753 u102 102),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z226 65),Z1934,(R Z4462 u124 124),Z6989⟩,⟨(R u15 Z634 15),Z2670,(R (R Z5104 u78 78) u96 96),Z7374⟩,⟨(R u88 Z1156 88),Z3357,(R Z5470 u120 120),(R (R (R Z7842 u105 105) u118 118) u122 122)⟩,⟨Z1470,Z3765,(R (R Z5794 u102 102) u124 124),Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R (R Z1549 u78 78) u96 96) u126 126),Z3861,(R Z6736 u74 74)⟩,⟨(R u79 Z335 79),(R (R u40 Z2051 40) u48 48),(R (R Z4767 u78 78) u126 126),(R (R Z7081 u74 74) u122 122)⟩,⟨(R u15 Z766 15),(R u63 Z2815 63),(R (R (R Z5162 u78 78) u102 102) u120 120),(R Z7587 u122 122)⟩,⟨Z1287,Z3500,(R (R Z5599 u96 96) u102 102),Z1287⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),Z1789,(R Z4014 u102 102),Z6826⟩,⟨(R u1 Z414 1),(R u113 Z2525 113),(R (R Z4850 u96 96) u102 102),(R Z7120 u74 74)⟩,⟨(R Z965 u84 84),(R u63 Z3025 63),(R (R Z5256 u84 84) u124 124),(R Z7665 u118 118)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),Z3579,(R (R Z5708 u96 96) u102 102),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩⟩,⟨⟨(R u76 Z172 76),(R u98 Z1860 98),Z4322,Z6917⟩,⟨(R u79 (R u76 Z543 76) 79),(R u49 Z2597 49),(R (R Z4902 u120 120) u126 126),(R (R Z7171 u74 74) u122 122)⟩,⟨(R u86 Z1051 86),(R (R Z3200 u46 46) u64 64),(R (R Z5290 u84 84) u124 124),(R (R Z7732 u118 118) u122 122)⟩,⟨Z1395,Z3663,Z5762,Z1395⟩⟩,⟨⟨(R u65 Z237 65),(R u40 Z1983 40),(R Z4510 u126 126),(R (R Z7030 u108 108) u122 122)⟩,⟨Z676,(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R Z5114 u78 78) u126 126),(R (R Z7397 u118 118) u122 122)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3378,(R (R Z5539 u96 96) u120 120),(R (R Z7852 u118 118) u122 122)⟩,⟨(R Z1494 u95 95),Z3794,(R (R (R Z5815 u102 102) u120 120) u126 126),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 (R u15 Z1573 15) 63),Z3873,(R (R Z6747 u74 74) u122 122)⟩,⟨(R u79 Z344 79),Z2193,(R (R Z4779 u84 84) u109 109),(R Z7104 u74 74)⟩,⟨(R u18 Z879 18),(R u40 Z2871 40),(R (R Z5171 u78 78) u126 126),(R Z7631 u122 122)⟩,⟨Z1295,Z3519,(R (R Z5650 u120 120) u124 124),Z1295⟩⟩,⟨⟨(R u1 Z104 1),(R Z1815 u97 97),(R Z4130 u78 78),Z6836⟩,⟨(R u65 Z446 65),(R u113 Z2530 113),(R Z4866 u124 124),(R (R Z7126 u74 74) u118 118)⟩,⟨(R u18 Z972 18),Z3086,(R (R (R Z5266 u84 84) u96 96) u124 124),(R Z7679 u108 108)⟩,⟨Z1357,Z3614,(R (R Z5719 u96 96) u102 102),Z1357⟩⟩,⟨⟨(R u76 Z185 76),Z1896,(R Z4362 u124 124),Z6933⟩,⟨(R u76 Z599 76),(R u113 Z2624 113),(R (R (R Z5062 u78 78) u84 84) u96 96),Z7304⟩,⟨(R u88 (R u86 Z1104 86) 88),Z3317,(R (R Z5302 u84 84) u126 126),(R (R Z7796 u118 118) u122 122)⟩,⟨Z1405,Z3694,(R Z5767 u126 126),Z1405⟩⟩,⟨⟨Z256,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R Z4610 u102 102) u120 120),(R Z7053 u74 74)⟩,⟨(R Z695 u46 46),(R u49 Z2706 49),(R (R Z5135 u78 78) u120 120),(R Z7429 u108 108)⟩,⟨Z1241,Z3418,(R Z5548 u120 120),Z1241⟩,⟨Z1500,Z3811,(R (R Z5837 u124 124) u126 126),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1507,Z3847,Z6243⟩,⟨(R u86 Z285 86),(R u40 Z2036 40),(R Z4755 u78 78),(R (R Z7063 u74 74) u108 108)⟩,⟨(R u15 Z741 15),Z2755,(R (R (R Z5147 u78 78) u96 96) u126 126),Z7465⟩,⟨(R Z1261 u17 17),Z3488,(R (R Z5557 u102 102) u124 124),(R Z1261 u17 17)⟩⟩,⟨⟨(R u1 Z37 1),(R u49 (R u1 Z1675 1) 49),Z3881,Z6776⟩,⟨(R u40 Z366 40),(R Z2318 u46 46),Z4816,(R Z7110 u74 74)⟩,⟨Z917,(R u49 Z2932 49),(R (R Z5224 u84 84) u96 96),(R Z7642 u122 122)⟩,⟨(R u18 Z1302 18),Z3540,Z5664,(R u18 Z1302 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1826,(R Z4194 u84 84),(R (R Z6883 u118 118) u122 122)⟩,⟨(R (R Z483 u12 12) u42 42),Z2541,(R (R Z4874 u102 102) u124 124),(R (R Z7147 u74 74) u108 108)⟩,⟨(R u18 Z985 18),(R Z3096 u64 64),(R (R Z5274 u84 84) u120 120),(R (R Z7687 u118 118) u122 122)⟩,⟨Z1370,Z3619,(R (R Z5729 u96 96) u120 120),Z1370⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1923 u97 97) u109 109),Z4430,(R Z6977 u108 108)⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),Z2666,(R (R (R Z5072 u78 78) u84 84) u126 126),(R Z7338 u108 108)⟩,⟨Z1141,Z3325,(R (R (R Z5312 u84 84) u124 124) u126 126),(R (R Z7834 u105 105) u108 108)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),Z3741,(R (R Z5788 u124 124) u126 126),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),Z1516,Z3858,Z6728⟩,⟨Z323,(R u40 Z2043 40),(R Z4760 u78 78),(R Z7070 u74 74)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z2778 u22 22),(R (R Z5157 u78 78) u102 102),Z7567⟩,⟨Z1283,Z3495,(R (R Z5584 u120 120) u124 124),Z1283⟩⟩,⟨⟨(R u18 (R u1 Z43 1) 18),Z1765,Z3886,(R Z6817 u122 122)⟩,⟨(R (R Z401 u80 80) u104 104),(R u63 (R u15 Z2421 15) 63),(R Z4838 u96 96),(R (R Z7116 u74 74) u118 118)⟩,⟨(R Z941 u17 17),(R Z2989 u42 42),(R (R Z5238 u84 84) u102 102),(R Z7659 u122 122)⟩,⟨(R u18 Z1308 18),Z3572,(R (R Z5700 u109 109) u124 124),(R u18 Z1308 18)⟩⟩,⟨⟨Z160,(R u40 Z1837 40),(R Z4214 u84 84),(R (R Z6896 u74 74) u108 108)⟩,⟨(R u15 Z531 15),(R u49 (R u18 Z2548 18) 49),(R Z4882 u126 126),(R (R (R Z7165 u74 74) u108 108) u118 118)⟩,⟨(R (R Z1045 u17 17) u22 22),(R u63 Z3140 63),(R (R (R Z5282 u84 84) u102 102) u120 120),(R (R Z7726 u108 108) u122 122)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3645,(R (R Z5758 u102 102) u120 120),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R u40 Z1940 40),(R Z4466 u126 126),(R Z7011 u108 108)⟩,⟨(R u79 Z656 79),Z2671,(R (R Z5106 u78 78) u102 102),(R Z7389 u108 108)⟩,⟨(R u88 Z1158 88),Z3372,(R Z5521 u96 96),(R (R Z7846 u108 108) u118 118)⟩,⟨Z1471,Z3773,(R (R Z5802 u102 102) u109 109),Z1471⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u63 (R u15 Z1563 15) 63),Z3864,(R Z6737 u74 74)⟩,⟨(R u79 Z340 79),(R (R u40 Z2052 40) u48 48),(R Z4774 u84 84),(R Z7095 u74 74)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u63 Z2824 63),(R (R (R Z5163 u78 78) u102 102) u124 124),(R Z7604 u122 122)⟩,⟨Z1288,Z3510,(R Z5608 u102 102),Z1288⟩⟩,⟨⟨Z88,Z1796,Z4018,(R Z6828 u122 122)⟩,⟨(R u1 Z415 1),(R u113 Z2526 113),(R Z4851 u96 96),(R (R Z7122 u74 74) u105 105)⟩,⟨(R Z966 u84 84),(R u63 Z3037 63),(R (R Z5257 u84 84) u126 126),(R Z7666 u122 122)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),Z3589,(R Z5709 u96 96),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1869 u104 104) u108 108),(R Z4326 u96 96),Z6919⟩,⟨(R u79 (R u76 Z544 76) 79),(R u49 Z2598 49),(R (R Z4903 u124 124) u126 126),(R (R (R Z7172 u74 74) u118 118) u122 122)⟩,⟨(R u86 Z1057 86),(R (R Z3201 u46 46) u64 64),(R (R Z5291 u84 84) u126 126),(R Z7784 u105 105)⟩,⟨Z1399,Z3665,(R Z5763 u109 109),Z1399⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R Z4546 u96 96) u124 124),(R Z7034 u118 118)⟩,⟨Z682,(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R Z5127 u78 78) u96 96),Z7420⟩,⟨(R u88 (R u86 Z1211 86) 88),Z3388,(R (R Z5540 u96 96) u124 124),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3799,(R (R Z5829 u109 109) u120 120),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1627 u24 24),Z3874,Z6764⟩,⟨(R u79 Z346 79),(R (R (R Z2237 u105 105) u108 108) u111 111),(R (R Z4781 u84 84) u120 120),(R (R Z7105 u74 74) u118 118)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z2881 u24 24) u64 64),(R (R Z5178 u78 78) u109 109),(R (R Z7632 u118 118) u122 122)⟩,⟨(R u18 Z1296 18),Z3524,(R (R Z5654 u96 96) u102 102),(R u18 Z1296 18)⟩⟩,⟨⟨(R u65 Z115 65),Z1818,(R Z4138 u78 78),(R Z6838 u122 122)⟩,⟨(R u65 Z449 65),(R u113 Z2531 113),(R Z4867 u126 126),(R (R Z7127 u74 74) u122 122)⟩,⟨(R u18 Z973 18),Z3087,(R (R (R Z5267 u84 84) u96 96) u126 126),(R (R Z7680 u108 108) u118 118)⟩,⟨Z1363,Z3615,(R (R (R Z5720 u96 96) u102 102) u109 109),Z1363⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z1918 u97 97) u102 102) u109 109),(R Z4366 u126 126),(R Z6941 u108 108)⟩,⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R u113 Z2636 113),(R (R Z5063 u78 78) u84 84),(R Z7305 u118 118)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z3318,(R (R (R Z5304 u84 84) u109 109) u120 120),(R Z7805 u105 105)⟩,⟨Z1407,Z3697,(R (R Z5780 u109 109) u120 120),Z1407⟩⟩,⟨⟨Z262,(R (R Z2029 u111 111) u119 119),(R Z4638 u120 120),(R Z7055 u74 74)⟩,⟨(R u15 Z726 15),(R u49 Z2707 49),(R (R Z5136 u78 78) u124 124),Z7431⟩,⟨Z1247,Z3427,(R Z5551 u102 102),Z1247⟩,⟨Z1501,Z3813,(R (R Z5854 u109 109) u120 120),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1510,Z3848,Z6283⟩,⟨(R (R Z295 u78 78) u102 102),(R u40 Z2037 40),(R Z4756 u78 78),(R Z7065 u74 74)⟩,⟨(R u79 Z747 79),Z2767,(R (R Z5148 u78 78) u102 102),(R Z7467 u122 122)⟩,⟨Z1262,Z3489,(R (R Z5558 u102 102) u126 126),Z1262⟩⟩,⟨⟨(R u18 (R u1 Z38 1) 18),(R u49 (R u1 Z1678 1) 49),Z3882,(R Z6777 u118 118)⟩,⟨(R Z374 u24 24),(R Z2319 u46 46),(R Z4817 u102 102),(R (R Z7112 u74 74) u105 105)⟩,⟨Z922,Z2966,(R Z5225 u84 84),(R Z7655 u108 108)⟩,⟨(R u18 Z1303 18),Z3542,(R Z5669 u120 120),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1828,(R Z4198 u84 84),(R Z6885 u74 74)⟩,⟨(R Z484 u42 42),(R u49 Z2542 49),(R (R Z4875 u102 102) u126 126),(R Z7149 u74 74)⟩,⟨(R u18 Z986 18),(R u63 Z3127 63),(R (R Z5276 u84 84) u126 126),Z7702⟩,⟨Z1375,Z3620,(R (R Z5738 u96 96) u109 109),Z1375⟩⟩,⟨⟨(R u65 Z221 65),(R u40 Z1927 40),(R Z4434 u102 102),Z6979⟩,⟨(R u15 Z621 15),Z2667,(R (R Z5093 u78 78) u102 102),Z7340⟩,⟨Z1145,Z3326,(R (R Z5455 u96 96) u102 102),(R (R (R Z7835 u105 105) u108 108) u118 118)⟩,⟨Z1447,Z3756,(R (R Z5791 u102 102) u109 109),Z1447⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u17 17),Z1519,Z3859,(R Z6729 u118 118)⟩,⟨(R u79 Z328 79),(R u40 Z2046 40),(R (R Z4763 u78 78) u109 109),(R Z7071 u74 74)⟩,⟨(R u15 Z760 15),(R u63 Z2811 63),(R (R Z5159 u78 78) u102 102),(R Z7573 u108 108)⟩,⟨Z1285,Z3496,(R (R Z5585 u120 120) u126 126),Z1285⟩⟩,⟨⟨(R u65 Z62 65),Z1787,Z3915,(R Z6823 u105 105)⟩,⟨Z406,(R u49 Z2514 49),(R Z4848 u126 126),(R (R Z7117 u74 74) u122 122)⟩,⟨(R Z943 u17 17),(R Z2990 u42 42),(R (R Z5244 u84 84) u120 120),(R Z7662 u108 108)⟩,⟨Z1315,Z3575,(R (R Z5706 u120 120) u126 126),Z1315⟩⟩,⟨⟨Z164,(R u98 Z1847 98),Z4314,(R Z6898 u74 74)⟩,⟨(R Z536 u12 12),(R u49 (R u18 Z2550 18) 49),(R Z4891 u120 120),(R (R (R Z7166 u74 74) u108 108) u122 122)⟩,⟨(R (R Z1046 u17 17) u22 22),Z3182,(R (R (R Z5283 u84 84) u102 102) u124 124),(R Z7730 u118 118)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3647,(R (R Z5759 u102 102) u124 124),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),Z1977,(R Z4470 u96 96),(R Z7028 u108 108)⟩,⟨(R u79 Z658 79),(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R Z5112 u78 78) u120 120),(R Z7395 u118 118)⟩,⟨(R u88 Z1161 88),Z3375,(R Z5531 u126 126),(R (R Z7847 u108 108) u122 122)⟩,⟨Z1479,Z3774,(R (R (R Z5808 u102 102) u109 109) u120 120),Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u63 (R u15 Z1569 15) 63),Z3866,(R Z6745 u74 74)⟩,⟨(R u79 Z341 79),(R Z2107 u42 42),(R (R Z4775 u84 84) u102 102),(R Z7096 u74 74)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u63 Z2826 63),(R (R (R Z5164 u78 78) u102 102) u126 126),(R (R Z7626 u108 108) u122 122)⟩,⟨(R u18 Z1290 18),Z3514,(R (R Z5623 u102 102) u124 124),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1813 u97 97),(R Z4038 u120 120),(R Z6833 u105 105)⟩,⟨(R u1 Z420 1),(R u113 Z2527 113),(R (R Z4856 u96 96) u120 120),(R (R Z7123 u74 74) u108 108)⟩,⟨(R Z967 u84 84),Z3079,(R (R (R Z5259 u84 84) u96 96) u102 102),(R (R Z7673 u105 105) u108 108)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),Z3591,(R (R Z5714 u96 96) u120 120),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩⟩,⟨⟨(R u76 Z178 76),Z1873,(R Z4350 u109 109),Z6929⟩,⟨(R u79 (R u76 Z545 76) 79),(R u49 Z2610 49),(R (R Z5059 u78 78) u84 84),Z7294⟩,⟨Z1063,(R u63 Z3239 63),(R (R Z5298 u84 84) u109 109),(R Z7794 u118 118)⟩,⟨Z1401,Z3668,(R Z5765 u120 120),Z1401⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2025 u104 104) u111 111),(R (R Z4550 u96 96) u126 126),(R Z7035 u122 122)⟩,⟨Z692,Z2700,(R (R Z5129 u78 78) u102 102),(R Z7422 u122 122)⟩,⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),Z3397,(R (R Z5541 u96 96) u126 126),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3800,(R (R Z5835 u120 120) u124 124),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1628 u24 24) u64 64),Z3875,Z6767⟩,⟨Z349,(R (R (R (R Z2238 u105 105) u108 108) u111 111) u123 123),(R (R Z4782 u84 84) u124 124),(R (R Z7106 u74 74) u122 122)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z2912,(R (R (R Z5191 u78 78) u120 120) u126 126),(R Z7638 u108 108)⟩,⟨(R u18 Z1297 18),Z3525,(R (R Z5660 u96 96) u120 120),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z117 65),(R u40 Z1823 40),(R Z4142 u78 78),(R Z6875 u108 108)⟩,⟨(R (R Z455 u74 74) u105 105),(R u113 Z2533 113),(R Z4868 u102 102),(R (R Z7140 u74 74) u108 108)⟩,⟨(R u18 Z974 18),Z3091,(R (R Z5268 u84 84) u102 102),(R (R Z7681 u108 108) u122 122)⟩,⟨Z1364,Z3616,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1364⟩⟩,⟨⟨Z194,(R (R (R Z1919 u97 97) u102 102) u109 109),Z4370,Z6943⟩,⟨(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),Z2647,(R (R (R Z5064 u78 78) u84 84) u102 102),(R Z7306 u122 122)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z3320,(R (R (R Z5305 u84 84) u109 109) u124 124),(R (R Z7810 u108 108) u118 118)⟩,⟨Z1409,Z3703,(R (R Z5781 u109 109) u124 124),Z1409⟩⟩,⟨⟨(R Z270 u22 22),(R u40 Z2031 40),(R (R Z4730 u124 124) u126 126),(R Z7056 u74 74)⟩,⟨(R u15 Z727 15),(R u49 Z2713 49),(R (R Z5137 u78 78) u126 126),Z7441⟩,⟨Z1248,Z3456,(R Z5553 u102 102),Z1248⟩,⟨Z1503,Z3823,(R (R Z5856 u109 109) u126 126),Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1512,Z3849,(R Z6713 u74 74)⟩,⟨(R u15 Z308 15),(R u40 Z2040 40),(R (R Z4757 u78 78) u96 96),(R (R Z7066 u74 74) u118 118)⟩,⟨(R u79 Z748 79),(R Z2775 u22 22),(R Z5149 u78 78),(R Z7486 u118 118)⟩,⟨Z1273,Z3491,(R (R Z5578 u109 109) u120 120),Z1273⟩⟩,⟨⟨(R u1 Z40 1),(R u49 (R u1 Z1679 1) 49),Z3883,(R Z6778 u122 122)⟩,⟨(R u88 Z385 88),(R u63 (R u15 Z2417 15) 63),(R Z4821 u109 109),(R (R Z7113 u74 74) u108 108)⟩,⟨Z923,Z2976,(R (R Z5226 u84 84) u102 102),Z7657⟩,⟨(R u18 Z1305 18),Z3543,(R (R Z5679 u102 102) u126 126),(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u40 Z1835 40),(R Z4206 u84 84),(R Z6889 u74 74)⟩,⟨(R (R Z485 u12 12) u42 42),(R u49 (R u18 Z2545 18) 49),(R Z4878 u109 109),(R (R Z7151 u74 74) u122 122)⟩,⟨(R Z995 u24 24),(R u63 Z3128 63),(R (R Z5277 u84 84) u102 102),Z7709⟩,⟨(R Z1388 u95 95),Z3642,(R (R (R Z5751 u96 96) u120 120) u126 126),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),(R u40 Z1928 40),(R Z4458 u120 120),(R Z6981 u122 122)⟩,⟨(R u15 Z622 15),Z2668,(R Z5103 u78 78),Z7350⟩,⟨(R Z1154 u24 24),Z3352,(R Z5464 u102 102),(R (R Z7840 u105 105) u118 118)⟩,⟨Z1452,Z3763,(R (R Z5793 u102 102) u120 120),Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u86 Z1531 86),Z3860,(R Z6732 u74 74)⟩,⟨(R u79 Z331 79),(R u40 Z2049 40),(R (R Z4765 u78 78) u120 120),(R Z7079 u74 74)⟩,⟨(R u15 Z761 15),(R u63 Z2814 63),(R (R (R Z5160 u78 78) u102 102) u109 109),(R Z7577 u122 122)⟩,⟨Z1286,Z3498,(R (R Z5586 u124 124) u126 126),Z1286⟩⟩,⟨⟨(R u98 (R u65 Z65 65) 98),Z1788,Z3923,(R Z6824 u108 108)⟩,⟨(R u1 Z411 1),(R u49 (R Z2524 u17 17) 49),(R Z4849 u96 96),(R Z7119 u74 74)⟩,⟨(R Z964 u84 84),(R u63 Z3024 63),(R (R Z5247 u84 84) u96 96),Z7664⟩,⟨(R (R Z1336 u82 82) u122 122),Z3578,(R (R Z5707 u124 124) u126 126),(R (R Z1336 u82 82) u122 122)⟩⟩,⟨⟨(R Z165 u12 12),(R u98 Z1848 98),Z4318,(R (R Z6900 u74 74) u122 122)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u113 (R u98 Z2570 98) 113),(R (R Z4901 u120 120) u124 124),(R (R Z7170 u74 74) u118 118)⟩,⟨(R (R Z1048 u17 17) u22 22),Z3195,(R Z5286 u84 84),(R Z7731 u122 122)⟩,⟨Z1394,Z3661,(R (R Z5760 u102 102) u126 126),Z1394⟩⟩,⟨⟨(R u65 Z233 65),(R u40 Z1978 40),(R Z4506 u124 124),(R (R Z7029 u108 108) u118 118)⟩,⟨(R (R Z669 u78 78) u109 109),(R (R Z2697 u84 84) u124 124),(R (R Z5113 u78 78) u124 124),(R Z7396 u122 122)⟩,⟨Z1167,Z3376,(R (R Z5533 u96 96) u102 102),(R (R (R Z7848 u108 108) u118 118) u122 122)⟩,⟨Z1490,Z3793,(R (R (R Z5814 u102 102) u120 120) u124 124),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 (R u15 Z1572 15) 63),Z3868,(R (R Z6746 u74 74) u118 118)⟩,⟨(R u79 Z343 79),Z2191,(R Z4776 u84 84),(R (R Z7102 u74 74) u108 108)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u40 Z2862 40),(R (R Z5169 u78 78) u120 120),(R Z7630 u118 118)⟩,⟨(R u18 Z1293 18),Z3517,(R Z5640 u120 120),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1814 u97 97),(R (R Z4122 u78 78) u84 84),(R Z6834 u108 108)⟩,⟨(R u1 Z426 1),(R u113 Z2529 113),(R (R Z4858 u96 96) u126 126),(R Z7125 u74 74)⟩,⟨Z969,Z3085,(R (R (R Z5265 u84 84) u96 96) u120 120),(R (R Z7676 u105 105) u118 118)⟩,⟨Z1341,Z3613,(R (R Z5717 u96 96) u102 102),Z1341⟩⟩,⟨⟨(R u76 Z182 76),Z1894,(R Z4358 u120 120),(R Z6931 u122 122)⟩,⟨(R u79 Z557 79),(R u113 Z2623 113),(R (R Z5061 u78 78) u84 84),Z7295⟩,⟨Z1075,(R (R u63 Z3247 63) u64 64),(R (R Z5300 u84 84) u120 120),(R Z7795 u122 122)⟩,⟨Z1403,Z3690,(R Z5766 u124 124),Z1403⟩⟩,⟨⟨Z247,(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z4590 u102 102),(R (R Z7036 u118 118) u122 122)⟩,⟨(R Z694 u46 46),(R u49 Z2705 49),(R Z5130 u78 78),Z7426⟩,⟨Z1235,Z3417,(R Z5542 u102 102),Z1235⟩,⟨(R (R Z1499 u95 95) u125 125),Z3810,(R (R Z5836 u120 120) u126 126),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z1630 u24 24) u64 64),Z3878,Z6768⟩,⟨Z353,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z4783 u84 84) u126 126),(R Z7107 u74 74)⟩,⟨(R u18 (R Z888 u17 17) 18),(R u49 Z2920 49),(R (R (R Z5192 u78 78) u124 124) u126 126),Z7640⟩,⟨Z1298,Z3538,(R (R Z5662 u96 96) u126 126),Z1298⟩⟩,⟨⟨(R u65 Z118 65),(R u40 Z1824 40),(R (R Z4146 u78 78) u96 96),(R Z6881 u118 118)⟩,⟨(R Z480 u12 12),(R u113 Z2534 113),(R Z4870 u102 102),(R Z7142 u74 74)⟩,⟨Z980,(R Z3092 u64 64),(R Z5269 u84 84),(R Z7685 u118 118)⟩,⟨Z1366,Z3617,(R (R (R Z5723 u96 96) u102 102) u124 124),Z1366⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1920 u97 97) u102 102),Z4422,Z6968⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),Z2664,(R (R Z5067 u78 78) u84 84),(R Z7330 u118 118)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z3323,(R (R (R Z5310 u84 84) u120 120) u124 124),(R Z7815 u118 118)⟩,⟨Z1412,Z3735,(R (R Z5786 u120 120) u124 124),Z1412⟩⟩,⟨⟨(R Z272 u22 22),(R u40 Z2033 40),(R (R Z4751 u78 78) u84 84),(R Z7057 u74 74)⟩,⟨(R u15 Z730 15),(R u49 Z2719 49),(R (R (R Z5139 u78 78) u96 96) u102 102),Z7458⟩,⟨(R Z1259 u17 17),Z3460,(R (R Z5554 u102 102) u109 109),(R Z1259 u17 17)⟩,⟨Z1504,Z3829,(R (R Z5860 u120 120) u124 124),Z1504⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12151 ok12151)
