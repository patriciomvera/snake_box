import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 8560181070686570725444) (lf 57349)) (node (lf 56628540203047) (lf 123156577386536) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 1004410480989077554) (lf 6510223439) (lf 6510223439)) (node (lf 13429788191944845590572) (lf 91266713174052) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624369291) (lf 3342701) (lf 1044950569519480914) (lf 13624369291)) (node (lf 59927477755949) (lf 1753174) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804037) (lf 990906273405468735) (lf 14832804037) (lf 14832804037)) (node (lf 13724936101522781798484) (lf 115455969345572) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 113259361976336) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 7896161339924160348238) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 990868890009862156) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 891806191956049962) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 92369446043676) (lf 12550643867) (lf 12550643867)) (node (lf 17181409464) (lf 1004423673115541524) (lf 17181409464) (lf 17181409464)) (node (lf 7852630117) (lf 882786895388868628) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 120953527566384) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 172037) (lf 3162443) (lf 9003002007648207601732) (lf 172037)) (node (lf 26940786663461) (lf 1409068) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069898670224) (lf 1044957721445335096) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040714415) (lf 107756703318052) (lf 16040714415) (lf 16040714415))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 119861129461846) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134423) (lf 120953527591004) (lf 14430134423) (lf 14430134423)) (node (lf 8121147447) (lf 1098969576328527910) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 8855401004873196158992) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622839) (lf 127558314950719) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 7674737324360576057356) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 9003056036550084984874) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 119857237147676) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511622) (lf 111057050353700) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040927463) (lf 7674692292762348781588) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 7748569357542543196210) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3359063) (lf 990900776921169990) (lf 581639)) (node (lf 12349415590) (lf 136350985551916) (lf 12349415590) (lf 12349415590)) (node (lf 133605092925651) (lf 1004423676336767044) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192074449) (lf 891816085010481188) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956875) (lf 6346364587667236257808) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688745) (lf 116560715481146) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950489) (lf 7674512144379207122956) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515496) (lf 8560226090190170095654) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 95667712540696) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393259) (lf 909804096918732812) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 9002956940865608237068) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 1044938474622779440) (lf 1056863) (lf 1056863))) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 860229) (lf 945847187588923430) (lf 860229) (lf 860229)) (node (lf 108807751488355205487820840) (lf 891794097328144404) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440925) (lf 990893080339775544) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061028098951397380) (lf 3408225) (lf 1044946171472969802) (lf 9740061028098951397380)) (node (lf 1053944578930204810) (lf 113261912113206) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327135158341) (lf 1044957722384859206) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 990900775847247908) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072140) (lf 7822176171160722800656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 138552693194836) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 1044912086343516172) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 93465736511530) (lf 16712016057) (lf 16712016057))) (node (node (lf 3825410069) (lf 113259898847256) (lf 3825410069) (lf 3825410069)) (node (lf 12685107373) (lf 122605479002132) (lf 12685107373) (lf 12685107373)) (node (lf 876647) (lf 1044916484390027284) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 1098987168514752560) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 100066832859176) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929432590) (lf 107758515421232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255283307) (lf 9002956945263654748180) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 936852083834486844) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 8560199085085080240196) (lf 155655)) (node (lf 96218610196615) (lf 7822347321140702724136) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 1004418177570586674) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 882798990016725028) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 3441009) (lf 9003056064037875679324) (lf 24740957921293)) (node (lf 59926403915789) (lf 2031736) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295802005) (lf 1044957723055947856) (lf 14295802005) (lf 14295802005)) (node (lf 139104933028069) (lf 1098999263142838308) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685277846) (lf 9150566958536455831630) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718556701) (lf 7674647252368028483596) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 8560199070791429079082) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 94568469331996) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 122605479493652) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 945837291111579668) (lf 7852564517) (lf 7852564517)) (node (lf 2105569) (lf 134148204101680) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 7748542346939895201862) (lf 2483134469)) (node (lf 57727649128487) (lf 119858310889516) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 990895278289051708) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946225) (lf 115454224236580) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218744414351) (lf 131956025983066) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 127550597431391) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 8560136018197622521894) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525703317) (lf 85772107743256) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524441) (lf 122604942032908) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 7748542315054057996300) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 1044932977064558640) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 8855256896282189807644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661570228358) (lf 122609640030244) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040911047) (lf 846758101054357524) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 990889781804892210) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 1098987168515063878) (lf 13355835527)) (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 122608700719172) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124957392) (lf 990895278289027108) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11745222795) (lf 9150269686876188377104) (lf 11745222795) (lf 11745222795)) (node (lf 62125695672337) (lf 8265123232001670463546) (lf 62125695672337) (lf 62125695672337)) (node (lf 136353804877976) (lf 666609717912698892) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710125199416) (lf 8560280133385698639910) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268893319) (lf 9297942723055982067736) (lf 10268893319) (lf 10268893319)) (node (lf 138001260044443) (lf 990868890211549196) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695248) (lf 1044912086612508684) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 974959) (lf 909834881834975280) (lf 974959) (lf 974959))) (node (node (lf 778273) (lf 7600833269868454576168) (lf 778273) (lf 778273)) (node (lf 1486246157188972619) (lf 1044926379995160614) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136905372803301) (lf 8117477200926966628372) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 7305793462074738245692) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033271307) (lf 3514795) (lf 8560235120479169036368) (lf 5033271307)) (node (lf 33538393350187) (lf 123157516910646) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132995510293) (lf 1099000917913403462) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 945866977925742628) (lf 16577880243) (lf 16577880243))) (node (node (lf 114358941237388) (lf 94567664025616) (lf 114358941237388) (lf 114358941237388)) (node (lf 133053390676114) (lf 136353804124246) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003407855771) (lf 9002758782482003574796) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615723) (lf 7453313361573549899818) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893333) (lf 131951596797976) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021037) (lf 882786897200971796) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892581) (lf 7748380189865518874644) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 111057922768944) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 116559507521576) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967751) (lf 122609103093808) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 1044916484659019796) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 945859283089244220) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 936856481880997956) (lf 1138821)) (node (lf 100617059360903) (lf 8855446054063609479208) (lf 100617059360903) (lf 100617059360903)) (node (lf 12396716473473078771728) (lf 122607492759602) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194347) (lf 945849385739436068) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997286160605194) (lf 3178869) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12617883818) (lf 119860592590926) (lf 12617883818) (lf 12617883818)) (node (lf 134705007206549) (lf 1004423677276291154) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 7231889380094826070054) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944596496403) (lf 113259361976336) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136297) (lf 8265123246295321624660) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492372788973043740) (lf 7748479264659274694668) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889558125) (lf 8117504234619358806058) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 14228693124) (lf 93464864047140) (lf 14228693124) (lf 14228693124)) (node (lf 16443547845) (lf 1098959680723877908) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 9002857882564526833714) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 7748569368537659473990) (lf 4630814725)) (node (lf 57727649128485) (lf 100067101294636) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033618214931) (lf 1004411581708681284) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926084186161) (lf 134148203610148) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 96218677297294) (lf 138554572243056) (lf 96218677297294) (lf 96218677297294)) (node (lf 16711868629) (lf 134155384815724) (lf 16711868629) (lf 16711868629)) (node (lf 16577781975) (lf 8117450189224807006246) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822122132367603810436) (lf 8855139800492854706200) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 801717705861644300) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 7748569336651822268428) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975708) (lf 936849882931986480) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 103914386186381) (lf 119857237147676) (lf 103914386186381) (lf 103914386186381)) (node (lf 5436399685) (lf 127558314950692) (lf 5436399685) (lf 5436399685)) (node (lf 15503777959) (lf 8117450179329202356244) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 1098976173398786098) (lf 3277077) (lf 3277077)))) (node (node (node (lf 891803995751956615) (lf 3539291) (lf 9002947967751213940810) (lf 891803995751956615)) (node (lf 102816082665643) (lf 117659421818926) (lf 102816082665643) (lf 102816082665643)) (node (lf 981902380739747986) (lf 1004413780866187334) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1990771) (lf 936856480001851428) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 85771570872336) (lf 13892968591) (lf 13892968591)) (node (lf 91882494582086001678942224) (lf 123159127523406) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133398278219) (lf 828739301008506892) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130745) (lf 1098969576329019430) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429642899) (lf 113259898847256) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486385306) (lf 1098955282677489676) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450596896) (lf 81367081975828) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 115457138689183988937637950) (lf 1044942872669356080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 9150359772062875484200) (lf 188431) (lf 188431)) (node (lf 12175328519692063694858) (lf 882798991828877354) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1117024664621465828) (lf 7748569341049868779540) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178789) (lf 8117459208518689669180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033517067) (lf 3260771) (lf 990906274479308880) (lf 5033517067)) (node (lf 24741897609229) (lf 113262180548666) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916741) (lf 990902975072010314) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056519836713138) (lf 1098989367538040868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 8855211853688846254096) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 136354072559706) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 765688909715030028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 7453367404769078444074) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269787) (lf 8265123213309972791320) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 909808493555867668) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 765693303735009300) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 1044949469739221040) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 138549740404776) (lf 6509830161) (lf 6509830161)) (node (lf 113813078204559) (lf 120952655151152) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 91262686642212) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 9003002003250161090620) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 945863681135755332) (lf 1204363)) (node (lf 1035923583082487942) (lf 6715398563727063498796) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132506252353681) (lf 1004410481391730744) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943823) (lf 1098971775351734308) (lf 16040943823) (lf 16040943823))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 122609640243282) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980628) (lf 882796790993518630) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981046451145187346) (lf 123154966773776) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11511308765289750265880) (lf 8855446081551400173658) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709890977949) (lf 7674728317161321299980) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 8560235099588448108586) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143888187405) (lf 1277980) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 107758515421220) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 9002839851673342902292) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 891810590002561074) (lf 3318163) (lf 3318163)))) (node (node (node (lf 107762072780933) (lf 3227987) (lf 9002947965552190685254) (lf 107762072780933)) (node (lf 3825606697) (lf 117659287601196) (lf 3825606697) (lf 3825606697)) (node (lf 12470512451469814947858) (lf 1004417079266902084) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 111225898279995991999184976) (lf 990893079265738788) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 26941189365801) (lf 8265069186607118663734) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711868569) (lf 6936642381429482881036) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 891803992932794406) (lf 2039929) (lf 2039929))) (node (node (lf 954848893111279748) (lf 8855193843688383250456) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 103916399648939) (lf 882782499154460684) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 9002947933666353479692) (lf 778331) (lf 778331)) (node (lf 1139548161054572732) (lf 882808885621522480) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506572181645) (lf 138548935098396) (lf 121506572181645) (lf 121506572181645)) (node (lf 663623) (lf 1004400584578973734) (lf 663623) (lf 663623)) (node (lf 66528037642341) (lf 7453376399873705295892) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408153) (lf 936849884811231288) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2751668241) (lf 3293533) (lf 9002956974950468698186) (lf 2751668241)) (node (lf 102816082649227) (lf 116559910174766) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 1004418178912763974) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 107759387836452) (lf 8255332435) (lf 8255332435))) (node (node (lf 3288473613) (lf 6346436645261274316816) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 909804095509135372) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114361) (lf 909820588183650346) (lf 16712114361) (lf 16712114361))) (node (node (lf 7896026202252887867526) (lf 123155503644696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860077) (lf 1004393986301149204) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821457) (lf 909808493555646484) (lf 17248821457) (lf 17248821457)) (node (lf 2105567) (lf 945864778902454320) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 95668786282536) (lf 1269911) (lf 1269911)) (node (lf 128656686538890) (lf 1044957720505810986) (lf 128656686538890) (lf 128656686538890)) (node (lf 1117024664621465768) (lf 9002947938064399990804) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3309861) (lf 9002920938456868274236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624254603) (lf 3178861) (lf 1098992666073202768) (lf 13624254603)) (node (lf 33538393350181) (lf 123157785346106) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330785941) (lf 111057922941002) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 114356457701412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 8855220860888101011472) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 138553498501216) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 846753699786522636) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 882798992701292586) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 9150666008041444212760) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 1004417076045676564) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 8117333085738890510356) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 1044950569250865200) (lf 17249050865) (lf 17249050865))) (node (node (lf 1315106069458231300) (lf 113260972589096) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 8781650092566125297806) (lf 14966161456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408036) (lf 909818389160312868) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506487) (lf 7453376426261984362564) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 891820485607211076) (lf 90117)) (node (lf 10847144907794660253702) (lf 131952670539816) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7583965263) (lf 891810589130145842) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314358828) (lf 93461709930532) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624500363) (lf 3285391) (lf 9003056058540317540434) (lf 13624500363)) (node (lf 59926672416781) (lf 1785946) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 990906273606893648) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250566740) (lf 1098993765584617508) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013723795) (lf 116557896908816) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 8043735292514105196622) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 1044912086343614476) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 9002902914162754109482) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 92369446043676) (lf 14698127515) (lf 14698127515)) (node (lf 17181409464) (lf 1044916484390510612) (lf 17181409464) (lf 17181409464)) (node (lf 7315693637) (lf 891794094777827348) (lf 7315693637) (lf 7315693637)) (node (lf 2105593) (lf 1098999263142838320) (lf 2105593) (lf 2105593)))) (node (node (node (lf 303109) (lf 3244363) (lf 1044942872938086468) (lf 303109)) (node (lf 31338833174565) (lf 113261241024556) (lf 31338833174565) (lf 31338833174565)) (node (lf 1080987069898670224) (lf 101162318291000) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 108856349163556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 123159664394326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650887) (lf 122610311331932) (lf 16577650887) (lf 16577650887)) (node (lf 7986798647) (lf 9002812839971183280166) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235091) (lf 8265123208911926280208) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107875993) (lf 666609717040283660) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709890928797) (lf 8560181039900245147660) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067245789) (lf 1098971775352274986) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85835946946058649289785356) (lf 123155772080156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 122609103093796) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 7748479269057321205780) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 8117504239017405317170) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 9003002008747719229510) (lf 2617368583)) (node (lf 15570641062) (lf 138550008840236) (lf 15570641062) (lf 15570641062)) (node (lf 118211795902611) (lf 1044942872669577284) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419314385) (lf 909830483788398628) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731956871) (lf 83572547584016) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688721) (lf 117660227125306) (lf 62125695688721) (lf 62125695688721)) (node (lf 136354475983060) (lf 7748299120674179547148) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515448) (lf 9002947947960004640806) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838659603) (lf 6862972505321892069400) (lf 5838659603) (lf 5838659603)) (node (lf 138001394393243) (lf 936825694683004940) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827031) (lf 8560280119092047478796) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 103361341259824) (lf 1007735) (lf 1007735))) (node (node (lf 990895282651873428) (lf 6420241649148895789096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 860241) (lf 1004418176765280294) (lf 860241) (lf 860241)) (node (lf 136905372803303) (lf 9002902902068126203924) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 9003002001051137835064) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3440993) (lf 9003056054142271029322) (lf 1138699)) (node (lf 1053944579064422538) (lf 116560447045686) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 46734814781461) (lf 108858899685446) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 1044943972181000228) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059469) (lf 8264898028930557345808) (lf 114908697059469) (lf 114908697059469)) (node (lf 102266796662930) (lf 119861129461846) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003542139035) (lf 76973061996556) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 7453286339975785627690) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3825475609) (lf 117657945423896) (lf 3825475609) (lf 3825475609)) (node (lf 12685107357) (lf 801722103908155412) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 81371108507668) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 936859778536783920) (lf 2023647) (lf 2023647))) (node (node (lf 1826959) (lf 102265856147496) (lf 1826959) (lf 1826959)) (node (lf 114912858300615) (lf 122608700391472) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742795) (lf 8560280123490093989908) (lf 7315742795) (lf 7315742795)) (node (lf 3375405) (lf 9002947960054632546364) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 9002920942854914785348) (lf 155659)) (node (lf 127005338443943) (lf 8855364989270316662824) (lf 127005338443943) (lf 127005338443943)) (node (lf 7584096337) (lf 1004423675128807474) (lf 7584096337) (lf 7584096337)) (node (lf 7584210991) (lf 891806189405683748) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 1098999263142969436) (lf 80999653353768227677749252)) (node (lf 59927477723149) (lf 2064508) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416725) (lf 114356457824336) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028053) (lf 127550597431332) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685179542) (lf 9298140911126400680014) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839492374438441861204) (lf 9002812825677532119052) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732084845) (lf 909820590465564714) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 6715389547731715719196) (lf 14698111115) (lf 14698111115)) (node (lf 1459221260487139332) (lf 1098959680724262932) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 6778560549) (lf 990873288056373268) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 8560199086184591867974) (lf 4630618117)) (node (lf 3825541159) (lf 123156845821996) (lf 3825541159) (lf 3825541159)) (node (lf 63227757764691) (lf 990895278490615868) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926084186217) (lf 120952453464100) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 774704907479523466) (lf 3391869) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384971431) (lf 138553095848026) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 127558314983528) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 7305793449980110340134) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235077) (lf 85772107743256) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622825) (lf 1004393985764278284) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 8117477196528920117260) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719037) (lf 97863783039024) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86322065875085) (lf 113260167282716) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663250566) (lf 120952655151140) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040911015) (lf 7305793440084505690132) (lf 16040911015) (lf 16040911015)) (node (lf 3162383) (lf 9003001997752602951730) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 7748569370736682729546) (lf 11208417415)) (node (lf 32438747504683) (lf 102266258800686) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 1098986069003329604) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541456) (lf 1044938474622779428) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706443) (lf 9297843639466133225488) (lf 13892706443) (lf 13892706443)) (node (lf 62125695639569) (lf 116562057658446) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354475983000) (lf 9002677717688710758412) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130805) (lf 990883184735125542) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 846779546229620890) (lf 1004423672578670604) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600452128) (lf 9003056020057410568204) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 974943) (lf 936856480001851440) (lf 974943) (lf 974943))) (node (node (lf 221207) (lf 7895981175048344272936) (lf 221207) (lf 221207)) (node (lf 1486237360290619402) (lf 122606687453222) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 132506789388457) (lf 8560199058696801173524) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473695) (lf 8560172059089269456956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2885804043) (lf 3539297) (lf 945870278205522000) (lf 2885804043)) (node (lf 26941055131661) (lf 131953610063926) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045589) (lf 936859779543466058) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 990902974870536228) (lf 16846315731) (lf 16846315731))) (node (node (lf 13959831694) (lf 6715389541134645952528) (lf 13959831694) (lf 13959831694)) (node (lf 1089973376620322962) (lf 138552827412566) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407790235) (lf 765688905688498188) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 828755797172748330) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393367) (lf 138548666662936) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021021) (lf 1004410478975811604) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 8117315071340380995604) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 1098989367538040880) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 117659019165736) (lf 6509830173) (lf 6509830173)) (node (lf 114912858267791) (lf 114355585286192) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 9003056024455457079316) (lf 16040943787) (lf 16040943787)) (node (lf 3178801) (lf 9002956967253887303740) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 9002947964452679057476) (lf 1204357)) (node (lf 127005875364007) (lf 9298239969427482083368) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353743) (lf 1098976173398417458) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 990885382684229668) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652997285959254020) (lf 3277173) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11611226252) (lf 123159127523406) (lf 11611226252) (lf 11611226252)) (node (lf 134704470204565) (lf 1044950569250971730) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135043461982863588) (lf 7305676356389798494246) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46731190542357) (lf 116557896908816) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 8855419056655101018196) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441811996) (lf 846753703007846412) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889558109) (lf 8560226092389193351210) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 15944730714125) (lf 95667980976156) (lf 15944730714125) (lf 15944730714125)) (node (lf 15302434948) (lf 122606955348004) (lf 15302434948) (lf 15302434948)) (node (lf 134155989721284) (lf 801722104780570644) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260675) (lf 7748515314347014651954) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 8117504250012521594950) (lf 10000375941)) (node (lf 3825541157) (lf 8264961094718503436332) (lf 3825541157) (lf 3825541157)) (node (lf 63228026183699) (lf 909834883244310596) (lf 63228026183699) (lf 63228026183699)) (node (lf 62129722499121) (lf 97863783039012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1140973579) (lf 3383707) (lf 1140973579) (lf 1140973579)) (node (lf 130853629149350) (lf 7600896327959819272246) (lf 130853629149350) (lf 130853629149350)) (node (lf 14430150809) (lf 666609713080860684) (lf 14430150809) (lf 14430150809)) (node (lf 16577781943) (lf 882796793678037030) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848893111279762) (lf 9297861658262689251352) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 33539064487979) (lf 828739303625916428) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232471708) (lf 8117504218126684389388) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975676) (lf 1044936275599491120) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121506572230797) (lf 123155772080156) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047012421) (lf 7248535588) (lf 7047012421) (lf 7047012421)) (node (lf 1908841) (lf 8560172037099036901396) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 846777892263657528) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677860871) (lf 3178845) (lf 8117513259410799607882) (lf 1677860871)) (node (lf 96218878664843) (lf 123156980039726) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089988771796639890) (lf 936857580520210502) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7852679251) (lf 945863679390810148) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 85771570872336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11216124826914795126800) (lf 131955220676686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 67626072694859) (lf 846753699786424332) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 846770192460939306) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159239) (lf 116558433779736) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 1098955282677751820) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305041) (lf 846758097832935444) (lf 15101305041) (lf 15101305041)) (node (lf 2105595) (lf 107759387836464) (lf 2105595) (lf 2105595))) (node (node (lf 778263) (lf 9297933724652820332584) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 936842187357421610) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063144) (lf 8117504222524730900500) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 8560181066288524214332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597722763) (lf 3309923) (lf 9003002014245277368400) (lf 9597722763)) (node (lf 59926403964965) (lf 116560715481146) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416787) (lf 1004423676739420234) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 945870276460675108) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 9150359758868735950864) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 138553095848026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 9002776796880513089548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 7674728333653995716650) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378259) (lf 9298140881439586730008) (lf 1946378259) (lf 1946378259)) (node (lf 139100905906333) (lf 909808494965243924) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990891) (lf 6936741465019331723284) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 114356457701424) (lf 8658034785) (lf 8658034785))) (node (node (lf 1315075283132653572) (lf 100066832859176) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 131405532684431) (lf 122610311200816) (lf 131405532684431) (lf 131405532684431)) (node (lf 1126030764498567338) (lf 828753594659684388) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3326259) (lf 1044938474891575356) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 80273610948740) (lf 3260743) (lf 9002956971651933814852) (lf 80273610948740)) (node (lf 1035927981128999046) (lf 95669054717996) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131956429430990) (lf 1004411580903374904) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943791) (lf 97859890708516) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 3375481) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189349415) (lf 123159530176596) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248573974) (lf 1098993765584724050) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982748884) (lf 936839987327270950) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10182981044251920580612) (lf 131951059927056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405189058262794264) (lf 9298240000213807661152) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103053766869) (lf 8117450174931155845132) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 8560280135584721895466) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 113260167282716) (lf 33537050976269) (lf 33537050976269)) (node (lf 5839118407) (lf 122608700391460) (lf 5839118407) (lf 5839118407)) (node (lf 7047274567) (lf 7231970434992514236436) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 9002902918560800620594) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3277139) (lf 8560235114981610897478) (lf 1105927)) (node (lf 7046832169) (lf 119858310889516) (lf 7046832169) (lf 7046832169)) (node (lf 12470512453668838203410) (lf 945863680263340100) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 111225898279995991999184944) (lf 1044936275599491108) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5301723143) (lf 3539327) (lf 5301723143) (lf 5301723143)) (node (lf 26941189365777) (lf 8265105215404137693238) (lf 26941189365777) (lf 26941189365777)) (node (lf 16711950549) (lf 7231790286609372577804) (lf 16711950549) (lf 16711950549)) (node (lf 66528440393833) (lf 9002920926362240368678) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910035) (lf 6420241640352802766872) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648923) (lf 1004410478438940684) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 8117513225325939146764) (lf 778327) (lf 778327)) (node (lf 1153060609204125884) (lf 936852081955274800) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730837) (lf 8043708243428550230044) (lf 121508719730837) (lf 121508719730837)) (node (lf 860231) (lf 1004403883113906214) (lf 860231) (lf 860231)) (node (lf 8121098345) (lf 7674737328758622568468) (lf 8121098345) (lf 8121098345)) (node (lf 3424537) (lf 8117513249515194957880) (lf 3424537) (lf 3424537)))) (node (node (node (lf 204817) (lf 3342685) (lf 8560280153176907939914) (lf 204817)) (node (lf 837765199746654346) (lf 123156980039726) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132995625029) (lf 990900776048754758) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 1098986069003108388) (lf 8255332403) (lf 8255332403))) (node (node (lf 5435957261) (lf 6420223621556246741008) (lf 5435957261) (lf 5435957261)) (node (lf 1378164161762451474) (lf 119860995244116) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 138003542139091) (lf 936825693676011532) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018089) (lf 936842186350526506) (lf 17249018089) (lf 17249018089))) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 765693306889125908) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 936830091722522644) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056439) (lf 990900775847247920) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 8264925063722461151272) (lf 1269903) (lf 1269903)) (node (lf 128657491845258) (lf 122606955888682) (lf 128657491845258) (lf 128657491845258)) (node (lf 1117024664621449384) (lf 8117513229723985657876) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3326245) (lf 7748569363040101335100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11476787339) (lf 3244397) (lf 8560280157574954451026) (lf 11476787339)) (node (lf 26941055082509) (lf 131953878499386) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319301) (lf 122609103372362) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681444) (lf 1098992666072973348) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 136355548954736) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 882782497342357516) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 7453376411968333201450) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 9298239960631389061144) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 945837291984273428) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 765693307761541140) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 115455969345584) (lf 17249050849) (lf 17249050849))) (node (node (lf 1315106069726666756) (lf 116559507521576) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8781650092566125265038) (lf 134148203995184) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 936839987327189028) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522871) (lf 7674737355146901635140) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 9002902928456405270596) (lf 155653)) (node (lf 10847144912192706764806) (lf 136350717116456) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436465169) (lf 1004411580500721714) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 828755793682972708) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3375473) (lf 1098993765584830546) (lf 1155085)) (node (lf 33538124849165) (lf 1835104) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832803989) (lf 1004423677142073424) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028083) (lf 1044956066809085988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 117657408552976) (lf 14161207443) (lf 14161207443)) (node (lf 828762948696850582) (lf 8043744299713359953998) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555767837) (lf 76973062094860) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 7674755355251759988778) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 7822176177757792567324) (lf 12550627475) (lf 12550627475)) (node (lf 2097340) (lf 1044957719029415956) (lf 2097340) (lf 2097340)) (node (lf 7315693605) (lf 909808493555744788) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 127550597431344) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 565253) (lf 3260747) (lf 9003056050843736145988) (lf 565253)) (node (lf 2751782949) (lf 116559775957036) (lf 2751782949) (lf 2751782949)) (node (lf 131956429430928) (lf 882808887433527356) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 111055640854564) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122137102) (lf 138552827412566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430036119) (lf 1098999263142838335) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 7674674288259443916838) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 9298239956233342550032) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 1004384090159480844) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218653) (lf 891789699281633292) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245757) (lf 882803388063301680) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127537679366701088780) (lf 131951865233436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 114355585286180) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 8117414150532183326740) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 9002947954557074407474) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 1044943972449714246) (lf 4765048839)) (node (lf 127555698237606) (lf 7896161321232462676012) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361361107) (lf 1044957722250641476) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731804368) (lf 936852081955274788) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745239183) (lf 6715299469142098378768) (lf 11745239183) (lf 11745239183)) (node (lf 26941055115281) (lf 119859250413626) (lf 26941055115281) (lf 26941055115281)) (node (lf 123159665344664) (lf 8117234002149041668108) (lf 123159665344664) (lf 123159665344664)) (node (lf 13872496543863466164280) (lf 8117513239619590307878) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838921751) (lf 8264925054926368129048) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 945832893937762316) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 990868891083964428) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 1098981670956531760) (lf 1007727) (lf 1007727))) (node (node (lf 990895282651873420) (lf 94569274638376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 58829979639883) (lf 990883183862710310) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404841) (lf 7674755343157132083220) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 9003056044246666379320) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006739467) (lf 3473761) (lf 1098989367538319434) (lf 1006739467)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 122608834936902) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 108858899480612) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731948684) (lf 8855193839290336739344) (lf 9731948684) (lf 9731948684)) (node (lf 133053390700723) (lf 123159664394326) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003407855819) (lf 1098955282677268492) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 8560090984400371990570) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 119856968712216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091067) (lf 1004400583371014164) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 1098959680723779604) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 945866977925742640) (lf 1958111) (lf 1958111))) (node (node (lf 122056126677134) (lf 1376296) (lf 122056126677134) (lf 122056126677134)) (node (lf 131405666967755) (lf 122608834625584) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742763) (lf 990873289130475540) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 8117513251714218213436) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1161938600137375748) (lf 3178821) (lf 8117504248913009967172) (lf 1161938600137375748)) (node (lf 100616656707719) (lf 8855392010868080934952) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223377) (lf 1044932977064927282) (lf 6510223377) (lf 6510223377)) (node (lf 7449927727) (lf 909820588183601188) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 1099005860212736104) (lf 9887580933094851559428)) (node (lf 90671650296583557193433100) (lf 116562057658446) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 134705007206597) (lf 122609506025552) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205973) (lf 1099005860212703268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 138548129792016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 8043744303011894837332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839366271999406669852) (lf 7674674273965792755724) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727732084829) (lf 9002920928561263624234) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698373275) (lf 94568469331996) (lf 14698373275) (lf 14698373275)) (node (lf 125908377182341) (lf 1099000914557960212) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 1044916484390125588) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 8117414167024857743410) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 909835983628353606) (lf 2483200005)) (node (lf 7046766631) (lf 131952938975276) (lf 7046766631) (lf 7046766631)) (node (lf 63228026200147) (lf 1044957721713770556) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129722695761) (lf 127550328537124) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774704907278172292) (lf 3416479) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971407) (lf 131956428636256) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 1099005860212703327) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 7453367402570055188518) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 8043483061248158040088) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622809) (lf 765688908842614796) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 8560199054298754662412) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224522429) (lf 1098976173398310960) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186389) (lf 116558702215196) (lf 103914386186389) (lf 103914386186389)) (node (lf 126458200121478) (lf 122610311200804) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577781959) (lf 7674728321559367811092) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 1044932977333436466) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 8117504252211544850506) (lf 13355901063)) (node (lf 10994736874783114616842) (lf 1425454) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 133605092909203) (lf 1099000917779185732) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731804368) (lf 103361341259812) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745222791) (lf 6198808649475800924176) (lf 11745222791) (lf 11745222791)) (node (lf 11215841098488869093392) (lf 117661569302606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354475966616) (lf 765688905285795852) (lf 136354475966616) (lf 136354475966616)) (node (lf 16712130793) (lf 9003001991155533185062) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429659287) (lf 102264782405656) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450858) (lf 1044957718492545036) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12987084341976450695200) (lf 1098955282677858316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 945863679390810160) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 8264916056523206393896) (lf 221199) (lf 221199)) (node (lf 1486246156383641610) (lf 1099000915765919782) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 136904835899561) (lf 909808495837659156) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490079) (lf 882808888305942588) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033287691) (lf 3162467) (lf 9002956978249003581520) (lf 5033287691)) (node (lf 59926672416811) (lf 138550679928886) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 945866978798223434) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1044946171204288548) (lf 16846315699) (lf 16846315699))) (node (node (lf 13959831692) (lf 94567664025616) (lf 13959831692) (lf 13959831692)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 7305676342096147333132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 846770195682263082) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393365) (lf 8043708241229526974488) (lf 12416393365) (lf 12416393365)) (node (lf 12684992669) (lf 891794096455729172) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 747678909252026388) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 945870276460675120) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214797329) (lf 123156577386536) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967695) (lf 115455096930352) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250187) (lf 1098959680724369428) (lf 16846250187) (lf 16846250187)) (node (lf 3211569) (lf 8560280145480326545468) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 8117513256112264724548) (lf 1138823)) (node (lf 819750800968704134) (lf 9298275998224501112872) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 123709085573265) (lf 1098976173398679602) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 1044928579017981988) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997286160605188) (lf 3309941) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103365704237196) (lf 131955220676686) (lf 103365704237196) (lf 103365704237196)) (node (lf 9003002017000365523092) (lf 1044957723190165586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863572) (lf 7453250308979743342630) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10182728842672787832836) (lf 117657408552976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 9298140914424935563348) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890978005) (lf 9002857861673805905932) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 936842188229836842) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025429) (lf 8855220867485170778140) (lf 33537051025429) (lf 33537051025429)) (node (lf 125358554259588) (lf 6375735332) (lf 125358554259588) (lf 125358554259588)) (node (lf 1892455) (lf 9002812830075578630164) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 882803390747803698) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 8560226107782356140102) (lf 13221601413)) (node (lf 57728185999397) (lf 113261241024556) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512453668972429395) (lf 1004413780731969604) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 62129454063665) (lf 1098976173398310948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 130853629149326) (lf 123157516910646) (lf 130853629149326) (lf 130853629149326)) (node (lf 16711950551) (lf 666609713886167052) (lf 16711950551) (lf 16711950551)) (node (lf 16577650871) (lf 9002893904764476096550) (lf 16577650871) (lf 16577650871))) (node (node (lf 954846693886673028) (lf 6346436649659320827928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665754) (lf 1004403881369075724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 8560226075896518934540) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 101162317971504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730843) (lf 131951865233436) (lf 121508719730843) (lf 121508719730843)) (node (lf 581701) (lf 14966161444) (lf 581701) (lf 581701)) (node (lf 66528037642343) (lf 882786898073387028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 7748569360841078079544) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139271) (lf 3244381) (lf 8560235117180634153034) (lf 139271)) (node (lf 129204361732267) (lf 131953073193006) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089990970819895442) (lf 1004417079401119814) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7852679219) (lf 990899676335603748) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 8043483056850111528976) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 136353267253326) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961242) (lf 882782497342259212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114409) (lf 882798990016774186) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642887) (lf 117657945423896) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 81370236092436) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 882786895388770324) (lf 17248821469) (lf 17248821469)) (node (lf 2105591) (lf 1098986069003108400) (lf 2105591) (lf 2105591))) (node (node (lf 516111) (lf 95668786282536) (lf 516111) (lf 516111)) (node (lf 128657491869899) (lf 945849386612178986) (lf 128657491869899) (lf 128657491869899)) (node (lf 1080992019110461608) (lf 8560226080294565445652) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227941) (lf 891816087560699964) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10403029131) (lf 3342691) (lf 1044949470007853136) (lf 10403029131)) (node (lf 59927477723179) (lf 117660227125306) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295916693) (lf 1044946171204460618) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867109) (lf 990906273405468708) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570224147) (lf 95667175669776) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 131956428636256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 801717702841729036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 8117450191423830261802) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 8855446045267516456984) (lf 1946378251) (lf 1946378251)) (node (lf 1135011022429847708) (lf 1004413777510744084) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 133056612319460) (lf 7231889370199221420052) (lf 133056612319460) (lf 133056612319460)) (node (lf 8657969249) (lf 1098992666072973360) (lf 8657969249) (lf 8657969249))) (node (node (lf 1315106069726691365) (lf 7896026211044618059816) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 8781650092566125297862) (lf 127558314950704) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930605) (lf 846767993437601828) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 9003056046445689634876) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 8560280149878373056580) (lf 1089541)) (node (lf 1035927981531652230) (lf 9150368781461153497132) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159329751184) (lf 990893079467360312) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911055) (lf 101158828245028) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3408249) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349391) (lf 131955623329876) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134471) (lf 1044956066809110620) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 990883183661023270) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 136349106503696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 122608700391487) (lf 12416639145) (lf 12416639145)) (node (lf 121510733455517) (lf 8560172032700990390284) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 990885383758381098) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 116558702215196) (lf 51129237020685) (lf 51129237020685)) (node (lf 6912860231) (lf 108858027065380) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 7305757411287486660628) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 8560199075189475590194) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3293523) (lf 945864780647383110) (lf 122887)) (node (lf 7046897705) (lf 123156845821996) (lf 7046897705) (lf 7046897705)) (node (lf 12470512453668972421138) (lf 1004418178778546244) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 111225898279995991998988336) (lf 101162317971492) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301985295) (lf 5756068777307456864272) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688749) (lf 8855401025763917086774) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101239449) (lf 7305577262904345001996) (lf 15101239449) (lf 15101239449)) (node (lf 70926621122665) (lf 7748569350945473429542) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910023) (lf 94568200896536) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393267) (lf 891789698409218060) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 8560235083095773691916) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 945859281344233520) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730829) (lf 8855364982673246896156) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047094341) (lf 882796792805621798) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 8117459186528457113620) (lf 7584161833) (lf 7584161833)) (node (lf 3490073) (lf 945857084065988664) (lf 3490073) (lf 3490073)))) (node (node (node (lf 335889) (lf 3318163) (lf 990902975944425546) (lf 335889)) (node (lf 1053944579064430763) (lf 102266795671606) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 64327672045651) (lf 1004423676470984774) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 936857579513495588) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398541) (lf 92368640737296) (lf 44533509398541) (lf 44533509398541)) (node (lf 1378164162030886930) (lf 123159530176596) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 121510733439131) (lf 945832893064970252) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185273) (lf 990885382684278826) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910037) (lf 138548666662936) (lf 1677910037) (lf 1677910037)) (node (lf 68723570745373) (lf 1004396185324437524) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 945837291111481364) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 1044943972181000240) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 8855220874082240544808) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212746) (lf 122608163455024) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1925227) (lf 8560235087493820203028) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 8117504244514963456060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624270987) (lf 3260781) (lf 990907373990936658) (lf 13624270987)) (node (lf 59926672416805) (lf 1687630) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 1099000918181838922) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250681428) (lf 990907372917112868) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403094675) (lf 102264245534736) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 138554572243056) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 936825693676109836) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 7748524317148222898218) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 6346436651858344083484) (lf 10537361555) (lf 10537361555)) (node (lf 17248526521) (lf 1004418175557320724) (lf 17248526521) (lf 17248526521)) (node (lf 7047258181) (lf 9002776801278559600660) (lf 7047258181) (lf 7047258181)) (node (lf 2105597) (lf 1098993765584617520) (lf 2105597) (lf 2105597))) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 134155384815664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144620) (lf 990883183660941348) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277113) (lf 7748524331441874059332) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 8117477227315245695044) (lf 90119)) (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 936846585403932722) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 846770192460890148) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559947) (lf 3408241) (lf 1044956067077619804) (lf 15944059559947)) (node (lf 59927477723173) (lf 1966192) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416773) (lf 1044949469739343952) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576213) (lf 120953527566372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 119856431841296) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685277862) (lf 8265123242996786741326) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057693) (lf 1098955282677366796) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 7748542331546732412970) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 8855193845887406506012) (lf 14698111123) (lf 14698111123)) (node (lf 2097336) (lf 81371108990996) (lf 2097336) (lf 2097336)) (node (lf 7852564549) (lf 936830091722620948) (lf 7852564549) (lf 7852564549)) (node (lf 2105585) (lf 1099005860212703280) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 1098986069003436100) (lf 1409392645)) (node (lf 3288670247) (lf 117659287601196) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 936852082962071612) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 114354578391076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 702640716170477700) (lf 3219847) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943849737030778894) (lf 123159932829786) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577650839) (lf 1099000919389798492) (lf 16577650839) (lf 16577650839)) (node (lf 16712130791) (lf 8560118003799113007142) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657349) (lf 6420169582758764707864) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614297241) (lf 76972189581324) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053717661) (lf 9002902897670079692812) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 936846584397054000) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 138548935098396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 126458200178887) (lf 115455096930340) (lf 126458200178887) (lf 126458200178887)) (node (lf 15638257831) (lf 8560136008302017871892) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 9002956961756329164850) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 9003056051943247773766) (lf 11208351879)) (node (lf 15570763945) (lf 8043735273822407524396) (lf 15570763945) (lf 15570763945)) (node (lf 120410819158163) (lf 107759388057668) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541480) (lf 945859281344233508) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892722831) (lf 83572547584016) (lf 13892722831) (lf 13892722831)) (node (lf 62125695672361) (lf 123157785346106) (lf 62125695672361) (lf 62125695672361)) (node (lf 1117015867253227672) (lf 8559955859918876213260) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259417144) (lf 9002956955159259398182) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893331) (lf 8855220865286147522584) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 990868890009985036) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 9003001976861882023948) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 891820483057057840) (lf 1007711) (lf 1007711))) (node (node (lf 990895282651824268) (lf 94569274638376) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 58829979607051) (lf 1004423674323501094) (lf 58829979607051) (lf 58829979607051)) (node (lf 136904835915945) (lf 7748542319452104507412) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 1098979471933669432) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3490145) (lf 8117513262709334491216) (lf 2885787659)) (node (lf 26941055131685) (lf 119858981978166) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045637) (lf 1098987168514957382) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 1098987168514752548) (lf 16577880275) (lf 16577880275))) (node (node (lf 114358941237388) (lf 9297915697060171284496) (lf 114358941237388) (lf 114358941237388)) (node (lf 133053122240658) (lf 131955757547606) (lf 133053122240658) (lf 133053122240658)) (node (lf 120410684874907) (lf 7674593209172499939340) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 9002812842170206535722) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094462613) (lf 123155503644696) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399599773) (lf 1004403881905946644) (lf 103916399599773) (lf 103916399599773)) (node (lf 1594336947366314084) (lf 7231871355800711905300) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1153058960071049438) (lf 1044946171204288560) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 2214830105) (lf 113260972589096) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300559) (lf 111057050353712) (lf 114912858300559) (lf 114912858300559)) (node (lf 7181262891) (lf 9003001981259928535060) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 8560235109484052758588) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 8560226106682844512324) (lf 1106053)) (node (lf 127004935774343) (lf 8855401018067335692328) (lf 127004935774343) (lf 127004935774343)) (node (lf 7583965201) (lf 1044957721042681906) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 936842186350477348) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 117661569302606) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 990907373118521426) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 134148204101668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 8855256889685120040976) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 8265105231896812109908) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983196) (lf 828739304498331660) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727732019261) (lf 7748569353144496685098) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618171440365453450) (lf 8855211860285916020764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15302557893) (lf 122606686879780) (lf 15302557893) (lf 15302557893)) (node (lf 15638241477) (lf 81371108605972) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8560136024794692288562) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 9002920943954426413126) (lf 4630683653)) (node (lf 3288670245) (lf 138550008840236) (lf 3288670245) (lf 3288670245)) (node (lf 63228026216531) (lf 891820484734795844) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722695729) (lf 7248150564) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 774704907479523460) (lf 3539325) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403384938639) (lf 138553498501216) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255893) (lf 1099005867393450088) (lf 15101255893) (lf 15101255893)) (node (lf 16577880247) (lf 7748515307749944885286) (lf 16577880247) (lf 16577880247))) (node (node (lf 702645114753925252) (lf 8264843990133075312664) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116994424628641944) (lf 76972189679628) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1135030266232520860) (lf 9002920912068589207564) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664395965) (lf 882806686598234160) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 117658213859356) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442438) (lf 127550328922148) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781927) (lf 7748515297854340235284) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 9003056040948131495986) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 8560226109981379395658) (lf 13356032135)) (node (lf 10994736881380184383498) (lf 116559910174766) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089990970954121427) (lf 909835982755938374) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140753663492304) (lf 891820483057057828) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13892706439) (lf 6346382602065745772560) (lf 13892706439) (lf 13892706439)) (node (lf 11216124826914795126824) (lf 119860592590926) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1794139) (lf 76969035464716) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 1044926380263669798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 1245208) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486450842) (lf 76973062479884) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 106390194929471084095471648) (lf 765693303332306964) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 909375) (lf 990899676335603760) (lf 909375) (lf 909375))) (node (node (lf 778267) (lf 8855211866882985787432) (lf 778267) (lf 778267)) (node (lf 1486246157188947978) (lf 122606955397162) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 136905372803241) (lf 9002920916466635718676) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522847) (lf 7674737350748855124028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033385995) (lf 3228003) (lf 8560280156475442823248) (lf 5033385995)) (node (lf 33538124898341) (lf 1523770) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832804051) (lf 1004418179181199434) (lf 14832804051) (lf 14832804051)) (node (lf 16309182643) (lf 111057922768932) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 7600833256674315042832) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 8560054939110678544396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 7305793452179133595690) (lf 8255332411) (lf 8255332411))) (node (node (lf 101165338640532) (lf 8043735262827291246616) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980091053) (lf 1004411578487455764) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9002758786880050085908) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 990906273405468720) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 131952670539816) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717255) (lf 122609640030256) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 765703198936973348) (lf 16846250155) (lf 16846250155)) (node (lf 3244337) (lf 990895279363031100) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 8560235113882099269700) (lf 1204359)) (node (lf 1035927981531660455) (lf 95669054717996) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132505178595473) (lf 882806688410271800) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 93465736462372) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3342709) (lf 86321394720907) (lf 86321394720907)) (node (lf 12617883788) (lf 138552290541646) (lf 12617883788) (lf 12617883788)) (node (lf 1761367) (lf 115455969452114) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498644) (lf 828753594659766310) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980732527781374738436) (lf 119856431841296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1405154423445192728) (lf 8265123247394833252438) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 139103322218715) (lf 7305793435686459179020) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 8117513241818613563434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069845) (lf 100066027552796) (lf 51129237069845) (lf 51129237069845)) (node (lf 125358554259588) (lf 122607492284452) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449944167) (lf 828743702544842772) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 9002893911361545863218) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 936857581392625734) (lf 13221666949)) (node (lf 7046766629) (lf 116559775957036) (lf 7046766629) (lf 7046766629)) (node (lf 12470404365078758055954) (lf 936856481008582724) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 70926083956785) (lf 936849882931986468) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 130853629116558) (lf 131953610063926) (lf 130853629116558) (lf 130853629116558)) (node (lf 15101255833) (lf 6567707499954620760076) (lf 15101255833) (lf 15101255833)) (node (lf 9150697582724241866934) (lf 7453376409769309945894) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848892909928580) (lf 92369177608216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 846753702135431180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 936825695555420172) (lf 794719) (lf 794719)) (node (lf 1153060609606779068) (lf 1098979471933243440) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386137229) (lf 136349911810076) (lf 103914386137229) (lf 103914386137229)) (node (lf 7047094343) (lf 134155384815652) (lf 7047094343) (lf 7047094343)) (node (lf 7584161895) (lf 9002893894868871446548) (lf 7584161895) (lf 7584161895)) (node (lf 3375385) (lf 8560226100085774745656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 204807) (lf 3277149) (lf 945866979670638666) (lf 204807)) (node (lf 129204227498123) (lf 138550143057966) (lf 129204227498123) (lf 129204227498123)) (node (lf 1089990970954113170) (lf 945864779774967878) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986896979) (lf 1044942872669356068) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973581) (lf 8855139796094808195088) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 138552290541646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357895706) (lf 891789696731217932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 891806189405732906) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 119856968712216) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 122605478903828) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345474257) (lf 891794094777729044) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105583) (lf 936857579513495600) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 6715398561528040243240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119860593516682) (lf 1004423674591936554) (lf 119860593516682) (lf 119860593516682)) (node (lf 1117020816129425576) (lf 936830093601931284) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260709) (lf 8117477222917199183932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476770955) (lf 3211625) (lf 9003056057440805912656) (lf 11476770955)) (node (lf 59926403964941) (lf 119859250413626) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785989) (lf 1044957722653294666) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 1044949469739221028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422773267) (lf 95667175669776) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 828739301008605196) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8560172049193664806954) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 9298167903037351002136) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 936830092729516052) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 7453250299084138692628) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 990907372917112880) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348923201055662084) (lf 102265856147496) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8191291231262545068174) (lf 7248535600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792429613) (lf 882796790993436708) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424567) (lf 1098981670956924988) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 106501) (lf 3342663) (lf 990899677409542212) (lf 106501)) (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 131955422773392) (lf 1044936275599810616) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040911023) (lf 103358119936036) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 138552693194836) (lf 61026184060967) (lf 61026184060967)) (node (lf 16577650899) (lf 1044957723861254236) (lf 16577650899) (lf 16577650899)) (node (lf 8121147479) (lf 1044926379994775590) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046451145187332) (lf 138548129792016) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416639129) (lf 122610311200831) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766813) (lf 882782500026875916) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 1044928579286925354) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 117658213859356) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834057990151) (lf 122608834625572) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 7453331363877431509012) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 9002920932959310135346) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3342675) (lf 8560280150977884684358) (lf 319495)) (node (lf 128105521160359) (lf 131952938975276) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 990899676537126980) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 882808885621522468) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 81605370723237347941498886) (lf 6198790635077291409424) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189333009) (lf 8265123229802647207990) (lf 26941189333009) (lf 26941189333009)) (node (lf 16711852185) (lf 7453151215494289850380) (lf 16711852185) (lf 16711852185)) (node (lf 66528306077753) (lf 8117504232420335550502) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 94568200896536) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 1004411577950584844) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 945832894810177548) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 990895278289027120) (lf 1056887) (lf 1056887))) (node (node (lf 846763051944411276) (lf 8855401011470265925660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 663621) (lf 1004410480183771174) (lf 663621) (lf 663621)) (node (lf 8121032745) (lf 8560181044298291658772) (lf 8121032745) (lf 8121032745)) (node (lf 3391773) (lf 8560280143281303289912) (lf 3391773) (lf 3391773)))) (node (node (node (lf 335897) (lf 3375457) (lf 9003002010946742485066) (lf 335897)) (node (lf 1053937981860438154) (lf 1490998) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 51132995624981) (lf 1044943972181205062) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 945864778902454308) (lf 16577896691) (lf 16577896691))) (node (node (lf 5436219409) (lf 92368640737296) (lf 5436219409) (lf 5436219409)) (node (lf 133603213631667) (lf 131955623329876) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 990868890009763852) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018041) (lf 1044928579018031146) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214797333) (lf 8855274908481676066840) (lf 2214797333) (lf 2214797333)) (node (lf 1423205656064000028) (lf 81370236190740) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 942181) (lf 990873288056274964) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 108858899480624) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 9150368779262130241576) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 107756703440944) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 945837292856688660) (lf 7449976939) (lf 7449976939)) (node (lf 3227943) (lf 8560226102284798001212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11476885643) (lf 3309933) (lf 9003002015344788996178) (lf 11476885643)) (node (lf 33538393350157) (lf 1736788) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704470319253) (lf 945870277333106768) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724918087124272316500) (lf 1044950569250865188) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 1179664) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 138555109113976) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 945832893065068556) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 8560181056392919564330) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 6420223628153316507676) (lf 10537361547) (lf 10537361547)) (node (lf 1540280) (lf 990873288258060308) (lf 1540280) (lf 1540280)) (node (lf 7047258149) (lf 846758097833033748) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 1044956066809086000) (lf 17249018097) (lf 17249018097))) (node (node (lf 30239724216359) (lf 119858042454056) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 882803389875388466) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314407980) (lf 1044926379994693668) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359035) (lf 8117459212916736180292) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p35607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcde1bb833689ab14e426a44998a76126224dc53b09350f8629e83e0a40714dc2a645498a6e15222a5c5370a9504e62a08138a403163c72c51638b62458a407c66f101d44862c29120a29315048a451ff806a0e4a864c58f219142f628f90bca1af00dc86b43fd8a8a0ff2276c54109d90fde2a283f687eb15141fa43fb8a8a0fea256c543095913d62a084f489e3150427844ef8a8213ba279c54109e5156e29f855aa3fb00d486650cf806e433a8fdc58d0d2547e6075804704311efe29b854d10c222b43df837702ee440c0d480b1010a03928fbc16523eb218c3ddc8a10f7547ce10a821b0b560ad28f8c101026d47be30b82b4a3db16342e991eb8ae21a4a8f4c7f9108f21a442347f791421fda8f3c04703c93b1e30b86469ad335a476351e5890a04ca8f1c7b311290abe3b382af03c9478602785b1075d477e06680c9003535a68ef8d6908da3aba8efc46508c2359a8eec0c521e5476e0bb81a6a02b119480a51d988da119480b51d78ee614148e491d583d621ac0d387c590161f128e9d1a91ca6355422f8e548aa314dc2a851d18a8614fc26151cf8b4e175a8e6c6130c2215d28e5c863113f228444f51c98a6e07ac282854c838f02840e351c79bce4084231907ea38b1d543ad8730a37f19bc8df51c38ef21cca763cd6f1d8e118c75a51c19eaa36442318f7ca37f042c22951bd8be215d28ddc1d902dd46e60f0816ea36f040422a51b58a8614fc26351b38a82150c22751b18b5e16ac3b351af85020a2c66751ad8202114a8d5c6fb069d46a68d48d5d08b6357a8d4c46908c639f28a2c7792289469e3be83828f3f21743cf51a58b4a0eaa8d1c5a7042d46860c081c4a33f17c40418260a33b0acc8cdc61f0c3615d28ccc067049d1f8613b87e0a32f1e241c351958056464e2c1838a8fc3160c2f280670056093c3f0838a902b217440a519181e600b42329105231f43ec08d47b390ba1eca8c6c72f2317120c34a5189833a442489e9187902e1ed640487b4a30b15bc2b88706a30715ac2b68706a17716c485d51818f120e0a8bfc77d0e6d45f63c48384910f22ac4568886a2f70dc48bcc77d070918f630585f50c791cee050809b0e76011c00d51358b02008c89a517780ce44a28bac5810e2e18028b9d0d90fa145c63f887aea2df15142a183ae8dbb1b3c36e8766a2db01c412647f1914a1fc28b5d16b0b121614813516b9cb2160472d4df7845e089c6fb51699c42089474c5167a2ce40442c39078a2cf16042c19012901f042c22b42f386f20bca3cec79d101d459602480d1075d458e17b90baa2c301e41eb515f830605fc1eb515d8a86431400d817d03c91f9645987e4a2b721848acc8ad0f7d1bd637b86f50ae9455e06280eaa2ab389c1128e9a815f17a431140ab81560044057515380f20f628a8c78306420e1a8a7c58d0d16174a8a6c58d0dae174a1fcc54501a20fe28a5c07907b5452637e844509e1219e4348866a28f00cc871801a8e071c0c8a2c6110ecd450e01b8392a28319bc08582e6a27f031407246a78cbe15d43538696a24b159c8928600a27b11b4078811ca27715fc0fc51398fa61e76453879ca26f185c3255135850e07ea899c7d103f144c63bc8730a25f21ec3ea512d846e07da895c7150c0144a600f80db011d449e2b483aaa24b21e4452886ca2471c542358680a24300a414481faa23f178c2fe511d814a06ac0f2511b867e079288cc7dd10f1445e3009115902221ee44c887aa2231c5c34047e1a2221f823cac79511261a02889c6b502ae0c22410c82122232294406510f8c4a107a886c821114a1f42885c011072544262c3802f08da0e2a883c46501e60472882c58903f5440e0f581d70a9a1f1c459885ea203194c87fc0f3087543f608e90fb8fae1ec644187b0a1f31ef443488a2a1ef122c09950f58c2a192a879c617056d43c61bc813f0d420bd4877c6c70fea22cc44d41398df213c2099c139002604ca876c077014943ae2e890e98d9a1b6c3b3464f8b4e08fc301c2fd0bff012c10d455d8c0615742ff46498c921d5c32750e78bc61802872c5f101060f62871c0fd01f607921fcc62107f143862a2862107f9437e13a8e128e7706ac04d81e501f6437a39cc7390ea61cea86fc0a7003606ac84c50dd8a8a0fe240ec85d1039436e3a8863f116222cc4424819914a20823c6c78d1031436645287e090ef05340f2483b8f2a20ea3c7c78f10ed435e2448390a1ab180441088a510f1434e30085fd0eda18fa868c58d0b1e396a867c591104d43362c78392904f124c1ca47998f32209a865c7710d85432624483948fbb22943ee50c7820211d409b47ad911a1eb2862c15102aa006a861c153029e006a860c541018e030c00d844709e213bc2f683d8a17f05240a3801aa17b1be40c184f0a177013c10d50b986c60e120eac1d5039a1bb419b871f216f1ffc45988a8a16b03fc173469b84a60ad234ac69b0ada1a52859ccf119d60a247704cf184fa09ec1338cf0a163333c71782771c0542be7478e3105063392856c28904fa341a855c0ff2153199417350a782fe060c1ed50a58ae20b7c10e50a38ea606041a7509fa13e4286205840315a1427e57a840d123542763ac909b808e426602581e4a12f1d643a9818d09e1425601a8396a12700cc09b50918042007c0118cb2a11f09d414082871c05) (ReplayFast.packedGroup 6 0x4bae352814505e94ba619592d6a5cf0adc925875721714b961ae824b24c11efe09f87bea5c7141c0d452e182821a7c24c52df9c9a08bc7a152dd9eba0ed47a852db9f0a08bc74552d9846638b296bc783070d48c61ad9230a5ab13ec5784e3ba5aa38ec1178f32a5ab08ec11b8e1ca5a7218c432889f11161b1c3a4863890d7154496687fb8ff621aa968c4730959451e03b9146a59f01dc056521f83d605e427e921f24054b36189813f0d420bd2965d2cb05120a0c71652cb9a0609f46704cd1a59633dc13e8cd0a5970a241418e1c9a1f343c13d8e3ca5933a2c7c2827b1a9128562dd8a14a58f055c256493389f624ca962c69f0d850416084810503c94b0e21f84caa5830a0c74352bf87fa106a95ec00f002a02b242ec31d10b94aee0c081e4a57314642ad52b783020d42852c7530c950c068528300a503097c30c9280a56b188406883faa52f051494b52b384be01ec03b80e88bb7199434b45d98bb215a42ed52b1875a0ff2108c0cd04220ada84bc1230256006a3d6c753212d03863d680e0a54b4a940c382e2a55f00fc10252ad883e4a663109298a54b450495282e4a55717bc13052a98dd61c7a948d291034d4a9e57b8507136d4a9633684f0860b053c182482f905e21928d7c50303de46ba951c0ff05c546be90191af0e394a863fd8750a53f115c24a41d584960752902c76f24094a7615b820904220cba94dd1df056d4a6606882b6a52f1a94179529587f2467c90847b9802e04ba0d1c7b90345494e929882ca5271e242ad50d3863a0e1c3aa875721a54a463e18802a46305dc376923103514a3e0b68132a51b00fc2ce9168a51700cc8765289915e1c72933c0330149497693383cea1a7081c15b81df0615425e0c6925d212d09461b082508c0f1e843d387cf10fe181c869859910dd48460689210a50f04942635285a35e480a941c1db01d54a062f890dca4ff060c0f2527d8ad615cc34b527b908a218a93cd0c3065d14963bd852484a309441c2527790be15428aec09d22b91f260bb87c8a4eb028489f525f82fa05fc00d47c986b6497a180c30105cd1eb63d687c8a4e7024c938c60124df1ea4440526da4d21092935c6ad0ecd19a63348766a4d31e1c1c242a38c1e0a8a933c7990f9549962f78262a4c707a4919860d86b61832919c5070ede153a128c2510ea61d5c1a881db246549860bb925f8dda0cda92ed141069d496e3c2855a90ef150c43b5259824e048400d525781a2107292ac87124a7211424d52518f1248ea927c035072149360fe8242a4970ac415b861b04c149260d4915910c2152a916c5432459491e3ed8816a48b0394921c1df02dd490604f80eca47f02f41f0523d8e0a13d291dc329070d48e604f8099003522ee27a84f3087e14ca351c39b0d4a051424d460d8dda05dc1bb85070ede07ac29b885f10c21ffc8ac8893066e0cd40d381a90e3e1c7445d80670bca195407885fd10f243643f887cf049a0b6c351860d10dd48de01980a6a46b030c075523384a20ad2918c71f115f1f14457522f818e03aa902d2050a9d48b635a8766a457169c10c45258a4a156a914c18309e5489e2d883ac915305e428086eb09ad22162c28289224218f68978600839b1bb431e860b049622143f287ff039a0a8a0eac6ed0e3e075445487e5054548960c6870509e5488e08981a6a443031415a521fa2b606a290ec0c523dd486e2c685d6a43305dc0d4521780f202b290ac6f909e51ee68ac87b8839b073419b521390ce223a908c6210569483e25783aca41b16942eb520b8492021414952098b1e0e3a903c83b1025481638f91af912621828c4c22d1c5945de40a87caa2db21bc42f51698f2e1f2a8a2c1d710e544f64418566a25738842c38e30a2471dbc88ec507240544162308d80a207185c15950f1900a21aa860c10b0cde0ba26fbc00f002e04da45dc71d0b021c7a3dfc1eb0f7d1cee019873a9173030486048b78066447245ac537220522ce6fb91688a9b1dcc2a6463d8eda18f2458c581224522b62c491109157160489548a7862643c237bc6f72289229614391ae914300bc8c448998bce45b2446c27722ed21a63c3864a90bb1e141c3484f805a4412405c02f22790a8e1bd82a28a9f14dc2a742f586f20bd2152c37b05490bc61bc82f0854f0dec15344d78a72135a3e3c80b0f8d201640588048ff7202c3fd47e990161fa20ebc86903ad1f0e43487c2906321a4418480990d2213a3dec8690f790036404800c8fb720243ed47a990121ea23f9c8090fe51e5e42e879690b3217442c47a790ba1e9a41ec85d1079222e446888a905f2234417484591422112449c8ad1155212e456884a900322b4400486f916621ba3cdc8b30f3521064598840905722cc41547ff91661ffa3fac8b30fe9220e441889290af220c42b48079106201a3fec8830ff9215644c88549047226441147ef91321fba3d2c8990f4920ce45388328fdb229c3f647cf914a1f3a05fc8a5017d1e2e452878a906b229441a475191761d4243ac8b50ea121ce45c875090e322dc3a8486f91621d422b3c8710acd21b643785668f9f21b42b347cd90ea159a3e5c8730acd075e3e681d68f931f2c0eb47c78f9e075a3d5c7c903ad1e6e3e381d6817f1eac05f400d8f3600323cbc79700191e4e3c9800c8f231e44006478b8f16003219ac3770669)) (q (ReplayFast.packedGroup 6 0x5ac0f244d78ada15ac2bb85690b6a32f46c984d71b9e0f641dd8dc307c6355e1e18dd889af15ac2bb856909ae35641e18d5b27ce355a26bc237051207dc3e887d90faa1f4c3cf887b0f1e36ec26b83c31b89135e22e8dc9106a154c1dd8db907560eb41f483eb092e129425193fd09ae18bc6c25327899e1be421e87670016002493f46bd8a52060c29944d79b922dd421386bd0ece1da426b85fb0e122dc629485331013060c27a44d796ea2dcc5b886530ac2177c2f085c10d72135a35ecdc916ea2dcc5b886530dca4c9c2fd85610bbe170435c86bd09af1aec266887302b6202403081e5001205c426b843ca64f2dd4384852909c607926dec0d5260536ee11b828903ee1f5c44187d90f4e1f4441a845d0ca60f6c1ec84cf07764c9c0038009225210f424b83ad1b7a36ec2a984c3265e14cc0c8805501154cbe35c87090cf54c9e11b828903ee1f441dd84cf106a1174329932f087a125c1d68dbd264e0f0c6dd5327846e0a240fb87d30f1e1f5443d87d90f3e154c26184c50d72056c03080d5084a1894993532f846e0a240fb83bb0a821f643d3879f08ba002c894932f1b7a36ec26f83e50aa64fe4030927f02b61d9ca03c4cd0d521312997c237051207dc3ec87a7225215041d683e307e2374c27084a503c949fe04580610322056c29987770999364e6e683d9077637041f183c31bad32f60348cbd1bda358c32994090fa21f643f887a7265e179c6bd927f1b2603e416e833104c209946c780d9011d49fe6f68d6328121f5c44187d10fba11746f282370ca649fc95782ed05cd49fe5c48d6d280e0eec6e083c307560eb46eb84a507d6154c294927f0a65501e6f687090cf61afca03532fa8121f4440c865300d21f3c2cd8dc107560f7c1e64cbd997a359422e8d5f281620a440c87a910f2178c0349411281e18040498d5b0e120644997541185063542a05d3f707be0eac6ab4cbd8bc601a411b828903ee1f443ec87d510321e9c43d93f7079e44a404780930bfa18041ef84cf09fe03540c886250e12107c2988dd28b6b15dc2b48cc91966332ca04845d0fa21f5c3ea8cc5110621ec2da83bb197916d6a0583ab075a125c2da8cbf07c60f0c66045b587be20d440c86530bc61f3ca078cc10b6a133c1e8800b0879503e2f1940d8c5a17f22dac5530a521c242fd85b50cf5502e13e8cb4a81308dc89d540785ce0bdc6cb540586720ba2a01c3bb1b8550062db85fca7ff14a4295836b05d14ff606c8d84a7f71c5428553f981b2360a6abc3bb1aad4fde03485e307994fd61dd8e64a7e70bdc10d52af8b3a4aba9f8c41507554fbe41f87b50fb6046c02f81f8a7db20fc9f5c7b502354fa635a92c6a7cf15ac2b483e307564f9600a83d8a7c700c40fd50d580d2178c86a83cca7c303e416e93cb03f51f7e10182d10fde1f7a9efc033026e4f7600c80aca7b7481c1c553d9844207da9ebd3cb03f14f5626c91b6a7a721bc9e8c89b0d8d4f3e00c80a8a79b162432a81f905b64f2e3f887d0a7931b648c653c781f2197421d53c5a6ca21ca9e1c2ef06314f0600582dca77f220c43e53bd85ba1fcc3e6406b890a4a3a006c06b008600329ddc4d108754ee63ee8202a76f005405453b58026006405353b3871644542fe53b1807e0584030511188ca194c88853af8d7e19fa9d6c3e3083d4eae14481f6a753179445553a789a20f3a9d2c1f5274744bc2fe53a181261404873539f8fa220641e6539d858617f29cdc66308a54e662c69397890e0e529cac0f302354e4e32585d0a72303cc88386810a0210ea9c7c71521cd4e3638d935aa71715cc13153898daa17429c3c6b90cfd43e687c8164a70b1afc54453838ae61a4a9c0c663020211fc229537f85ca0b8c2b8801704394df603b8262a6f7019c04753798aa610929bbc5f10106098a89dc02322754dd698888b0a6e7003c1c953718bce0f329b7c01307294db62b783d8a6d703cc3298438a6d317748a95367a27207da9b2c53d017a075a9b1c0f12651443e1ef80d5221d20f641e87d8a6c31e5c3ec535f8b62013c10e535d805a0584994535b8b0a07ec89790e6a6b300540535357806e123c1c844098fa21f643ea88190f4e21ec1e6808f081217f29aac49d07594d4e03487d90f4e024a9a8c3e321c94d3e03885e7079d4d360348092a69716441c753498c5e17ea9a3c55309894d062c89340a68b1f5c441867aa687198c3485341891a425299fc58f2129432601b90c8a67b21ec2fd47e98fd21d4299dc41701d54ce608d91e30cfd4cde2bc93358c5e17f2999c62f12154cc633282e4a65f154c29947a58f4a1f52989d31303f14cb62c68696a65701dc12d5329823643ec89d53278bfa15842e05325805a4c8e08d90fb03f14c8624e91aca63f127498ec5a507594c6e32e931981f210e298bc10102694c560fd93138cfe4c4644187d6a61f195433f51e98d4a051497591e909354c3633191b6a6170ddc376886ea613491c0fb444d8ae20eac22684aca60f1e1c91d53058efe173c32346698cda19a238fc6ed0e3d4c0e2a9841c8d37006c8ef869aa60300b40f952ff8b2247fa97ec7850832156a97dc6870d1e466a12ac2b5056e09541058574a5f31d543b08646a5ef1a7c0a0849aa5eb44e40fc52f3831a1c1427852f18182030c00d433582ee1bb419a52ef8d660c32976c36d0709) (q (ReplayFast.packedGroup 6 0x6ec0498c9f0f521e9c44087d90c0222ac0fb8709195e1a5436c8233184117f60148cab051216141ee8bd900ce1794a0b87a10f521e9c86c88810fb209342fe81f705822fd21eec5410a8a020c2f883dca82f00a488b8b8519560a249bd941721ae3112a0bc53f0a82505c22c845b08c2327c65794218e5e14b2a0bc0670bca00a41448585232a203440b90d90fb609340fb82bf17e9445e655810f222e505c622942128521204a115429995e02143af875903ba327c0e087310e2a26e2a10c4872845505e01380f308c6505c8ca51178a7e15040c8819d0336327c6169117195e1cbc2975117833a327c0c884652852067464f81910a7e15042959117284150a629f8541284f1c242975425a7f232529c3d3870995508e2a0854507ae0f54008856b072902ee2038968817302e405d878aa8431204622541f8a7e150ca0ec6b90995506e2a18541101d4c262a185410a8a0e9c1d4856f002a0f728f1c03126120e2a4bbc037091204d24b9d1e30d0124b6496897712e2141c4b9497789fa14044bb51178a8215148b083d521ca2d342ee8bd9195609dc2c1911723290a8e05e82a2a833484c2a75417a30e045aa08d41128271d943ac8646a82314fc2a18ae52826102c29f8545282150562368463195e4f5c64a54138a862b9aa08c41b1911503e1b98736a427484c31f540b87520e9c9ffc00f0ad20e4a9fec29b04054fe62a18541274d4f5e33191b2a76706fc29553a78202114259fc1bb0a592cae59f91e11655290e5218a3d09f628ea999c705031a0d42997c5e3264f160c9d9465b8cb61bb416e5227865a0e1a499c04f244d24be29b85030cee15348e586c2925b24b4499892ea2e303c432a811b22e20b72981c069274d40be144884e9b8b159421d440980d2178c2044d4ba1fa4482697c8350f5d349e19c82f705c52d4621384f716a1345614281fa99e70ce41304ce980de0e3a65ec6f909d92d46276865989a22b6a313c6b10ae9135e12f838d8ade08621a3c5f107b501be01a80370b220e342c78a7f001e0044009801d09ae117c2328cbd01e615ac2bb85691a9635346728d47046e37140fb87d10faa20d443d83bb1a4e0eac1d683df092e0d1c037843d099e0f6c697940f1a72154c294852b06e60a5a037c4650aee117c6a3823703ee1f443ec879f0fa61e3c1dd8d270faa21ec3d9881916a22d4c07985650ac6195c2168659078634e49f385531a5e0f44003806d00de33a40ad815d02be13340eb86b90c4e1702674c11500c2064406a8533084a1c2431285fa868f109c232857708be339411b856b1b8a07dc3e883bb1a4e15a41d588190ada33a42b2842d0cba342c1e18d3907be15ac9f38d2f07a201c46798261068e0d1427a8a2899d3351c11b8dc503ee1f441dd8d27075a125c3ea887b0fae201c41a80f3087a133c1ed8d2f281e33a469c8d0b0aa640bc294852b1a2a1c240c8835e99d303cc674502f87b64ffc6978553281e34e2674c8350fe2436416e82db06620bb41308cf30bca1f3c2cd859d1a4e33a41d6821d092e0a6421e8899099e0f6c6974dc581e60994139828719e634541308331067240bc6854d4b801e0044009801d09ae117c2328cbd1a963a3c74490af0aee3714738930327ce0eec7335303878639ea6e2c5e31b8a1e843d4881911024fdca0785fd07be39ec312927f8aa6106a6e2c0691f8a44a404980d51cf6064498185530a660f7c38490d49a97003c0088013003a135c22f8465197a15ac2bb85691a96371483283d9077641241f1910f878641e2817c65d27ae0b726e2c4651b8a09ec7c44dc580d2119422f908b046e03cc00e800f03ee1f443ec8819106a1e2c3cf87a7008241241d583ad092e128c1ef8041209201a465883c300aa41e4045855307d206442958533099e4c9c2b283d09b7b014c0454d4b801e0044009801d09ae117c2328cbd046e15dc14481f70fa21f643ea8819106a1ecc3cf87a70fde21ec6a54db981b60252315c5e327ee3f1488785fc8c4f18ac31388729a97119422f856b0aee15a46a583bb078636e42b583d907b636f4076864926663dd26dec54101e64f9c1f383e52086154c26f8dbd01ca10926dec6471b761de40ad8533032204526dcc0d91b724f9c7b04d4b9b7a352c82f8f8301b23f126decdb91f8a0f0c8284db981b2036c7ba4d4b8776352c06a80d926063dac1ef93f69a97154c7e28f6b205e0eac1d683e9092e128c3178fc51ed631f416882991a96064404580671e1a098c12f8367052d352e299852b0e124c9c2b285fa997b0074844908d1d1a352c14491210fb21e7c3d38cbd1f0e03646dc8dbd1b8a418c7e2c069011d37162a98caf0ad6007400883db07b2137c9f383e5208e0104030815b02c21334a038fc50dbe1d9a6decd4b1f0e03640768649123536e67c386250c6641dc2a98d93884a331e20d80c701c932f61178f8689af15ac26b8de91bd63584663845d051244846f187d10fb220643cf87a7197a372c1ed83d909be133c6c9822f1b19364e663845d1bc6206465e8dcb106a194c5c285691b7237542a993e707ca364c6df80411b76056c03080d91b1936ee26694070efe1d9a6dcd129001610f41dc8497075a36fa6c9cb850aa610949f383e501aa36fc020806102b61314a0384970ece10f4005927e997b01a49fb9129011e0f7c6de8dd48b6b) (ReplayFast.packedGroup 6 0x34034857b08ba13443298b1d0a6a1e4c21a843b0286181c98188250f32220c3e586790b2e16642cd870d0e2649523c9c83910460f3c303c5e31891134e64480f90f2510b62a18545179a4784634442b82da132a1e2c00d21ae0f0462043738eb21d8ca1881a0822f003408b8c95219e20141b983c5188110a6214804118b910a601d85430a8a0ea21e2c02b001a15f49eb8c9100d2150c2a0854508522b6456d8acb071610bc21883c5101a1e2c3e7803b073e31da214cb51005600342be93d7192201a43b287590a7e150c651842b09a610a42168ae50c0e191c57346078bc62c7c29f85350a8a189431687750c5e32142a4842110be219406a888b0c0e3f12215c5e30afa150c2a08ae3079e10ac40c879910f250043e54b51975a0a246514373900a0f049eb80850ebe14fc0ee8541187a13445a88aed0a06141457989b1038a0dcc6248a3b05122e6a402cc7b27ae31bc6398c3508b61d7c3ac853f0a82201456d8add146e13ec27e8ae1281e26b264ad4170341045e2458b8116ea045c5c44c8989a24f1a08bc06908b200342bc85e319122df423d8b6b00560e2c4068817102220643d4887b079e325408b4c898bc60034981881910f2322464ac28916ad32262f1857916c34cd45b04c778b2a45bc62e4c218cca2e1607f82e8900b0a245d1411780d24e82006c00d100a122c5c281170a7e150c0ad84cb0db205846104c618a8215148b04c458d82227c4384c2da68214fc0ee8541219e4eca428c72f0a51015e3298973220d00360068c4500ae2d3464f880508e232544d58c890a8215148b08c7709a221425a6c481286526ae3b287590a7e1514323841a90a315042a28acf0a7e10045764057801a311402b8c772846120464f8b4d03ba12245c281c1033a150c2a289ab135e4c241cd8c6080af2d3400f800d188a2144657811702b601a46168c9f034211c42448c95170a194c26880f30876015c3c9c83b0f2530b60068c45022e056c607c53f0a8612042624b218a86150423b84512366005c2b8916e8f231e4441193f690a31164402c11702b6068629f854309890036657800d08b249ca006c025195e161c1c5881311060034329867f022e32bc00681a1021e109c1c4815b0d7246d44028494909b07bc3b992031017472c36348058a7e194c2c3838b1026220c40b87b50a82441c32dc68109ab0644a1341a1995e003432985870716204c441811702b62e1426a86b90d02068458a8c9e89ab32bc00686530b0e0e2c40988830cf206845c28709193e14fc2a084850a51068638a8caa801b068465785870716204c441880d0fe2205c08b8b210a8614d42a08c95101e303c00693951709003632a87b50b0e202c07886810cfe079c0bc865b05ba0b6c28084d506b604fc42688510fee20143e392cd001a49820d0ccaf0b0e0e2c4098883102e1ed440687f1022e2c842a18541034232544078c0f0caa30b464f9395170a202c078867f03ce065c16d94110a0e1a02a08c53f0a8614d42a08545162e2c1c0a292e1017221143d54c2d995e204c44188170f6a161c616870908de150c2a0880f181e14fc9fc852d170a06444054c2d995e150c2a0880f181e2ec632a8680962b12148da41a1995e161c1c586531026220c08b815b0a7e150c9c34117834231dc65585e3162a311408b8c9f282a3254268845b185a2ec465786530876002c00283cf17b320848c94bb197b22ec2616c5e3107220ec4118813079e000c8c94bd9a8222e1458a8c45022e327ca0a8c9508b6068463b84d11956160c2f18031232620344088819106a21ec1e793c700e2303c5ec866501fe0ba419c8c2d0e360a1c3005411962a311408b8c9f282a325422d8cab005e03cca085415822e327c6558b15188a150c2a0880f181e4e545c2802f08d203c4a08c5fd23254e5623a93f8822f504440b87b5162a3114a0a8b85005e045c22c9394a82b121408b5411822e11646558b15188a464c0178485170949ce2368461284a2e1208bccab162a3114a08875f0eb214fc2a085290a5606449398b4d037206f45c28733005e50549eb919315b6325440b84310f6a045a939c5410a7e14ac2948cab162a31142c181a118ee178c034802b24e60a2c1b88c2c962b1d7c3ac853f0a8250a4a178b150a5214ac1b88732a8671d7c3ac853f0a8214a429581bd0e6550c60b686e323a12c56a17942b192a50a46578cab034231dc3af87590a82327c398845d09a21c5458a542fa8563254a148caf034231dc655875f0eb215042408c9f0e62134438a8af2a85b178c26883c8a85711c42a0854308a246cc9b7c56d26dd50a64a78487219e505e8dc86d923a11e563ca8812a7d72a144cc84fd15054f8e0098450a72b11bc9ca8c94a75312041c751178716491c9f141a18342264464a4bf584ee4ea24c8c5430a8215141eb83d5003215cc22b45fda7d6205a0d0c5410a8a06848b08b4c83430f745ec8067129e445c5c28cab0bca021429f85411762161414480290bfa0a544c881a117ea14ac939c709195606449394bf599560a240d089910a7e150429441a1985a32ac042875f0eb2077464f8737038a06824c8cc2d19560a243af875902522fd42488c9f0e6e068638d81a113212fd66168cab0ebe1d6465787330e2e28ba2fec029129e445c5c28cab051216141ee8bd900ce17942fe81910252)))) (q (q (ReplayFast.packedGroup 6 0x150c2a28798822f181c33f842d022e166c01182370afe14fc2a185b3098a0dcc0ad8421164211949914607822e166c33f842d0ca6008c11b857f0a7e150c2d984590782181c2448421164207e499187d702b6220c9c3467f846e16cc33f84210e26122c218824713d119fe087867f08b2325233fc23716424d743e586d90a7e150c5ae82371642008c99441178cfe045c216467f8a86150440787df165619fc22c846d08a246cc9b786068cff08dc89d87d71106008c32a857f0a7e150c33f93630d722d760ad84ca965716cc9ca84208c0f150c2a286068fc303fc09b47138b66037438984210a7e150c2a0854508b24fe42cd8b2b23c22d74618845b0fc231725aec5b301ba1c4c210845927f2166c2a2854316564784867842d08ba118462e8b4d18612cae2d9842108b20dcc2d9842108b24fe42cd80dd0e2614fc2a08b2b177e116c3f08bc696571164592c59121292c8607980f11642166c33787de90a343ec4284b218a86150407780f308ae166a58fc1b724cd28ee232867e947328442008a0a8fbf150c2a287de9357067c38c805693234c440fc4851805a046a402c87b0bf11f860dc852a8fbf30148f08bb88b37150c2a28bc323c231622cac59b0b2a16cc3f083c30fbd1f862a18545074d1f7e4d58c548f97150c2a28c1b23c22eea389c5430a8a2caa386c29b1131196603b825e88631b64218449388b61962218c16d091646d2210c421171110be17b82e4884310bc5c68421086200345ab857f0e260374592886d10f60f045b58b4d13562e045bc87150c5a17e2217c0dd164a00341e0842f0b222daa218c5e30bca2dd41ee8b5c885f0f045b58035272d10862a185410ca619545be880f16c90e7e0dc853f0a82121429541e383c603aa08bc47327ad037608b83dd001a0e7c2bc80dd0e262d742f28421085e1164237848309022df45c6870d16d51086006839f01ba045c1ee8b5d084210be1e0942316d510865c085e504ee1c4c2bc845908422e342438b6b232a204443d8b608843179413b842f0e2a2dac238843116f903761cf80dd022e00341ee8b9309262eb43e5842117351f2e2f2827700ce15e4015842f176e4e545d4845b232a1f84406881710220cc441a87a910f630840498601172e14049e3449389261f161e08b9a8ea31f143a846798e2a19e2386c65322ee4652218c653224910be2338bf5222a46521cfc00d073e045a210c48928450f1614d87de81bb045c006842101ba2e2421783c513223262217c5430a8a16742cd8850878b10c41ee83c50afe15042a2842f0bba0f52218c3dd078a00a43e88b1c885f43643e791990cba194c1988c11184232c21cfd3090776319206ec4210bca019c08b83dd078a0374014800d0afe021414985410a8a26441eb83d517de00542b7916f17ca166c2a185410a8a28ec51a8a3908620e7c21791688927123ca114421822e0f7406e8bce878b0a241388bda81bb003459f87d510f609ec2bf811707ba1d943ac853f0a8a191c06e8b5d17121794a06841b16f1037600680dd078a4fe459f87d510f61f6440a827b005215fc2a0854528460f542ee933519463264624845b07150f1659f87d510f609ec2bf85410a8a26441eb83d5002a17742b7916f266a11643ec88150fb600a42bf8c9918ca0e2c2cd8c490f9a124c3298cb081bb1d943ac8647001a121459f87d510f61f643d3827b005215fc29f85410a8a0f5c295852907aa018c0c887090bba022c06a80dd08424d246464117801a14fc2a08117078a201401487cb04f62cfc3ec87a7090a1c3463d852b00d20644049470d801a15fc014827b167e12143868b1f06e51f2e08b83c5100a00a4006857f17d22fe41448b1d0e1b178c03487cb1642116424784910e192d6607f812e967f00a42bf827b046207da402c01f176a0f1408b800d167e201422c848f092231f45fe8c4d0c5e0a0c997480596b21d645d1880517f92e8e2f180690af214fc2a08283266a21fc3d38bcc96b31d6463e8805900a0e1259fc117078a2d645e58ba3001a15e429f85410bc630b43d488810c0245d499a8709167e2f72616c0690a7e15045e6c093032214aa5e5cb59078a045c29f854105060a2c5ee8b8f837614aa5acc117090a0f12386c7d10fb220541c58c3d189a1c3432987ce96a320649fb4b218a7e15043ec87d50f4e21ec049860103221c242964b1f900a12440068c2d078230d258ec57f22592c562bf81f690a331948f08bca900b06ec29f8541092250823e5c47927f11e665c791e1173d10ce0b68b14878b0f144d58432891b14fc2a0848d10a230b2219c00d076e2de21e2cb75022e00345b783c508562dac2198b888f27150c2a29373075110ce2a2854323c22d6401f822d003e2c845be80690e2615e42f184330fa24eac5ab44338f1610cc3e743c596de077404283c5037e1e4c2158b6a8f2701a400687130a7e15045908b7d090214a43978b89171a15e42f1865324b90f1600687930a7e1504240852a822f003408b8b8116ea0f143c9c3c116d51c4e2a185450b3a166c5ac91e116dd0f162a185410a8a50ac5be84d102862dbc571839b159d050e2a185452815045e08b814309120dca0a1c117078a050c215c3c10019050e006853f0a8630d462681430d721afc2158c188e1b150c2a2859d0b36181e5df91e11861050e6269395187a) (ReplayFast.packedGroup 6 0x4c2411f858f0ad61d943ab8621018a4fe4445915724760c7489f81e5286a2e3403b841b06ca0d8c2a980ad001e004c0198159095e12848e98adf0bea2b824b4c8f7144249844b482430ad615a4a088569048650e4a1082ab285150e62b5856928aa4e52a08c62327670c74a1c9348a46706341a94e5d806a505a4b4c8f7144215ac2b49349272e50449308a2111ee39749cb934901c61d94a2593b324664fe40f2816b00be25a29d9c23b27663a2aa25ce5d140550ce02782189cbb503c51088f70ad615a49a48e5d2823188c32c83e92851397647b926114424d2472e856b0ad2222c8b28b8d06ca5042a17c0350159504616394110bea281a72ed433281d23de51088f724c135866b0862f1ac523de47b890b11ee3974a1754338ad248cca109429a82209b470a83bb1c1523de16482bd11ee3976a148e5c84d7385c1358ce2a76709b470a528181924eca72ed4470ad639742c786e10bb208fc940944b1237246c2028a94a50339e4707828319b61964a19940c9cbb15ac2b487651cba0c7412194550c46087400780150096011c027928103ca50440528ccd850609b46664e5da88e23e43108e5d12360b142028a0a9cbb15a473b8e0f077648cc8b28e5c9c1f39e41368e0ea81b503472854558c42090c10482ab17fa50441368e150786383a8b6c75d0eae45b255ec141027e2af29fcc1db27f20ac2a29c18d03060dd247cd45311ca0ae447c545385760b144ee5451809a12941d6544f86760ba2a26d0c50995512e3109431921650be15d8a54a2cb50bc3108765075e459400a9430a893188420d5447859223faa17c6210eca12945fe8015019a50baa22c415272d510e6d98bcd1bd551060628621287f106c07551458d4204fc8a2543d8c9e0792a1dc77303de1542a1cc21d001e012ca0b8bbaa6e718849b94bc38eba1d943ab8bc32856086aa1bc1b7015502960d880a4a6df00cc9b75335a66a4802a1ad201076a50cc732493b8586016c49d54338eca18848d28015019a50c6026942fa496446c158542b801e505aa14c621083d509e36c8592a81f509c319940ea84f3a2c31a8e78a84b1fbc16654238902493aa10c3e9009e0eaaa0bc075036202b2a0ac4af074d50469fa8e8aa81f18bc73b4a1994320b0c475540d876a39724e5c9cb139150062a986bca72f15ac2b49396a7f30cfc03f924aa7c30cfc13049cb8736272a9ebc77326c54f4e46082cb12694f0e0dd8132a77707ac9b153b380ee0ac29d8c36505d14ebe0db8132a7571d940db93a5a1c604ba9a4d3492743077c0725397a2ae4e5607580c70c454e1e1dd83c1200545b629087308de71bcc8b64a1d91e60b0c50e5373942e0b0c474536f836e04bc9b3c01901494d960de80aaa6c7202c2a8535d8f4e3f12467c2cb119d4d262b58569258e03945dd80c50c454d0624184cc812b0ed473340918d421b1a001c0950006024299ac3b51cc94ca63b89320a6471a849e953218d4218e4363930d913e2222445c0c505612196432888b0c714c2637085d8a607273c2dd89d0a5c70aac31152d980ee02a2964c06909a54b1e0ed80e4a55f0364474529d87823962939c3e522a549863ab8384a4bb0f047e64cd399a60a0413f8ce299a7334c1418e4ca46715ac2b492328a5b154c2965255823a002c049481d81e22072478c0d90c5e23c2919c2ab0432005412f52278556097290fc17d021922e60ed88b8978f008c5e3405788ca015a8f0c5852749472e32e93e09a9700a46a54255a3360952852c75d214946d6066929ca35f15ec9d749ab88be26aa33cc5810cf1466611593b0925f1dac4974db9803e36e28bbc02d26c545ce11e935c8603012c180516fa5964b228b4c1eb25c544ee3b791ae839b0d640e64bbf820e2efa5dbc1eb176d2e4e2c58b92a25b00a49d55125805a07e23efc45f0fbd445e015838aa1fb160c87350bd86f64d922a6c5370a9940d63b988a6993f09dc64f500f8f0e0e1a5dcc6b517712c760118b1c969b4d045a65001845a4aba19ac35b06693fee23a93209b8b07ac9194dbd88fe4c32658c541217932be01a9216995718bc4e74b2188ca2c8264fc0670bca093264cc4d907b532560348dbd0f153236925825a98fb438c09b4c7b8b42168c3b3422384464f0a63bc6a105e531be03b8073056931962a7882f07c131560c184f0985b1d843ae8671239930461e183b92075301602683a8889b07640e04151802e05442264bfd8b520eaa5fcc04903c92fbe5f78919080a2b425f7c40d080224425f4cbe9081a102c48d4be99232103c57a4bdd847208f496c4bdb818607925e6c46708da378a5e5cbdb179a0eec5e54bdb979a2f2c5e683c31ff52f2e5e5900e979b0efc5e64bcf8b3a080a5e6c3c1076a40d25e5c3c3077240025e3c22526ce01825e1d1b1043605248f34bbf83ba19a41744bbb8a8a031c0f24bb988e64b1a5dbc4fd24052ed642a883897530dbc8bc4ba38c3215d25cbc08109c20f6a5c9c031222d2e3603b826097131d5c3ae873096fb1e0c9134b79a48a2dd604e809716cb42fc0b74b6183d6069a5aec1eb035102e605b80b90f42023a595c77325892c860168056903b195416d480f89f625aa3efc0f327751f2e0db8077051e499a3ccc6650d251c4e01690fd03f119fe3b9921e8c0f13446e293028b37213c8b98898885b20743ec4117822e)) (q (ReplayFast.packedGroup 6 0x51ea31cc757070a0c74187821f0aee15a42d9858d0b1e08fc9cb8d2122ca18e2748c033275518e61ff860515121dc431c8889113e02442db8a689a4315ac2b48623288a294a2dbceb3004607e43e887d90fba20542db4d0991ee018ca3d8d091d2218842a38d209d235164a3d82031a12372e121856b0ad2188c3ab93b307093486133827d08365212684c1ef11ee018c13e82030c0a16cc9cb83ff10c9339e35083130d8d21963ba88650aa125f608381e480c7018c516493b83ee1f543f782d680c7339c03145cda5861332031c8f70aee51ec10f897d040603542b585690c460f7ca2283e907ca018c121858d0b1e173449d8659269124ee49d8d0880c7080c47b947b28b225f41ff823f00c64d224bed397040524ee01181f70fa21f643ea90d90f1a1e7c43d893b0e1a0104030815b12fa167ca2e83a092fb3ab44be8e9100e213343c5846f090a3abc0798d668e1b3bbc755870d1ff124ee01181f70faa21ec3f787d9102a0ed4166893b05363bec78190fd28f2290249dceb71d26178c038893a9a133acc011803f03ee2f1c3e8815b21b21e3426584971a1234662cf83a09a133c04386902c99cf51ec101829901aa087c47b85771433008c0fb94250fa925f675a8ead271e3ac248dc18d030a11522dbc97d076a154c1c5904108ce4122031c21f0ad615a412180630532188c32c83df245e508493985b70c5e246a49dc031273e07da48dc577004607dc3eb87d5110621ec48d893b19ce3bfa49dc577004607dc3e888190bca01c41e6491ba0560ed48048591006a0e4486b9063090211c46e5905b20aa194c45845b78aee008c49d81f70fa216dc78f904500e201041da878b204600d41c890d708e237a407990808b6f15dc2db83bb07823c0480185e70b2200d41c887cf209211c4329903c80c7090c10f891b143615ac9398569284215dc1558a190c5e008c0fb87d10fb21f5486c87b310f6018c77f8f0919cf0ed477b8591006a0e447908481271e3c6a031c0230bca2264126902b00c60ed48048591006a0e4486b9063015a11c46e58191220e415250cc56b24e615dc01181f70fa2436449d889928ed24ee83083bb2059246e2b58569272a090c10f856b0aee188410482ab17fa413c81b420391ee51ec48d820314321884a18893a943323dca3d891b0ad615a43118a1904fa33c413d82ab0486163c68f83bf083e34da50ec157061523be47781f6943323dca3d891b1277080c51648ef8faa1fbc1674203a88e080a31bd17b0d29080e9b9841f0aee087c31b802303ee1f543f787d111de4dcc10148f3890a4f0a101c633043e15ac2b4862305320b3406c82990b1e3464101824104120ed45fe8d208407163c68c858d1a7220d43ee821f0ada15a418e823f19ce00fc10185630b3e34848d283a7002e125c24e82e71a623424230931891df18dc2c7821f0aee008c0fb87d50fde23cc9b9821f0ad615a4477862291e7347c1df8d37083e23ae1f483b51a4918de3ab923b043e15dc1238243063a0cac31b86330c6218bc0fa87d50fde23aca4388ef8532036416648eb83fa5224310893a8c6f090c0fe824706560c743ab923b11d618d431b88ef1a92188406c8a1891d7090c0fe824706560c743ab923b143a352406c88c111d623cc83ac771114d2876123832b20ea16ec50e548b806207e2a44c41f1a694ee69dc87d0a9033c7c77c83b31e0151e633b9192a0eb1884121820917fa107c81bd075077640da990cd490776349248dd47b11ee15ac2b49321291209e413e82671236188c32c94271e2a0fa4a3c542787860efca13491b8c42107c310891b290152265169321a64209f45105487848e090c18e832b03fa24ee49d8a199432287445388c0a643511c990548584860aac78a86351e3d4c863ab8605070e4ba4187831d15121dc4a4283ff083e188450c85bb264152163ab80ab070a06f40d8917b0ad61d742ad937311de454c83884f31485520e81183b520894cf699e87d4a09f18bc789802303ee1f4486c889922a6413aa3ac2ab28e952062b48fe11e2a0aac121858f22ca51fe80883b5206d43be87792ea91df103c20188eea8fb041ca2747a580521e949bd40038052000c3d2c7a503ed51ee47b822f13c90abe3ab8385012e06c415754799e020eec1da94279e3e163c77c4eb98dc2509a759ceb91d6551de78083bb1e3d3ae61da8eb8a8eb508477c83b51e010abe3ab8387018a0abc9735473a21a0f3aa38c02d03ed1d4629b875122d1519ea339464a8df072c0d3546d84f209f413d8d12855f1d743b287570ec2180c157546ba8ca519ca3282c7059623a2a32d46513dd51a620f9292a8cf28b4162890aa8cb271416488dc92fb400c467c0410b3e080a466c8cd058e233a466c8cd059225f2a31c3ab019a0ac2a30d433009e18845fe545fa8b60b2494e545d892e132a702c26d1c09516e54488c3062623ea47bc8f728b31d5c1c3529d951229ac189895a999b4a74745426b999a09aaa2bd3c90b2651562408390814b01d4052544b80f202a2a1ccb8d06c643b2a1ad0c1061950467048e58831305fc0c48374a66b0af416385bb13bd38261418cd491f30a0c73248db91f20b2415e82c711b525a673c828319b523de510856b0ad223dc4b4858f2822188c06380eb07d24cd413693490cb238241da8e0aa82325a49308a2111ee) (q (ReplayFast.packedGroup 6 0x202a46bd465058e519a466c8cd11ad239e49282c70592239a6fdc22f1bf552762d49420a93710041cd882f0aa152662d085d4905f20bc91f5497817a100445754958ae215cc31154938d8615ec0b953978ed621020b9c6a1027e0dec3b581e70fea1e6c43792cd18ee05cc9cb54918832175c324548f827e1a84994548d83be03aa8fbc15708820c34a1993e8884f109c8fb41a78a12069aa44c14d0985521e063841501d5521608993288f7b1ef40b2547b806604baa37c5eb0cb11eee0f3920310c621843dd915928de0592a3cc5a10ba5515e97881e4a88b0eac9f454358b4217429e1c31d070d2e8e30e8ba2a58b1dac33b86c2a2db111462a4e51a5f645b2420c8411ca13c5678a893c8933227c24c867325894a5e2228670a50300cc09851f78ce619c2827c66f0ae93c5602d88e88d4b0b8c33844998d4a05143ae8761108a1fdc24c4f1383de044c8fb91c89e07398c1da8e5690831a7c42093d09d6f110426640b7880a02dc4574bc397864fe42da473fa09e24f224cc499252e109c16c8670855f0abc89f46c98cc61a5a362c6c90e7e1b1270cc72f0d29383e34f86c696c308e471d49fd9d6e383a4f9c183038120ae97a864887c3034c0f2406387c2018c30b8a210f7e0ae452647bfa60e2792351c77327750f861f0894e8d1b01ec12f43e1a502018c34684192786018c940868d08324bf493486150c2e15b42b483e10a42192426485cb23f23c521f0c06325020f8470c868d083219242e594348d1b018c34693c30d1a018c94092690c2a185c2b6856916c219242e591f91e2a132a346ce190eae0e1c03183e10c2a0ffc41587bf25d20c8434684b10d4628f415c8a008d4707bc3ae8757286a1cc427b854b10c6211451082b913f227cc35189fc8f7f2a1403186170c2a4a04934882b16c245ec1b2875d0eae1a3c39884f70ad215b43ab838706aa3c0c5448a6f1332297c3b987be9e07132c237831d02ae3c0c9f44b6187c22a2a4c5c4f503b212b2415c0630c820ffc3ab8387061e49a41aa86170ad61d74a22917b06ca097426683210d121cc427b8b61209e28ac0f78f130a96072c09f88611056262aa22ce1907c213349749435945e0ae44f84f158eae0e1c3b08365065e055c781943509593ade13e8f1496c309ac75c803528ad20ae8ac8b6087c3018c510947910560ae41f085cb126d393e05e88af828a3ada415d479288a018a38ec82b1c9d069e38e88af034d20ae13e882aa8f3018c510861707c2172ca3c82b913c93c5678a82671cf151e602f89d49c9f1dac72786c887c34a0403183e1288f106432454458c2e25021f0c3e1288a3862942d2850e3d511651082b900c64f4c4f24e1980c6185c526482ba15e09b432c8e1887c3253c54280630c2e0ffca2292e90eae0e1c18e830f149a07bc3b7855110be20ac431889f00c618543028a8914be29f404880bd07760f82a22d42500c6288430b9427926e0ae44a04eb787361a9475b4dff899637fc266542580be2792781c7650ec250cc1d5830d002e012478153d38b9619229e1c5c90c914ece32c93ab84be01ec072539fa82e03929cbc6e9272b08049de538f81e61c4a9b9d42104854d2623884ac9d874d245154e7b80be24f249dd0131cf63b0c018822112754d262008a22a27724f402f89c49bff10fc9f44cf18476089c1178dfe84d733c4135492f85363bd23a1c1ef125e19dc3a1913a8a3f147c9144e4f9c9e1c82940d28111fd4ca687c86c2a6331a8498552f58c2a1072940d2810576018c30b92eb80b62502961c7730aa128d62028a34a503016c49e52538032005c0694f13a3ee152a779cf1307823bca90cc1570619475627a846f0a650b168ea82c5057223d28eac8dd057627528b2d3d3058e0b2445f515b88063bfa89ec40b1dfd261e940924a91af235c4c3492594260b144925075934a044c54e504f9312044c512502ba3aa153a4c7c2bd059223d246bc98f058a235a811d15b2405400e4cb811314c53fe6a3091649e4327bc78dc2b914a93c0ea2781e49dff16ec99442038816080a3dec7bd11460242432c40b10c93be61bc86a525424baa777c69f14c93ade92983e09d6b101c432c1ef10c939460a08e509cef08ec73b4eb3827e31da757c2d918ed0d5e0f5835724313ab627984ed030e114a73bc22f1ced21ae3b9886a9ca30e6c34f849a9c9f224c44e486b83de21aa690c7750aa1068e0f381a302c923de89e868091d7145c27941d183a20f8231cc5bb20e916de1e083bb1c9d0b5672883c11ced080e2dd886480c70b5447b806304ce09f4101947b11d603149749157227e16dc12182ab1a4116de1ff875724760e1431c831d061e0a6410f85770ad216cc2c6858f047e4594940895b129616dc54492e70d4225643b893bb1251372e9fc81e49a134bd40304639848e09042c782ab1a110b5647b820301aa51ec10f863911d60a6416a87ed0fa6372a749c0310715372e10f8577004607e2475d459040651ec4758dca9a4315a478f83bb284e3c04a108f1491d715ac2b48623040623dc031827b04ce09f42c7856b1a42196407688eb1a3d3486a138ef9076a3c541f48f009a1315a4a138ef91e2a0ed4a108f008c7351eca2c832b1a12516403182bd11ee099c13e820328f618e47498d209d57438c0ac4e938ad2090ca4282ab284251da690c2031b96) (ReplayFast.packedGroup 6 0x23fc15d8a4c812328843ab860520460dec15c80f70e1245ec1008615070e45e4187835506ca02444d18a9313da29e40f3853d017a4f0c125817714d204fc85e879b10061edc19b81650e7a044c0b9409181ee45e41b28757070e0c3c100861522f6288481182b900c618140f7877313ca4f0c04889970aa2266a048c6050c2a0b14125877303de14dc384837b0eba1d840d28177054e0b7c350819701222a448e6851b254a0442048c13f0ee607bc29b837b017a42f43cd88a310be02441e192c285bf18543ae86050ec22984a4d91cd14ca1a1c35242a794c60a9c54642c58ee607bc538855114b90a9e09f8172840303dc51090231196018c556917906ca1d5c1c3830f22f61c2415c837b0eba18143b0853703de1dcc4d289ef14f606949e1824b02ee2a7453586a1027e05cc54a8ba30d0e065c45e8aa8832f14dc3798bb682e71a841bd80bd217a1f9c4518873054e024436186ef0de208042bd88f682231a1c94b40f78222408c07b926906aa1d5c1c3830f0c2a0dec51080630eba1814162817321722a4c5578a7914d214f43b591cd04961bb4350887510e2200444f8337258a05ec54d8925154d05ce1ba8aaf06620d5418786150c0a1dac4d18a9314d2079c29e80bd239a1a8409f865105be523c36188a31136227485e81731126065c2fb872085bf232454d91cd0ca2185454980bd0a7a1dac30286730cea05cc44d809107860eec457923f154620b422087f71d5e30b2162c75714420ae49e189ec822303dc4658aac81ef04443b981ef2046232c3ab8605150e18541c39269061e0d5407b8375058a0b7c5368a970aa31a8420093630aa20eec41742df8c26185430881ef06f6018c3ae86050e860b7c3b985370aea2494213920310be1b9c53b931914cd1b9e3b985370dd621bc3508a5e884f13ec54142df8ee614dc5318a73151a1a84200930b24ed0b168118a2105721d5c89e40f791962a1c30886150c2649a41aa8757070e0c3c51082b900c61d7430290b9058a269c198877303de14dc1bd8743133a266c4cb80bd0d4204fc2ba865105be480c431885f0fee227c437879b259a3acc04886c30dd203dc100857b27790b7e27b84fb1342063422284f0858b1d5c85c93c3130104460c887731442408c15c837b1196080c031875d0eae0b141c38385061e0dd40d281110c22185416f91cd084e2a7c54b8a6d017a04fc3738aab031a111427a915321ca09aa373c4fd02f222d2213c77303220dd41aa81ef0a0e480c43188610fee4564213817122d2021496344278eba4ecc1a982d91d66297a16fc613061e1dcc0f7875d0ec20c744f889e90a0e473490182df10c647dc422889f13d62cac21392e0822306443ab838506ea0cc41aa8387061e1dcc0f7853706f6181455889ef0a0e4f0c90187bb14d6218c42f81110d4204fc3fb889f10de1b0c9668c770dce1ba433a9394858b288415d88cb040650c4480945b22b60b12480c6150ee607bc29b8a210576018c302890d058a240428391cd017a480c328886310be227c3ff92e522b623ec35094930121456e3ab93c2a1f30c4c5244d4f9a9e09b46b1502384062932789d1f906193946985885e9ac3141c811916895730b1451041a58ee60692465c203144209fe15e8a4c839717ac12e41a583de1414465811323923c4c13f8861039645640d24979802a033492541418d3e050487c86c692d717d44b54203929e2a241018617150d242e53589a515622a74464c76b2891186e13e827b19910abe6b2827d1bd9080e30b861b0c3e28840318757286a232410190b9055e455c89f8243171a47fca10942904fa242a157c61f055d080e3ab838700c6185ca1a820322ca0cbc4bc8d611ca22ae26b0c5bb00c6185ca1a81331ac229fc55dc11313312ae62dd8757070a0d941c3830f0ee22ae4926863895734bec310875d0ec22ae4420919b15761a960a884410d4935865108de904fa35824bcd1650eae0e1c18780630c2e50d43108a210c0a25e48ad946728d651d62fa8a8aa8d716ec3b88eff095e5192a33c40314f95196530884114c9456e2dd87710d2a456c53689a7153e04fc04881e7022643e28adc5bb0bea423433b8a6322b62a32a24c1e7022619dca47540f9cca09ec6924979a2ca1d5c1c3830f04061884510860514d22a4c4bc8aaea2cb1d5c51082c7227b4f0c4f2490b84ce51d2464ca21059218843ab8605119245ec1c3830f281e434c89e48c98406242c4649197061e45f41aa8a2105921884302916506ca23ec48088d111fa04fc2018eff02ee0a0c72881a30226240a8b2c203121623248cb830f14420b243108605227b23ec480890d12f3100c2fa8efe9217288430b90d311ad232651082c912112316054826a917b146c22292a50ce1080e48582030c2e288445e89790592232245ec6170406256c3b986210c2e151c84f820314421d5c30282c922ca434c2dd88c50d420e1c187913d26c617d40f588bc9d6f3adc256420384062a22757c13f1d5d080e101890ba2ae151c30b94488407185c101805b1215503e30b946a8407188430b8547084607bc031943514421814101827d281d475e8a984f4a2db09b47034d0f99a2343a5aec27d04ce35ea2a7c1eb0a9e218c43087f722b20bd40e58b5c91973c4c0e588ca924b14748b648cb8226475a45ec8cb22f622f2405d2c30d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x12b42654b2b9a061afc68342f18d420bc255cd1051b112ade1da8d2295670efc77b47c1908a1f023d2c2710f492aae0ef80e68887133422184ca9553371487887c8905b061c4164aa18bd20f941ea41a58eae48ec0d248758eca17ac131887500f6079254dc51b0e6106964a7805b03492a5686093e8808b01141024a9185ee091a53bc509244529c63b5911c9217242c5434a618a3248a252ac24705fa090a4efd24d114d276e1ff8648834b069447f42038eca080c8f3821c90171dcc40549d7a76a51ea4d0c10b08a9267628b87309337404c1da90389317011468c497d8ede3192206c1f10ee610349b1493b8ee610049dd4925874a0142485c2c31499240631a903491ef003c9ac48cba76a0ba2464c75d0ec2262a44ec7650ec20c340f2889d289d22f624a84cc915f141c942489d8eca040c4be4893818e1054074487580fe1d0a437d3410e6d20be9538afe905b20b427a43f7818e0fda416c4f3088e14ca400c0c300a1080e02582028e8717ac13145518b1a50d21abc0a101c90cde2d483a682a7030c0a98050849715a43a141a584961d5c0d2948d250603ac5dd80c30f6e4f0c162c20304850696162824b034a02443b283ff082a1edc19b83570486091c2f581fd05260a4407181052472012c10681e502e20d540508085061e18145d48a89100212bc2a8894f0ee216ec31c9464900320044a7882d0c72265a416c82d034604fc52f482d8c72400a400c90b12b51fd63fa8a828fd712542644337866e092c1628415292a154c0d2809106ae15ac2f582930522027c04c80e323fe3a443f584c9092a2ea434947f593321c362808a8a866f092c16284150f6e16a49b942c58eae0e14162870d066e024404c809f0142069426684cb06c21fac2508443087e063c5dd47eb8ec21f9e86284ac8e1b0cdc06383e901d50cde04882c5013e069426684cb04961d843db841b0486523419b84ad0886188e97880ea866f013c5fe42c581da331c125c0910c46185430891530132027c0508613034a087c3ab8385070e4f0c5d48361051e0c3c19b864901d652348fe85cb047e076c33a87e725fa4634048826501aa189416b948d0fce4bf48f286490b661fac86c82c51002132430a809104ca181412582d9129e2a243868a970ed62a3c29d869f0d8e226c3fa930b1d662aca386ca8107360efc386480185ae1fb43e991671276503442781f7004a36b23f3c7e709950cde30984190c82090c9b9820300960cda170c57505c248e23f3c7611d6e47323ddc293052e0d9c131462381da190420c81a50c46039219bc4cd09961d8419b4623899a132c30986150ec2077c33a83379d6e0cdc25684710b2647321abc6230f6e0d5a2a8c55114a91ede3ae87650eae31eca1a87438ad6188a39ec50115d9080e3ae87650eae080a390c5e907b11c7e81090890766410a38ec5bb207e0ed480e46f38eca0a9e03a807303c905ce97380aa812302440b982a700c6185ca3c8757070e0e140b586f10eae28841c2861f1ff2153a378c76505560ab46e546efa2f602aa373c76503961a3488d42a7854e05cc55c433b820e0cec171467580920eaa0e8c69f0736074424d42a78eae024415381730eca19d430f80c50dce039233ac09102e6288403186ef28f212dc33a856f0b524ecc2a746ef82e6018c30994908dcf1b9c1c342a7854e1894a20806302e61894a3c8a21058e0af404887570c0a4cd44ef89db08160e1c18f830f13ae3bfc136827d259651bc70a46e7870a0c7c5e146c38bd6097a352c2271c0209b46f742a7854e510451081731e4119d651086750c32031c9d980eb07d2153a33ac623074e17ac2a7d42904ce09f4a3b42a780c605cc30985d724d2184430986170c2a018c9d982a7074e184c30a83ab001e0054061939f05890a9e5108063054d126603f81e4854f0a9c8ff826a854f50a4133827d2901080e8d8821c84031a842a741a58eae48ea0b9c7572476024207bc1ab015902464a781a51442408c15c88cb13de02448bd81a51442408c15c88cb13de06941018757070a4f0c04890b9039603dc0b982031442018c3ae87650eae0804a1a826b0486038c0d891b12132087207bc0f715110806153855a81232a243ab81732786018c0d2820314420244a1a84990ade17ac10045f781d6090c061821c8aa32b4c5738e4f156d1266a43862306af16ac1214353820204ba19bd2d1099508061358243257a08720d2ca89040245ec0d242df8022097a0d2c173012208040d280631442080c934836503961064135909513fa04cc30a80eb01862ff44cc8a7f02260ee41df8daa858b18543b28761239a43140a894568497120c2378c2c8403092c100817301224bf42918998849708043088a2102e6080c048841925660b1412589a6858b4bf493482a7837a09aa125c757070e49a497e93c909ee184420c8355061e288412586490b661c72125c67713390806308861302e6080c51080630eae03dc20c92fd256613dc10094910a2a12bc32485b3070e49a49e1830f06aa09ac04291cd1516079c30a876b049605e40d487c114be1264540424b952221045504201832205cc04884190c22018c93492fd04064acc309861514421d74298837528a60d4c135904f23ad069629092fc832f141c972819710060a0c3e18356832f0d7497290b70e3d05ce1018a210223) (ReplayFast.packedGroup 6 0x12bc24f838f0f46394c7a98f4f1e9a1c5422e8ae09ca7394c1da8f5a9ca7119c53f47a38c4a406494781b714fe1e8c9068e5508ba394a906c46708c239f23d1c58900461e8c906827d281e0ed468f50198c4a406453f51d39f261c4a80cd1d3241a09f480c846708da379280ccdb5203e117c80c47078a7e45f475092930c2e465c8da86e126c643cc06490d103be076c20990e5012a0a6431283410bde0984383826509de15d486085c525de0cbc25e816d071e29fc818920d255e35542358e54a55f119c2368d5ea41b16249ca50d186ca0dbc8e286f704c13a868be91970c2e14fc3c393711ce21b5c2c6920c9ce31e1c76340958f0e025476347a384f623ba169c0c904c1025604a8ea10f0e189489b8413273e41241da8299204e47f42c78d4d228637b4747822f04f60b3c3f687d32601025675082990f0e189489b8419012a0b4c3d1858504fa4e523d1ce5b23fa42bc95742d3812a1e1c89b84131d42465c30b82990c4a09949d990d11cb646d48fe914321ca33948488e7101b23f1416987ed0f454ece1328ea1053218942c2939580464e5204ac787226e104c9cf84191d42185c14c86250b0602541da8e6700624e529cfd1a50b4a19d402790f2a55f4abc6725395845e23ba04ac265050609f46728c6f0152003c8d28094a6e7169c10d51b585660ad4023823f0b4e4d8c190821a9d431e1c7638ea10b1a163c2e48569226e104c8cb86171eaa4e5425b91b5234a4dca9cacf55074e4dce1da8f609d431e1c763917d232e185c29f8ea10dae4dc4906c6930d2e1c943b38c7b095e175c18e86b69d431e1c89b84131d8e465c30b82991f12483410f923b260a08fc2e28e31236a3a841d5858500463d8446787dd0fa207dc85691fd23bd48363c391371d8e465c9068f5523fa450c6838d911c62154c3708f8326c606748798ea103b608940e08982a41b1e1c7639197076a3d84370920ca6e3198432f8766a6c708fc8e753598f0e4d629b0c6d71c314d662a99136a69345f41b780ab266f1e1420c9136a66b1ddc3984337874e0cdc98cc5ad0ecd4c3663d85d0a5cb4b142ec52e38f124bb292cc40f0399477e1da8f54985b05b48cb488f92660adc31083369113116c23390828fd3049c09091df03ca05fc92c463f8ee230b2152c53d06f6183c3f482a483a318243b885bb0c7e2224447884503a14b860a5816e906300b40fc8115a1f604520e8c83103a14b76331844ea5a33d2c7b784691b0d4b1612085a70ba14b0e2b885d0a16f42dc81252b38ae219d2818d0311e9e3e0c2368d8aa54f11a47a652a585ee043294bc609016d4a161d6804921b949de1e08f4ea4e73de47a884631b1949c67a78f7708c6362a926c0370721492e2f683d48a4f149c39c52498eba1d4c3234c658ee2102c632523f8b8a172c37a52278b16118c08fc0f32649046608f80050231488e2d285d4a4274d840f95203847e4c228fbc22f2255479e2f1827d266d1dd63ba81eb28313e4e07980f11f252c6e2d0938896331af40df853293832c6458d850113811b0698686c0a33300848cc51118b024442180c1030601073615e81cca00709ac80151c98bd64722290c77b0a4123ae37c88ea9d670c4c759512d8bd6489a0a8c6ad02a144ae2c2912c8a3f1be428f4a1d8d6a2872859c5b1286542c62f49272992b007c64a40b980ca02e2850c5ab28c12ff61f48bfc852b1d0c14a5003a16244ac85982711a092b4e74590031a9110068f390a108022b4a8f3d0a115e9475e28591c190aa204285bd08308c637aa55cc19d023a002c0464a39a16e2ae48e04407880e28e2818d0311b22119c6c0503188d611a47aa4c11982241a41dd9030a2cb19040764ec9a2ca08dc1128ec89d3f16ac10b4cf199e23a7a663ccc701d947262d592e2a25742c413990b293f308dc71744079402101c4fc4ecfa2563b3c1128e8aa25708dc8954f339e660f04797518d88ce0e2a8c4c3c1076a411a8b3c07126e14596742822d1bf9456e73e8d5f08ca3a2289ec5871d1944ae700822d1d1544762c48f889d4f08dc1128ea6a23716ac10c51059f1211b46c750f1a25616242c58f549d3f3a7c8c48df09d3f08dc1128e9ea16f42dc8e044939b0a362c6c084931b1142de232846d1e99426600993dca11f220c754c6530d0137d67548e4b045a37d2754c225046e3aa276fcedf211e3d2a76fcedf211f0ee41df8f46a09f3dcc1398edaa08707ac924503fa7d2132a810d021206b3dc4811c3c11e9540861e183bf1ea1404ea46928301d62eec33a4fb7807e2f1a779d2dd07760f047a34ec1899a130c0a684ac9d4b3a9411e822b1d813a967db822d1d490fde30c914b07ed1486290855a8b7b16fc2de8afa95673bcc1e18ab2a00709c478f4ff985561b0a269c07109a53c86144863c99ab33541da8cd6934319bc4d04eff8b0a07e277bc5e504ee019c938808e9dc3160c8b54edf876a3d5a69bcf53076a3d7a4b4c96904fa34dc13d89689d23389c1448cfc8fcb3a443f24ed79c5a3b7c1398f849da709ac5104eb79daa09cc7104eaf9c4609cc76b4e91a11e3b841378e2e8fcb3b4c7a182731c3d0a8e3f282a29bdf52240b74dcb822625926d8c4cd2692132a6d6c11303ce348e189948e9a331d9463bc10508a1319669085bb242530b62dd863e9787376c2308db0964316240ce8b20976f)) (q (ReplayFast.packedGroup 6 0x6bc0984a678a7214dca2748d58a7214dc899944f11aa14e457848d58e82074c0e485390e9601bc33186730a6a23549b0937107de4fa4533932912c9299e4ab831314cd4d86331853526c1235603786630a6a23549b0c14d28824dc246ac53900de19942b6857308b213344b2810f08b214e408988d5061e0c4c8898a6691ab01bc29c83ff00b60f0c1df936111aa452c44953618ab60e3c8a590a71886305c9b081bea2670ffc86e861500de15b458d83c300de198c33286510a7214ec63a8c0d192603e421e8839104644ca91ec18700352c4e0ed83f109e92bbe48b840f15dd2c1e0ef84ac95ab076c27a406f80de50ca4d7c18d24791bd629b853d1525104629d89ae80df01bc58943b18a7214ec571406f896a2c1c037841107fe52443bd83b115aa1bd428b855a8deb14f429c8535159e0fd425183a30dea1d9a1d8d48900de12bc1c783c30822310c2308c930762503a56ac53d0a7250d430a8b8915aa2b3aa48d489096a1044a47d48f21a22bfaa47c677151552262578a7ea9031bf43808574a8f3185486e4b0787fe2c1c9499432a8ef162422e87191d5151ae1ff9292a8cb14f429d8acca8c3317c1d88c42a8af031c1fd5449893a2db2a1ec03707294e4e29d853715c92c1e5838b138a762a02583c3c300de14d41ff8b1327262c1ca2483d507b6004403e83931886515ca1e83faa8af14e429a85370eae1d7430a930d289f12d45765449a7262c4ca244b07a7262c4c583944981020f6aa20c76107de12b2583cb0709422c4c29a81e500fa3262583d3931626104429c8b07090a0f54a20846115b5510629a943d0762315aa1ec4a507e20792583c41127262c4ca1e4b038a7a14e429b8b07095e2c0aa1ec5390a6e452c1ed807d287a2dec2368aed095e2b6aa1ec58708c2319c41d8813222e14d40f284a507622cf29c9c3bf272650ca356c5a30d5a15d2a19c53715094e4e26f8b13078601bc2088535095e155425a838f18864c3463d8ad50c2a49ac2ba4b1388222c4c1e98ad58a7a14dc56884af0a2e12d45658ad70cee2b52589c5e90bda15bc0378b1327260e3c31283c300de104429c8535272650a42aa84b50ba2310c3b3849f15b6118464953938a7214dc2578aec962714e429b8aed162617a42b7806f07fe155425a9392962717a42f683c300de104429c853507fe50a425785550c8a1d9c589849f19260e3c2308c42a85314e429b8aeca84300d403c80a6a83350245d547f3907a319a1e8c53d0a7201c42f383d080df10443f9858f00de0f0c654406f8786163c2b69419192601bc5da94551939506623883910026114c1dc940f893a317a9d9cb532766326a9fdc01702614fbe07f8134a7ab3fec64b539587e219d290bc7db22411fce3f98410a40f44d461251b7850e45d241bc53d0a7220da899cb53195134be23c91b6995b11e49ea4c9b8a7214dc9fd4c678a7214ec3298434989734bc88347f3877e1fcc5e3c3b9185d2ed629c853b0ca611745e38bb508692f1e29c85370e2a117428547f3877e2e642bb8c4b18761fcc5b4846501e64f3c01693ee8fe70efc6258c3b188e2e642bb8569004651446338b390fe6013c5de82252266005c01d80330ca614e429d8819106a2d4c21a8c3308b2117461f81b9242e23dc098826501aa056c5e34c678046194c29c853b01b60a2489087d10fb220d43d3843d0016023a3f9c0230ca615dc29a803318ce1f443f982a700351fce32985390a7603bc07f843d17fe20fc41c87f3104607ec16e8b5304ca09cc1988c33233e2f42633c5390a76206441a8b53087a30cc07780790035312e1df8c47173215b42bb85690a7214dc7fd849d16d20eb4499802d002e2ef4229822508b211bc0fc8c3f0fb21c5442c850a971714e429d84610ca6464c903843496a714f429c85e3079108d611a9124906f01a41e5441188220efc6254411a72a2e2c1e183b9195a319c2c785a50726003c01a83ad16a6127406d8c9b08224f3c419c459241110462c7853d0a6e20dc41984110c4a17449eec4b124114f660ce850ca79f14e429d80f3086d4eee1e593b39032214a9cac3c3077e32b48648c4a85b7197416d43cf8bc60f3a9acc58b27b149ee690927b09354d2628b9292a62b1aac3b3434781060d1a879c417018a43cc957c04f255d17262e485c30ae9426e00993ce9e07426c10e40958f0e025476345b78b6e3c0a957c5b107554aae02f805d11854a461a092aa85a7185c87982d305654a3e2b7856b0bad3a8633482e48e0f162498a418982ee4a443e44095a6b2465c8be86170a7e1e1c97e87070ad6172c04a837125da42e4750826101920624906d43d21e53a862b4919705660ad4066821b063e2552729c0150192086c8794095a32e4bf43708ea1012a394c4aa84bd14fe434633b8a88a033406446e805f1185406602d805d126d394e38385cb0ad2465c97e861721a2193c80c82b5019a086c18f920d2692394a906c293236b400c5105019a1a23a848be853f0552079403f9018a1a33a848be86170a7e43cc15980c9203343445454e55851e02aa383d1970dc21e1c38385710bae48ec97e89549ca7243402d895c92ab253c02d88fe8f47255402d89048ccf19ac33387668e0f14fc8be8ea12526185c8cb91b50dc24d8c87980c921a2104c9cf809505321e1c383876718f6175c10f831d0d6e) (q (ReplayFast.packedGroup 6 0x476e1ad91daa78b183c9e251a7a762469aa74c41b084a539e06383fca9cb0a5ca71c29306c2098a944c029251153860ee8766a9bf00c42c593db191153762c5948aa9b720849fb508fa11e21f2a6cc53b0a7210f2111c6b90445478e2c591e2a9af1e0c1c254d58c4a0f7c2114d618ede35821c0c78307010d662c581f6808b167c02241d586b207523e1c35b0f85534e147913ea9a30c7ca6594cf86720dfa589c3631625533617f821aa9970c7c0a594a1061153261b7917ca98f1dcc2a454c586e2469aa61c61712da21a2a60c77d06ca0e12a5fcd4701b23e0a86fc1d9038509be13790df1d0d09be13782871e390fd630a83f4a97b1b5499650a387763ffa759c0d121c12c4e85183848b8715a42b885c3162529c6927924d03811fee0f78a710ff63acaa5dc78724d2527c1c354b98dea0ad2a5bc787296b0c7c1c354b38ece1394a5744e389c6063aa58d17d084952be3338454a95b514c1a19184a9570db414b54a9882e1922a53c0c7082e03a250dca1b138e0b0451f52058a0e07ac90254a58bde0d0413154a38a06281a1f0c2a707c152863aa8386a0eb41d44ad549ba5321c84a4d53838ad64e0aa4fd29106fa1d9aa4dd0e50565524e33184548d0b1a143448574a9230db41bf548f9c6e09f47dc5489a5324392a42c6b5065d51ae12f825b0bde0d3aa30c26d053617945e780070499513e0db947aa88320b42975435818e03041ec5413892e10e29e0c617034933a614b80770521093e19993c1049d236606282b6910f33a41c8463b910e18ea452c355114a09e466948a5914a38bc1428d049183504c46c805f1181504e02e805b1269486635a9218a81f13644d053cd87c630121c6c3db26da0e329e5c5ed09be0f6a9dcc3e3255d4db61a3921107ad4d862b8856d0ba14d7627081af0a554d262678346a6734f9c1f18393001e00449b683aaa513194c383526b87c60eaa91ec83f0871486e2c793a8a31f136422a517f82ee0d6c0d443a58c2a0e941fd45358f0614d254aca9522251a662b585730d3145a614d8c9ea27b119c88b510b89b236f2755c54324d53a5e2b8856d0bad393e24f86b690070dbc93447c38f9205dc554880307fe1f0c074808522d1386622c81332061345632980f3267125862c48d148177259c05d8960994f0d848be4ca38f0e0e02648c6fb22fd32161b791a698e715a42b8869889531e0c254449984b601ec24c4c5d84663a5a620c4db089d302ea478a7e97e726849f442db81f20b6a5ebc0f927960b6a5e3c0f927992eb675581e4970315f489e45d38ade15ac2e94b4b8ade15ac2e846ab8d560c22589d1cd0c8d024e013819b01252c2e2c293a322552c269ae87d8825f0064008812e96071b5490d4af18c1e393a413c7870bb11e4e2f2860087bb26b4570850715b9019e033878a87ab2eb429f854507ba1e4c1ea83c300191e4e20d8c848853150c2a28ae287bb504c1eacb09188247f41ee8c73161615042a283d507ae15ac88543dd87ba329c2c48b4b085208bc5f9442980d210a40148b0303ee2c243e88c410f162bc45c090c901b90f765a5802916062fcc11780d90f2631741dd800d0b1a0f7463980691612310404784290f421e2c5788b81006e209a1eec3dd17ae1e942c28ca28f271e4c585cb0918811e4e2c887929613150c2a283c1076a00345718c5c932316244c88ea89607328c13e8bf295e303cc0788c0b28363242577c0f308ca26ee329843a92db107404a841e90974ee40fb48438f0e191a37ad0b301a24aba322c1830a32070a292c36523550ede42588428747187c3b3406f87fe14ec3a081d30392073c29c853d0e8e1d2c037867307461bd41db8b05160612dc25a896d161214944dd9485061e4a4c32291810e5e2c2a292c53d076e0e8c29c86f50a762c1425a84af00de0ffc2924ae38b4a0e9a292c5250d290ede1db83ff25261bd21dbc6f500de14549a583b70dea145c28a94348317062c91e46f587461bd253bc36d24d10e8e29b83a3150923562c685d087471e241d147818f021dec34a46b187ea2c4c86e43a3874650ca254c32107050fce980802d01e2463a1d1c06f28d6120c29d83a315b251ac037848328d601bc25a8e1907090e8e1ff84a90ab60fcc25483a30a7214ec28b8ae28c8b044c53b932906aa0c3c8c043f387e61ae4a20461d831a1c141a74535865a0e0a254c3a327250fce1d19393074614ec1f98ae9074614ec260896287e70e8c03784592696056c26483b78daa0eda1d1c53907460fcca1484b515e10fce1d1942908b201bc9a583f3077e2f1a1f9c8d507fe156c35c83a3018e116403785390a6a0fcc25193710ece1c8c348858d0c8a2bba1dbc3c326c10e8e22c806f07fe0e8c25a855b0a2e1a521d1c61d07fe23541d184a907ea0f4c358853500de4dc422c806f269615d42c683b689531d6c2548b128747031c0ef853507fe1d9c94483a300de0ffca40858d0c8a2fa2944c4ad09ca0fd230ec8d503be01bc3b0861d0c320fcc256866326921b5494453498ec223540ef83f3095a01bc33186150c3218742a89289a81e0eda46ad433096a116403788d50d2929de284928914ed235646a83ff2691510622c94358d2a01baa07c5910ae92356037845926962352533c58d0d210edea3083bd076e30ba46ac45911aa299c03783c3265a4d861df8c42a267) (ReplayFast.packedGroup 6 0x48433d865105ce13e206ec143091a043c1cf87350856037459d4143822e0c3ca93400d822e0c3c0d083d503c20034087816f181e2e6c3e281e2801b2d5c0a1800d085243245b341438b66043c06e839f1651045e08b8b3503ba2e6ca94800d02860eec5cf41dd822e07740f1c00d08521d920eec3890f89045e59a811703ba10cc1c481a107aa14fc2a183c1076a130c265800d08b2120c237815b085231a462c8b6f01e617f20eec6e10855045e08b8b3503420f540ee81e301ba108459d8431091e0dca0f1c6e12a5210cc5b541dd822e06841ea853f0a82077422c8483090211bc59d8c49189a45ac61e9121180203cc3eb8d4b1106196a0eec10f03420f5429f81dd0a8214a42958371037d047e40c87a710f618aa08bc1e303420f545a68b35023e003408b83c11871045e59a864d023e003408b859503420f545a6853f0a8615141cf941f08421f142bf940907821f443ec87db106a13140d083d508b2120c2378c4d187a3004079843b0f9a0f1c3cb439f83420e7c1ea4545801a045c59a853f0a8a056c0b6941f0f8a08dca0487d90f3e018406a841c823f06841ea8b4d0852047c5b3cb9b0ecb0ed45cf411f8dc210cc0d083d5169a14fc2a1876516d630242618be302b61164241846f045e45ac08f8c3c8ecb1b84219842903420f5429f8543076a30242618b6f02b611bc62c8be5045e489a219c1a108660f52326cc6103420f545a68c350782003421483b518a1078e1ff87650eb214fc2a281e316ce193484f4b6787fe06841ea8b4d08520efc8e88c3083c70ffc0f142dd8cba0b7259ac1e1166a043c0b781a107aa14fc2a184c5090654c259acb67166a10a48648c1b076a306259ac1a107aa003406e8b35169a0f0460c553183420f543ac853f0a861d8c26584810dc6306421483b51835549e0f0816f0a7e150ca9384c4aa5f15c434b552d8dc24d8aa95c481110d54a60d083d5090214fc2a186e10985549e0d0848307a9549635c832eaa470064130448d834212341ea47b9801e1ee2a90c1bb00d531a662683b518d11cd60d083d509061cd2303c819106a181aa62c0230466264239ec73d0a0e5492a0fc02500422daa3c9c2730f254b5613e822f23c1491e2d385d4a3a30ee41da8c38a36700a43834c098a7e150c37084ca93770f3c00589ba976316245d84af3804626422fed109005e17f2407d4dd0b161d7e9238e928e6b1b548e844f98ca2194c32a91b31811068629f8a852a422bcc27c85410342203c96a92e900be27fa0d0c4f909ee1d7c3ac81dd06e21cd40e1848b034113ee48f84fb122d2bcea0f84f98a822bcca9084f9298a14fc2a184c315e72bcca9052d5a5aa2bfa579c4f703ba04a40e183712a4527fe50384fb13fd13e6a93850309f22bcaa93cae109f62b6a407c80f12c913f627e89b92a4b13ec4d844fd89fa141c57955238a7e1504213c4271515548629f854127d5045e01f8041022d506e39e8aaea76f003c9db4c018ca6195461e941b1801449e1c8838f001e449aa8fc7870ccd093e32a85810e2e1794340889121b21fc4127544f81fe513a68ac1611a295476079846308711e562c384670e2a1e548c9551b88e248223ccc58d0dae1e62a8cd141135d109e2138a848e7b1cf44d155178f0e43d2a8ac6e119e12fe690c83ae809b01345fc5513a4be0702a88c0830be2097aa87c0d1111d5436067801aaa17025c04e90bea55314740c192a88147028c04d90c4961309ec06c8023161247daa84c4a329c1541e37c8732a13b1d643ab81e5213a052c85f8c6f043903de03a80f6a9df1d843ab86e2a63315d437b85d08b5316a498c50afa9de42baa82c7150ab9402e1498ed29a3f09ec13e8d1ea00f447c2ae900b0e2a401aa77c27b04fa35329dec0f10caa4ef2a6fc6e1201d1dbe0f5876e9ac307ac6b0535988b6537a206c6a108192a6e37c8a9a9df300c49ac4b1b8b1a2c6a378c6f10dcd11062208ef886b300c41ac4c418cd631021d2c0cf074925860148960a27b161c89e4b818b162e02a2bc787226d511618f92e0846b15fc11a5439890e4d2a950c41324b540ae03b94ee96ef01bc5bb4beb80de2faa61bc06f186d321e0378c86990701bc6414c0780de301a5e9c06f17a52e960378ba4968701bc5a14c8b80de322a635c06f18d531fe0378c7e98a701bc6294ab9804e2ae2457c1eb20551dbe3b788ae87ef0fdca2b46e78bd61b9a0cbc76f032d235e13288d69df315c4a224eb58a763be2304c6091d693a9e14794388b5708cc75342038b56080a115cc5d1be208ac70e5145a09e389a613c5830bf11fe606390dc8ea34a8496642f588e61a5a14fc76f0ea1075e0378c2682f71a8409f837b0a7205ec0eb91450ff20a7c17a52a98252070a31dc63b2551540e79383331db552863708240a2db45b47264307a9420c1aa80c32d0d2953fe07680eb018648e2a7ec49d126553ee1a7834b0bde196299dc0c7267525ae4b5895a8d971b2c3698766a9f306e4a7bc079246d0f1613683c48afb162c2be8e2ca9eb3db47ba8d872322389aa79d06d0cba3e927e5c3b507763f2aa62c32d298953c63bf8ec6a92f183ca4b54ef851e4a429e2c4c1084931761128c5c87070d8c1c150098b7640228fac53d278916fe25386b6881b16fc188840c8eeb182c3ba454da3ea1532a76c77d070d53ae3c284190c95)))) (q (q (ReplayFast.packedGroup 6 0x243e1bf8385047e1e0c2ec426d9dda09a41368cd328ae243c1344eed84f239141408e7884db09a4a2b892104f23bb47d982811c8a0efc1364eed84f23bb27d9c5a71cf20efc1dc8e592402399401a83950ba212c44994eeda8da0a0498a8e4a9a27076c0e146e38eb61d4c37142d585aa0efc1e18e5699a7455c13441b3836606824bcc279273a45b2490c27919a5243e94c930c91cb07f44728921048e081c18791e9121d0f5648e89130cee247a13cc26904ca3f341ea80c504f2477415b806301225284a4c427987aa3f3413e827904ce3bb413d8d1304d24c4c062858b25be0ed41df8fd51fc243cc02794fd240610847f48fb31b5203cc0b0846326490f567e6827d04f2099c776827b1a2609a413283d526264a641da8fd50b4a0eaca288675001e25e421490ec87ab0aa496f93130b4e01dc2c583b51faa53f4a288fe907aa36a423180f3015606443894fcd84fa09e413d8d1304d209947f98fcd24ba031415b806325853f3613c827d1fe6099c776827b1a2601dc134826505520f047e6803523fe02b42b4856b07762e347ea94510851497613e827904ce3bb47f9827b1a260994a4f925ca96705640d054af87823f4aa0fc4af08494c368be909e9c0f00d40544269a4d209a2136d1fd1c7d09a6a0f930d06fe0994669826d04d20a04a578e1684db4c34669941f06fe0994726826d1c0e52bea3786590ade15ac2f783710ba1527e01a92d8a8e7150c2ba541fa61a0994669941f04d20a0470b86590ad647fc666546d9d160f0c73c541fa61a334c1328e4b1c9a09b470386590ad647fc1e08e3ea80b08742a0818125794e961218a02a73b09a41408e16a6f700844d55371894a0ea298cc3c11c954c561e18e44a62747f47e6530da61a09ec13e826704f20dfc1328eed1a2651bc32c856f0ad617bc1b892690ba14c3613e826704f20994a368eed1fe619642b592c3a3fe4972960d35f04854aee17b935ea28f128c49950f9873e0872856c2a701513da607f801a8e371c5438d8f449d23240c461811311a129265248ce30af23382524c57f0b0a35224a0ca8921f225024b5ce31215a3e22428c85126011ebe7c08f691a0a1ebc7bd495792d23a447b94775833a1cf68a387d88c774a74544863b125a1cf41898a6c8c7718ec1898a4914d2265c15e87748c7725044b5895d12ae0af4305863aa4ab337c9608e2aa41b062c27842859c4e33f41428f3aa3a34b5c8dcd00f0bb146c6a4084eca2bf1d543b0864aa28f009c3d987a724a945162f1939ca1df063c0d050eb82060562874c293067e0a5a871c27d04da384a757ceaf1ebd423e7158edd04e63e027e2c6e10bb24bf42654cd19a1e3342781c58922493a86086835105c93a4e2c2800299a3334479a487f90b221fa705d12f2a0936ee2c285891bd910de40c8835079e002c21b4d4b82060682676c0291f8931f62f1947298f71a8445c4c7796fa1762634d37b00ce1e82630c9fd2289313621582e684e331346308d2504e23c02630c273051233b2274c4e929c13166a4084f29377160438a908f2a0921b637c818e8f5f03cc0ce80270c0e1ebc08e45678b02178c268865310da159c411883b137531463c38432989b335c73282771c15312630a9498987b19248fe80ec9873404c76f4c35882e43d20a7c14f021922e60ff831121dd147628e88b881cf4bc40734143818a050c0724c318efe173c7634c1b8b4a514260cc0c503412b561e9870115aa0ff2607c339218130260ee804d17f930062c58e9297cb012c02381a097c7076c8af90a70c320fea5edc479274d2f0e329951c975b009c0ce9106973f0d140d04b9ba14252e48594b6f803204d25b5c4f9035606825b3cb6716d637842338dae96d7116c22e8db696cf2f0c6f34b578c2e403c0628b570b2a210a5abd21d201e49a430b8787067e01fc38182611d8e1b3c9474b4d85fe0bf43818b3b80fe068259ace31046e3e1a1ebc3d907ae17b42784b2985561d0a4c3c3c11ea522de68187e9878233ea3e2c7610b5a1fe41d547978d221e5c32f86610c82190c0ee4797a5861a423b3c58503e90036006951e809b003402645a9801a16a23b2c00d26311b2e00686ca8ec700347504759801a4e921f0c00d07c11cee00694b28e6b0034a574703801a527a37bc00d29751b760068bac8cd3003487445b5801a16d224cc00d09310e8e00683a28ccf003463b465b801a4c32326c00d0fd11656006920c854f00341534545801a199a2a1c00d26e10cde00683368a830034781453f801a4c5227cc00d18f912360068bda8867003463d4431801a36ea215c00d0cd110a600692ba884300348a34105801a04121eac00d116d0f1e00686f6873f00348d84373801a1cea1b8c00d0db90796006870283c7003487541e1801a438a0eec00d0ecd068600681e48287003404e8097217e028406281e52576497c1048986822f00340d593a4811f003402683aa800b002c002808e81bb1994a02400d801a045c18781a107aa07843ac853f0a861d8c011823301ba050c22c8485090211bc0b784cb0d721b8c2148c690b120774989414381ba045c006823300460c3c3ac853f0a861d8c26184c50d721b8c0ad91b908524324634858903f21f5c44187fd06320bb40a141dd9802194c1da8c58828700342c48117061e46e40d083d50a7e1504294852b0e12) (ReplayFast.packedGroup 6 0x18c4738063058e236c16a92c727422eec076831d12d9236e03188e705aa018c46d82c791f20b1c78d496da32e106a473c98f2861236e07292c704ca090c253900285ab018c47382d51a2e236a16ac8e700c609a413282d506c6025c04e81b1037a096c86185ff17764a4c20089fc85ab239c68b806316c2239c68b82652132018c16a92bd22a20244134837d1ac225b216ac2d501d600d49784b6196c223e26b0c27904320bf40ee82a70bfe0d0c43694ac9a2f0c7412348e780c609a413288e7006a345c46d80a5048615042b491fe9a2f239c01a806304d209948ff94170ad215ac32c854f20262acc66bc4a50bfd270627e89c0956f13f452d4ab3809a0eb2069c01901a5239e03188e7259242cc4b6ccf111f1243e5f2821491f3275415e89ee85ab4b24031826505aa404c133856f0cb22aca473c06304864d7c964483188861cb62ff82a7031d09ee13d88f88c9b0e7c2a0461f8e4e1cb22ffc0e30341129e346856f0a8108462bf883080c7018c908821105660ac430f86750a9d084603192de82e7011c10d406384d209940318b7d012205cca68831f288a052c10883870c9a507a0b9c17304ca018c5be80911086129c46b8269205601dc132806316fa024425380c519ae0adc2ff877d21c517fe253826500c62df404880c5056e42ec134807719ae0dd47e4825880c709942ff91510122210c031913f094e235a471d29901a22d322ffc06302e744fc25385ff02e5233668b83c1156d17fe89f84a70f063b1c1348265050642ec94c93f9285e12d4164c04d075105ce1328091228d018e253826906aa0994042902b00c605cc8a8809110860844164949f1f964b2494c80d1126625b45a686b502ae2d840ee88e30efa068447381710362358446642c984d240ac0319151094e05cc13280911086084403b8b1f121e4a6467882c91c0e17fa487c06304ca09a4815915101220844421807702e62c7c25382a904262d345b082c9252a00d448790eca52b0994134915101220aa45a68843042217fc964929512660ce4889496d969a465a0b9c06300ee129c1348265018a454404882b704222d341099197070e1df40b9896d06e905ce04e890e80c7129c0318173055a451e42188d69f97108c964878911c917fe1348bcb05aa239413e837d0f12451c84f8161291d05ce2ff826500c601dc0b9406384d209942ff93f9205603148ab82b70ec21d5c0318c091f953f2601a92c88bff0aa4134902b094e09947e485ff0f06438e95e8d1c8bff099413484a705523f2485d832f070e1df41ba833f034217fc2b48fcba3fe4b227e4c36303622e340d0856f0bfd0a0e141916e99af06c404e8fc892db0ce47e5428385060eec990827d19ad0a0e13d828327ea45ba49cd09928f522fe94c896c859322fc164893893ef260c55489f69a3b0e7c10d48e391c60b245084d179a2e0eec68e5027a1c611ac234902704fa396a871d0e324bb497484554cd88d22d9aa5dcb6708da471a37fc6ff0ae9189e7558626a973141c4cc54af94da0c4c4ae54a18ae609827ffd407092a127c2654ffd87820eec7fe900508ba3ffa253ce71094d4b36544895d259a29b28b6c553095e45b2a4cd4592441520e91d8259283f1df41ba51e98ade49828a3cde9078236d26a7c545199b0414229472d8e5a07724b4c5450d6d23962d483aa8d5f1acc3578574894f129c123425984b20cfc85f81a0894f090c194832b228e087c6a7916f094e45eca0883c312d2507c47244a78486353c13582a922de082c194832b228e087c9ce8ccd090e120425388e587762a248f485bb00b62392253c329273a09ac132832b012209a425784a7010601fc0d0945121c250be211909f12d1129e1be92910e061cc42538fd506e933366a78ccca70f1c940ee4d4f8486082c132832b0122434c1348c6f1a9e06c41b1938725bd146e24f84a703420cfc1ba818f233e146c27654118d2a3f84857539d9d2204cc30d51e9a3d2230a9c3c2a90e062e340d085730b7d353e132914701552d765ae8d4ea63303441548423213e27f298ad09b0152056415353138bda0772986c4bd08494b0e43b89329a3f347ca08514784d2099412182470416081c10492df05564ba489f837d00ee40ac0ee92c3285e09a481581dd228e4b2296fd211255e153a704c443021933368b783c11a3e382466652c98b6e09f47d952c3818a0d8c8ae8b8d24c315cc35b46978d2a1a5c1b2856b1719186e30d8cb30506358a92ec46d08d6407a338c1050ce1480600c8158a3d30b244ad516d8342132436e815921e7041424a5075894e132a7f0cfe112060b2454e4fe1a1a22ac4164890c9fab0cfc0d04fd3894e0562480c90110d53a4674882c920e93f3e36886df03b93f3601f92c89f97444c2654fc9a17e306239bd23f0e6d25ce4b9811c9f674e1ca414bb788862eda776ceed1fa60ee47ef4eed878638fa72cc169034139067e594af1f9138fe1dd8fce99a74abc5e54979a9de4c1213cc5af299909b60d090c30a8109a69348269296209b2134c269018a09e493082b692433bb473291fd076a396213cd26904f1243e10d925f0503430c0d04279924209a4062897900ee09e41328281121e392c98c83bb1c7e390401a8cd28503248413480c512f201dc13c82650502243c776ce8b199a0eec01a8e6519a702b4499804f22b9)) (q (ReplayFast.packedGroup 6 0x115a367c95300b6240a0bdc787290213c40ee87eb1c9d03de03182650b9e02443c391fd260e09a407b81bd036e06c48bd8363201e09b4995830f063a132c5ae84cd1ffe12540ee84a1087e1b940d080b1017605ec15d92ea82f72a2447a88c3121a23ec48388fd02be1dac0bd46a582da09020f2cd61048103de13280ab017703dc89f80f70176018c134826525ae039436780c104d61b0c38140bb80c6079405d85d883cb079405d826516ad07960f2806301ee02ec134826501da19048e88371118a09aa0f2c26501ee02ec031928f275609aa07bc063017607945be80f70bb10ae685f85fe81ef02ec1328b5701ee07941328b7d012209a443480e30b6a06c413281e516fa024405d806301ee53ac9478659063e468c35282b913d91a9611786a4857309a405d80f703ca09945be809129d621a41ff806323fa038c15c836521320df404283550b6a05c40ec872d0df23144a708b03238a13dc1a1d04313010ae618f8b7d00c63a5c132909905ce4a3c32c91a304d20dd416a834313da14bc15c8ab70ded0d0e18f8b7d00c63a5c132909905ce09a41ba82d50a5e02441be826d010a13f437b85b5282e00cc5ae902706851bde11782271bf90d0e5be80631d2e0994048831f04d20df41aa85b502e20d0c62894e10d6e410c259898483cb079407b826500c602ec13486e1012231bc0628091065e0adc91082ff0e05079607b80630dc20792362c07728de1c0a0f2c0bb03ca176403146ad88664532349cd69297624ba31dd1cf25dd079607b80630dc2079407b80bb04d218ec04b81b1013a49e42ff463b83ca02ec0318e970832099426580e301ee09a495e922b065e055c90c851ba8fa06820f2c0f704ca018c43486e1012103de03191d10177018c13292e901ee44fc05d930701ca2d2c70340bb84ca03dc89f8269274202ec1b18499200502ee0f280f700c6039406192c727422eec05d85cb234a450c13d41e5a5d203dc89f80bb00c609945a5826b04be1a34008875881ef02ec031826904ca00cc0db81e50652090431d851b02d203dc2ff463b86520314a4194988a3703ac94192f11ac203fca6541e584d202ec0db8265127102ee05d81e5065249120f2c0bb25d2018c0f28b4b04ca44fc9d5900283cb02ec13292e9012209a480794a7061e44fc07693a101ca0ffc20c80c104d6186c37b84990d3a0d8c0f2815f00c616cc54493d71509079603185b304cd02ee13292e9043e018c13480bb02b64c1c194923b24a25114921816f237653b45bc814d23fa130c22c82410b4e42746b089330ba20044a4c857706ea0ce454394750dfe248499280f11f320ed47ca40bb80c6079497480bb04ca024411f88d904ff09fc54343098b0e162c7708e8e857b1634392865a84db16342a1869283cb0994974809104d207940de92fd013a06c404b88690996080686285fe83cb0994974809129d6018c97484cd04d202ec1be8265012207941ba823f11b24cac99d830f0b6621a45ae83ff213248fc0ee869d20ea17fc3968171153619cc100826795122544494893b12b1080603185b302be05745448a4d0d8a228c43390bd28762a4a0f2c06301764cec13292e9012209a426584cd031b172c2e2831d06fa21a40719099189a146c0f282d50eb61ab205dc26525d202440318269201e0e1c3a980bb29322364105818d06c62e340cbc56b03c5063603180bb21a60994974809111b2455c8fe83ff04d2403c104820b03fa526406283870ea61da48cb94ed010a16cc1aa8375067e068484c815903c61284266858d092a13dc544818d032e256449482011295065e4538a6914da29aca1d85f525a50636544929d129e018c2d9826906aa229ca578a69132e17d4902874510c902ee8cb900f00c609a413282410b4e063404b81b106c60274995826d12ea038c06380bb13f906361c38769232e53b4807808504ca06349958975032d063613480630482169c1c387530ed2465ca76900f04ca4ba404882bd07fe078c5a584cb0ada1964133818d02ae444ca3e85fe831b018c2d9826906aa35840c6863a857b09a41c38755232e018c941948d17763584184833904ce2d744fe81610175065e0cb8927057a25144a4894303d6141c2fa92309d5701e41fe4927832e0af44934e078d1a09aa702c169050535862d385409a4b17fc68fc03301ed345e0b0922699ab2d2c32c497b8cb231824bac26702c22d7237fcdb5076a37020f2c1dd03ca1bfa28dd02b00ee146c0ee495fa8fe09f4a0646ada2c217cc35647058eb61c1213dcd1f076a09ec68f83b519aa09f469249479faa1262498c10508ad23e604b915c832f24c44af894712ea065c4bd48c58bde23e2382c5f30d5d153e86281a085ab1c1491942c78ef2191a133c2c71dd6099c71e42c784fa3812141c2a70159018e163864905aa018c68b877f0c8e1844141854f118a2ff2141c063058e1924132946f0d860a0c00a8bfc9a2f0b1c132809110852316132800f002a097c4624b61896204ca4c7c01524011fae3c3800d1d561faa4b6d113126523e61a0825c91cf151422948db82da070216ac2d527420b1c031826904ca09ac373884285ab0b1c324826905aa06c403182650f0e210c1b187610eba072c604854e85ab0b1c031826904ca210c16a93a10dce3b4a16ac265058e210c324806328de4af45fe854e858f) (q (ReplayFast.packedGroup 6 0x21d41494051a18a12740284503820a1cd21eec3dd0a0614144dc4979a94a0a4a0e3cb19038d1a4e3498a3890df29dc0644685a47e07722e1c77910dd0f1e2e7877925f2170c4bc83c70d092a4e91a91a48c4f189c0ee4a6b8efe170a437c86f23851dbe1ad876e93fb067c38949d593aa38741138df293cf185c74f49d5845e317219ec33d05c925d604b809d003503260648a2092bf136c29449518a864cb24a4c6f903b9251626586b51b61250e0b7950b155525061cf82169277486485993e8925f16a4559492d892e5072493c18b09dd248672482371fd90a96861801b0342041c18640bd817a0a92483d03113d123ee7df82371c71235e46b8f7e91cb260c28289fa91c72f7471d48dd8a861a4246bc3bb1eb523160178cb284fb13cc27a846f08a50326064827c918700cc27c48a580463422451c46924b91fae139828919dd1d162b485710d211bfe81b83b907864112373c0211a291b96006904e855f003415745fd8bde097215cc5ef03b9032615c915105721dfc20b800d04ca03243728ec70c8e184ca378ed70fca17f41dd8eae8dcb537c15c45fd8bfa2ff2367d1a50bfb50ac04740c9a00603242fe461b8b220e4a2fec2b90efe09940c693a11d8e1b9c32340c981920ae43bf85c304ca063430d85fc8d8b27ac4f089d513da525c4f3464f99c209dc70a461ba522394c46245fd8c8219a22dfc04d26e20682220c21727fe085215dcf4107823ce215cc419082e032400682650576038c2df92490bfa1f9490e878710860e1c15c831f099613340ab85ff282e003c88d844111390ae600687e501c6099419782b90b6a4af4a0b88e5006a0ada2fec5bf25f20aec064826516ae1e1c93486c5070d16fe15d84190192003413286431d2e16fc3f2921d070e17f418f84cb02ae1ad42ff947d282e0c34007922a8bfb190c0648417057616fc1c3800d0fca099419782b9257a469415d85bf23fa0ada2dfc0c9251e09945ab8658855f0abc7a942b9812e02740d882b885bf168c35b42bb8192400c15d85eb251e210a15dd003019209945ab93aa850b0efc71042699c460ed471040c9819249a2100c00d0509063600688a51c3e33e41448f4281934ba4983818d0c92063412182690832091c064921d04ca132c10092bd0f0e210c18e875d21f1080604b81b1013a08020c6c18d04fb1e1ca469283091a30f4852800d186a239476f418da01e171413480c904ca105c20c864123fa190c26584cd057609b40c681bd036e09f20c6c18d06e90aee132917b257a0eac15bc00d1d5e34dc1da82af801a3ada13ec1b1092a12842ff426ba5e20392134c0c9200509660178d50819303248ee8617201e08fc42140c984ca403c18e80c928de1964362932b10d215bc2b9833f0b7e17fa064c2650192210c9d086f08193403c187878704ca23142d9916501da4e84a7581dd07fe126434e83630191044627e941a81932a244cc86a3150902462c2911c80c7168c2d383a32056440a006c063001a04440488c768177077c32782b6812309a4064811116fa018c006826501221e1c325928f070e096404a80bb24ad09662da91ef02f701fc9f0411180c6044437092d70223003403185d9022209ac132809102f6003405d826928ae0254807832f11c610720bdc0bb001a509c02d805f11b9044603181110dc24b5c088c063001a1764064811101764844a61411184d204441328091019231bc00680bb0e06235c04a94850995044600680bb201e235a064c0bb02210036974825924a209643c4806302f609a4132827d04d602448cb823f056e032494884330e06434c00680bb1696196c130856d06c61adc257939c84fb09643c4806302f609a41328091232e08fc159902b086631bc38190d30176003458f8b4b0cb62e342b6858d06c60d9435b84af1d223f84157425982f6003405d806304b208fc94c827d285d09fe19c82e50ae62e3213ec26504d202ec0bd809100c6096411f82b7019a0acc94c800d16964694211909f1d4e00d44af425984fe48ec3be827d04d605ec12082a900c6169c00680bb04d209945a5942f0ba2163c15d8259282204ac01c42bb8552467c13090e100fe4b0a13fc27d001a02ec687817b21a6517a13ec0bb048209a4132827d06c602aa13ec265012205ec00680bb00c62d2c98c8b8d056909ee8dd92e11ac105ee006827e81ef11b42fe400d801a018c05d9457201e08fc45f400da60e003413280630b9e024413480f704d623140bd878510ba0d8c0ee825b0932005400c8fd282f709a4132826b118a02443c3836303ba41d424c40f781ee099403185cf01221e143258413001a09ac13488c50b96171442e81dd04d609940bd83a70d6e09ec2b982df072505ee25784a3071e09ea07bc265001a09aca888269118a018c2e780910b96171426684cb08b203dc3c381dd20ea128c24f827b0902122424391b1238a186c84890af093224b4198833924aa45c413e8fa881ef018c2e784cb001a1334134826504d6231404880bb0b66016c07b830f0f0e192c0ee83ff0d3a128c13d84890c36057c54493d7121103de1348265001a09ac46280630b9e024468780f70f0e48b207bc0bb28b60aec4a0400d84ca018c2e780910b96171405d82690f0e4c1c8fe80f710ba4dbc0559365213606c48bd836304da4cac5ae902702f61b3c2578495001a) (ReplayFast.packedGroup 6 0x6c40d047058ec21c1249bc56923d50c4654483111512278418989369327029ca4880a88583264c16089b496cf041c00d471f83c204d2170c71f16ce11ac1704d69949e0b0454e431592ba24a4554894c86230c541884d4b86de0a5a0c3c18709dd32666c0845b1b11281664c8573231d140e2748502940742a4083c1071a950e6e5408a7d07363d722dec5bd140616ec5024d1592fe27ba687c5e907b534261b090ee979b400c19c818c956f510c5e68ab692931df44a44cf9aa220d849bb45e98bd24c4a677ca0308162802670c4d908a12b5656a802f005632d263bc9e5149a0b045434c698ade539262ed467150d286e0068a1a989b1e0c976494b91ca0ba2188c31112952d5e0188b56979b510c5e68469211130f6a4d8b1896271874a608b130a5d30d69e581dc96172c2c1c342eb868a4e2c1754b7989ce12525aed211233e3aca462c02b11892d5e014802d19752c661a3861d26ed2c2e3aa8db095ab33ec0138d80956f4094235901c914338c466788a11c3525ae857896a940f003484749f7801a3aba373c4650dcd26160068ed692ff51d4510427f851e09fa253c2a9094d1e4e2c2879283a3100c0e847e5801a1f92146c00d05190b3600682cc85af003416b42d1801a0b42167c00d059d0cf6336833c91df07ac89146198c322b5245ec00d1df122ee26c84770ad60f6c00c856d08a921a62d781dc90630dec8fa47598ee24b4a390c00d11dd1a761448b0a83130d6c0c4463b88e64d0a2fdc0f11c35138e0068a20883338847a9828919f5099e0068d511b1e0a2465a415389c62802064c0c91752054c20c864902a6099c370919684cf054c99b841929d6168461e869d02a610642fd94eb266e52342d0915f23f20c3413345fb82a61064a758c3d0b424cdc34e815325fa0324a759165014210640758611286a429494180c32472042c27a8531097a1e1461a915f0b424cdc8fc8267291a2a4c08584ad0b660c2c1878a89129e2a2c53e93971501099e133919682a717ec3ac94b702a649a2282c6410c8653820a9c0c90a0a0a3c90e80a102a620c43ac83610c761c84324463b81920d843ac8505051e487404c809f0142054c41890c30c7615a4390815310621d648af8f128e43132c0ab92192166110c6ff872c8a0b1c840648297227e210c1b08504909b009c63447218eb252dc390463b8c76175a390c0ed0eb203241498153106244fc8b28643052e132c35a921903ba48ac00a94a48bf745443ac42638526239413141538eb245440a94343a77e17ea0a9c759296e054a170c45f299a406a0a9d33b02a50a961178e3682a7403c0a98759019222ec04c809f218620c417082a50bfd0b860648787070a0d84860815317521e6445d80a1013e2d643ac8099214a03ac4348c5101864bc4308872105c251042c788bc854b3a5ca3e926882a722ec3ac82f705f6032404c809f0c92038c1528153218617fc083817107fe4924050808510621e1c1c28843066e0d541b08cf1216221340c784ed09ee0d0c4f648bb9176403a472c29306720a5a45dc75905f60bdc8ee8787070a03b445d864116ae077245dc0c90eb21e1c1c283612182191c30992c7011e40fa45cc66f12364302426c49d0216054c91c48318eb20c7480744438996110c9f4482da3fa091a3acc267201d1a4e1b482628b871a8442644e393ee281a1e2c03f0b3a0f12133c0c91752099c20c84e3187a511c37085c5202653ac9e08ede89c7099c20c93370c9216cc370832f096e2a244f28a4d14be2a0454586a10ed622e2133c2671509105e91f85c284cf03245d4826724d10f7616f81dc84cf0f742a380c904ce028404c809f051e48743498787260e0d8461a84cd0996105c2e2823f23fa20b407186410eb209b427188310bfe200427e48318a8e5132416d1fd0b8a21a434ec1a5187113f60c5801b0a5e43ca271d1a5093a023c2518017092a138ca7044178996032404f809901421924a5492f904864abc86284ad0b9a20c2133c3dd06520f7441680ed082e032414990e50c864594963823f23ba173c2d98547061e132c1b68b5703ba22ec34e84fd0a8e2a244268266905b0f7489f8843258e080c121469386560f760648ba924d21a4c5ae80c906aa4cec47280850142026404f828f217e48748d1882d07fe17fc0b88547130a0f7437b834287bb13f44bf83dc930b14cc297897f8966062c5718800905b1a4c06488e5051e48748d18b1926764a3c8a980a10a8e53fc8529441105a13f437b89e491cb1a4c58c928f0192039489f80c129c51bde37b8e9d044a38aa349c69324d20324147921d156e210a437c90f15551a4e5ae933b0d2612cc89f92c7121e151c67886c48d274cec58c85470192130c349838f0722493c89382930ada492497c8013258e21bc76090e51176115238fd1c7297640545b346938e3e1a4c472926887bb151c1ee48e581920a3c90e8e9f10851a4e3248b5d02d61c7c2ff81710a8e0324050853301c60ffc97c8b190986477467888e516f21274934808502da0d541479043130a25fca80869296f32004760810524711c7e97c92490c92151c58c84c32676039496380c110de14cc34a87871086302439088bb09fa302c38f4b5d865e2c663708b1896af032414980e50182529258fd1d50a5d2c663bf8ec70c8e2ade74f8aab99e22792282c0c92742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4a70ac1f91dfe38527c7c19d0a253e362de8985138909d60d0810704e936fe823903b1b7e46447314e4b924239247c68da522ee3fb21f9ce4b1f1e0fcc6d3417f82fe429c8f48d0e915f2a245458999150a1dac4574f11836e275a127cfdd20e641c47d1824f1e2115f62be8e210afe3d4293bd1c90e05499e84d8ac484fb14a435e8b71093a09f292ec0332159495e26d8fe087af0f5c277486b951224f4515886b143d27567b58f8309a23df2159c46708b63df20b9d1ef02e60aca44ec0db19f5034e17480d311391ace6a1823719bd0e8e35983a2854b275411c82a4a4972dbc1ec52458a0e247a8f6c2bf14993a7e36b91ec958b00cc09a46eb8dda1bac5624869842e3a7c8c2886889f713ec48c42f19512265c18a82f106b61dcc55752359eee11847c150339b4e08dc6a9491b9b4e392c8c88fe69113222448d485181e62142561c35b15853be681983bb20dd10660068418878b089c1e2448d891a4eda114c22928c138ee8728ef885d703f471d427580fe0baa127c275049d46861b191a0894f076c25342ad8bd60ab28b6c4bb22d91b3e2d286ce838f02840e34051801e014234bc28f0d2d0f1631783c4857b1cac15e456788ba159a5b5c03316d51e5e2c6879683ab00340ea523388ea42da918ccc51a8e119469d522d825a049400d4947928e51ea90ed0ed0c3a2d72044c08914414806a449510855b0ab434650b5970a42d40a58428a3eb540c79d51039cea41cc699928920cd094e1299102a153041c1714e5789a2245a19ece5708d611746e84047a1763acc023433b867a0cec3264d839b1a0eec6c1504d9cae419c2328dd2a02f413473a8f1120e6166c6e94e5b9eee362c2328f829caf3764836845f20e52e067ab83bb1ee126fe43a83fc937b11ac85449a9a02e2e0472d857b1cad26564ca89a9137e2bc44de45038942127c28151eba3ba361c7b684631e95477e71591e31e9d47767a591e31c4d3d868ef8f60a3b32eec16451d58ef6156a2e1c5bb0b85471e0aa84caa387008c030519d911e4d7a777c6a11ddd463e233880ea15f35445c98d80911f484485740cd911e033406883a8a31349dc7bf50afa15e4abc2b49462a2cb12bc94f515d865a0ca42ec514daa320b928a3c0e3257d2f8e5f181c2a2670d1c1fe4bf98f722e145fc5123863a15041214997932e24a443589a2a207082400d4549a206362a19ac65519e90c5652e894d10d629e2178c2f113460d6c55742f19512152418a886310be0ccc3fb87ff05e24b3419a89969217242c47f511d863a4b0218ac549062a217c43587ff14da265c3e48a5ca237154c170510381b23312879cf4d1eaa11747a74c358aaa30d2877d29911b2107a876d211068e3aca6fbd27108be4a9a0dfd2c71bee06fa851d0a3203940de822903696cf0aa4104825316cd13f627e85fea1d751ec4eb80fb01fa17fa871c24306464d7a870c1c1018e49fa85ec0d919c942de24e91bea15f4844957919d25660ac2854c4671b35081e1038242843308741928218a13b090c19285409bef0494096826a842b37dc10a508f9cee3a7671382371ee137de74e8df69fbf38ac11b8f7e9c7f38fc7ef4047a166085474f804707f941d630588728197032ca86504f804616240fd931117612e5e5cb8f949fff31047ff892f09ba199a822c1af03412dbe0088b6ea04b16249a281faa0371674425466da54642d433692b6a02f2e042c4857f204928562a291ac9427285450948899112405c22e90249237422480e846120f50d363aa901a86974ccc4d0834d069619ac48d503f830613ba81bc00f27f5409e545899906b629ba80dc75b0ec2189a80ac9a515620d6c53d486d8bda454a0dac1b50a651bee10b839f0df6085c10a890f073e005400b886ca01b08cc11e8e849b6742dc8ec8ddd08c236ca802d189200a0eec81243838706381a4fdca01294627ea7ffc1db125d3f8624f81dc8d5f0f4c3574fd5a5324e7a7e9c3eb011d27864f08b028e6f1de439b4fcba0660ed48064b3b80f62cea7e4c55d225e1d9a402c8050fa9251e009936687571a344a3418f854e499a0a8c151011e0eac00a818e9f7f0e9c1d4856f27c93ea623387151da53e6691f91308e77127c39d482b9056191a7cac3e703413d7605480152629237e4c1808911bd18364f889e313da18344c04f439e8a3d0c38a8f3e924b17a48a5415582aa24927adcf5b076a3d3a755c0731d553b4e7699192987b020c61e4925819e249215cc2b917193c6e2f293269e2701f41ed4ef9a56e4ccc9254eeb890a14ca5cfd0eb173d3b5e09281ab009a006a769d115184d1a1e343868f0ae93b1e15380a69d6f16149d181fa8be715142274257814e01e412b85f29d5f003c1d64e0b8b0a382c0fb4ea7a50a2b8a4ddc45d1375384699e81f686174abc18542e7820e0b9a20ec0c9083930162d28ab284ef384466e82771d01183630688ee8a07140c0d049d59c4e08cc798422b845608e44ea45ad886615d2185ca1d074e30142d6830a8d0707742d486b68cfb00540c78be483c30784940455f8d06157c33e4e9d835a2f92432c60b10c93a46062868c9ca7041c1744e4f92fe28b271dc485226538e62418532926314bc49884949c3f12142ad4e079c0e0eb270ac5892119381e8c285a8836b06d40d04df3a8464a4a0c5c18b09e927863928432936b) (ReplayFast.packedGroup 6 0xb8453f41d182460744941841504c603240f285d902da0e345d486bd0645098e0ed8123249e03920e8c1db019207942ec816d02464b1c927826303a2455c2a9832394fe16f455b41d1819207940ed92c704c612dc091924f02da4a0c2ac855306460b8454489e9153a2a645468d6903a10c8e0ed832284c70324a1f41e5a5d213e406280c103be076c1c6812301920ca40b791970986091c0f28b4b222603fc849826289f30e34072809f01320ca45b2812309f10ea65f9911283cb0794123438d96fa0e344578869024603242ec924f11c642644e3919729da14cc00690930d2a241a1c6c8af019217641c6928322ae22bc18f890f075223ee67889c487530e340b58869050600d41d4800d20410ea645780c90bb10e3606488af0bb221a4071816b063e0a9c1d4838d082a45f495e89c519e209e493b91f2871b0ea4434816b0bfe0a9c18f80c9115e048c95e85d9083627141c68cf0875321a406488af0bb2048c00688fb096e105492792bd07523bca47dc86902d617fc153831f019222bc0b68123257a0a0c01a85d9083623ec1c6d0bb008e09e41c684e71d8123ee261800d19e23bcc24e89e90b7a49ca457c86902460ca445780eb27be490a461c0331c0922be194886901c6048c46192511bdd19fe5448a2b145219fc4c4486990d213044e548699396465c06488690bb205b455580e5018a4b1ca22890e90d349444e5471da1a228ba15cc2b929c10d26394872329c10ae61a482b886130c248b54701a7da4402191c1050645193e027801a8c473f441dd8fec89c3502470a4441877641221f9d0410776421a040c08107b10d1680688fa86473334a4a88e684df15a4a97420d8df23ab203fc07f068a5284729414b869a12b2091c1230c9e025c04e812916ca09bc25f84b3019205ac19485d90882048c0a592a9065205ac32784bf097a028404b809d0192038c20d85ff0852497c18f83850eae08348768801228e085c2b790a6841b176485d8cf1191a3e320a5c0c9097e0ca42ec816b04de193c09184b3036217fc4344149a3920772091c0c9029212fc2ec812302920c7c09541498246052c32782a7064605bc84b820d0481048e091814906fd09ee1a290a8829312fc259864f0292026404f90bf04de032419485d9088212f432781490192106c07183ff097e0ca4137816d061e12cc04c8123013e42fc148827b09c2120c06485d9061e2ea449b83f32176085c1288a8911b61c7480a43f387fe0fca270c1a109c2011c1f944e1868e13845bc43f38bb233c42de8623151109ee137864f02da048c0648149052212f420d80e3097e0ca42ec84b30132027c85f826508b2056c720950f217609d467885d90b7a0fca0a4c14902da048c1bf414982460dfc0a4816b019212fc2ec826f097a12cc091917904f61106941886884f70c3c06485d907fe16f4544862319e24b6c85d85b71c820a1c7274149897e12f42598123065246ec22092430192090412380eb04f64d8420d82e72439048e38080c9097e048c2ec812b91c62792091c1490256193c147870129322ea425f84bd0246043c1aa824704823584a7f817107fe236c457491b83ea44e48e148db951652e4542412b829204ac702864e89e734dc7ad87151ec10526380864f02de051c0a492390e0212fc25e91bb02de490c259826f0192236c2ec80eb11c653b41c387530bb213cc68a8fb291b71c048dd84b304de032422094ed0fd72a1c4bf8a21001a34da380c4b304de1c0406487eb291a4a0c8ae8869a3b22f2a3f5cba90c9e0a3c06480e306c20df419484bd0b6a457420d921113ca33c4023894109d621a2380c70103be193c25981db23b2038c13780c922ba2f2a380c64f0e0201d42da479d804a0e2c3ce80608eb31c9449b4701896616d40b584bf0e0205ec378856f0ae61adc38147018652032425f85d90e02003c8f98cf11f191c06056864e8de7090c94c8cd48d47074453e44f3a8a24f342b88937163e13cc498464f897a272a311c9ed13021a8c4f5426f8c46193c04b809d025209bc5b246238de6193c13786230292051c91c46f38c9e09bc31184bd291a32bc06491ff0ad25144a2c91468c9f09bc9d08623891205ba138c64f077609c2220cc0512660912137c4410252121c0ad80c90de60284137950b097e12cc25e847123fa47fc2b4856b0ada188c06280c701c619d4346840118c253d473b891b0646090ca0282e48c4710a4729426f88821bcc0508129090e11640ad8481097a05ac23891fd23fe15ac380862303864aa439c8181084e2e34725826f1441188e04e81b1021a188a380c4410de647fc2b5816b097e12f424080a1061e121c06483ff01c610a45c689b525521ce43f28a43151228b451594c70b7625fc3ac46f38882120496388da888305b422046c58af23a2c2c08e8c8af315fc2bd85791d1d13b6979919f04c21c042764441888203b401a928322ae03ac238816b097e0324362821f0bb233c448792a525e11b1622084b301d6031c8ab84bd063e0ca4362444188e205ac25f84bd0966121c0ad80c915a6087c2ec831f19e236fc37982651752106c220825124220a3c2de90270fd51a8e34f86a29b7f4b1c89f890e95a70ca44f249cb8192331a48dd303139636fa379ccaf006a03248ff80e30ad202b420d92bd0de64ac23f5c91b1fe9193e569864f0fd6)) (q (ReplayFast.packedGroup 6 0x94e0d1803b25d2490413a41a3849600ec12182f722ae068a125c31d049600ec129825484eb5234023917d070a455c0758755223a2edc9784255a5d2090c0fe948d25060c3c02380c922fa455c5dd88db223a53ec20082f11c7d094e125803b25d24a0c121917d22ae2f9488e890684970c7401d824b22ae4474a468283006a2f2a125c03b25d2090ca4692832482011c1be836122ae03ac8918be521f24bc48c2810d088e112c264420f87860ee4823418ba0ee0eec81c4187867a41320b8c3bb1ead041623b83948103449c257940a80ff0be403f81a080770c3c023824325d20c7401d911d009e031489f817122f20e143a987572442020408290a904f6335c5cf4105809e0e143ab8c6f020a45e42d893f1018a07f41ff804710d60034a7e84cd019a125447c82bb09ee061a082c0c5006a02b447c80cc810344fc042804f0b624fc406281fd07fe011c12892752472027c082935103164fac5448315132e05dc178808082e300ec121911d227e0df440085b128a20334a4e95090bfd00ee18e92e9048607f401d817101ca07d625390030095068e1be833a8097012c544417180760c74974824302e245f410781a302e20e143ab917d007603248ff85690ad6451c89190a7195d068e0b883850ea645f401d831d25d2090c104820f0192068a0b8c03b063a4ba4121817103e9082e43593eb140d07d60fe83f323fe07d20b8c03b063a4ba412181710415083e0fe83ff008e0c9c435420b83fa07d65448327009505c64008243041203240b881a3806a493c2388481241a43b420d4171807600d4a0b85ff1002090c105837d063a4ba492783930ada07f402384af131e1adc0ee8ff91512159c025c0470192287c5168639127900ee18e824300764b1c89f80e5052e2f941c6837d21f100ee18e92e904860c3c071809f00760a448be83850eaa1d4c025859302e2068c854830104e9068e1c2875722fa21a20b8cb6704a619c412a404b82e2012a0c3cb1305e1012e0238db10096241a0b8c0a1175207f412888db07fe011c927848105e2188a01dc0a101c602145d4831d25d2090c0fe835506fa0d84854803b0b2605c40c3804707fe2a244cb831502ee02020c3c41501c602845d492e9048607f42a98187002e2f94107867d034625a40d28ef28347011c064911b092a298c4a98a9d0c722a220b8c28f04122004910825524721d84338403b851e0d5404f80a1175200ec18e808525d2090c0fe83ff01920e4c20d85692422448c0b88081808e032454488db132e410c4ac8aad0c7229a201dc0e3063a0d84854837d051e0d5404f80a1175209949748243043e0c3c0648415249e0e4c22c85690aee15ac8a981a30496448c10e803b002e19f426784af0a2a250c04084d31b05068e14780e304ca090c10f8299041248e4077810508b210542a981a301aa07d22b3c98508830eec4fb43f38ad2164c72e8540873b1c5475441a39b06235c0d183f309a600843898501132227520fac1f5088228641ce44419d163c7c8468de90b3641820fac3bb08820b443f687d303ea0e7473244418c5e1104732902d1b82166c78044d3834607d43e8883507e64f1c8808f2c87e73d641dd8f78834738b41dd8e22810305c404283ff008e132422c849523fe15dc2b5808109a607d43e888351032035448d83f30346159c9e38f9d269e3b922b3d055269e3c620d1c0c90c5e0eec4ca8abd0346159c88093c71f35159e814934f1df90fce1f9856720c23eb464490808acf0eec49844d389a60e764ba89791cfe39b47318e8d0ace0e7438a8ad692f318bc1dd8e5f1376399a4bace85077639824b4c4e9093e250a269ce871ac639bc70b8e811c660084269494392d213a20c3d239043a43e4082918510da061a498c441207a44046e04907813e026402384cb218a48e410e85af176d22be2688a8290d303241488b19228d20063ae902b24411c6e06484008e0b025c47c90c5100113f6862815509f91b4691c80470192471c20d46afa2fa133231bd2930999170e02384ca864f0034779432389423332135c7190e363e220e8cf810e2e3e0a0a1c04701922a245168a2b143e170c49e41238b3a0812073c6af0e09011e0e8812310d2027419381d110d22dd402380c922b9011e02381d10246050c45781270242241c073414384d60c8c023814303a202840648b7d01d6455c80986f50ade33c432c8f8c82870744191814321c50c9e0908906864709ac0238123249e2f2a135c0ed008f09ac07181d102460c8c023826b16ea0742023c04703a2048c0bec6d90c6d011e193826b01c607440b585b5008e26d40e8809701c605ac21480a102fa02743278c8d065233c43f289c4864f09ac0e880e3012e02740918b650647542c5b5404782d609ac0e880e30b6a05f44ba8801030606cc0b680c906520c8c26083270da21b7c20d8925008d0c8e1358123249e0ca4064832284d724c40b4826a8e671d5c3ae87329263074406480e5258e4382483d50b25e22daa457c94303a109ae0e88121024e22bc692826a915f0744050826a90df089c6fd44f98b0a3c8489543afa4324bbc1d7438d818225e2196c4011df107967a7901d0c5e407a0e8cb7d065a03240f285d903a2238a196c1e513c90746196838d03a2048c5d49500879f01a41e741d183a205ac60c80c903ca176418f886e84c7) (q (ReplayFast.packedGroup 6 0x50c1908dbf2a2908560db80e500d64bc20e2c047036e039406380c3018244fc4f2806b25e23da40808125127608541978cf1234a0d3a0b2c93b065d050e02384c8825b07bc2a68164822f11d498b40b1808e01ac08b8125065e4bc43c180e503460e12035c12d038a02c401992c727422eec072913f006e004402380c9049e09945d48297052653941c69383065e0df4099836126ee15bc2b985d3029211645fc8cf100d6050a127c24f038a00cc07292c727422eec89f80370022003c02380c90d1a126426b85d319e227140068bcd065e0ebc779424f838a011c019900322750716058804725d243dc01d412d819200cc05892c727422eec0768047026612ec20d40b1a2f604b405892e90d2a00ea058c0c9006652ac096917b001e0a0405881c50bb233c20e2d13f019248ac34a8a1b18162cd2058c033019252ac8bd80e501624b1c9d08bbb01da0ffc89f8d15049e45ec02380c922fa07140c6831509ee24d44e789d3138627240f786090c160eec4be424f86c6093c80189c6850300cca558783064242e46df824f200654544e24117824a04b402392f101ca045c04b828087bb400c5e6952305c507360e68a9e86a32d5c462434f8d521f9a19ed45929cd0cee4bd8956864f3d548f18e30862b0a5c0c689cc861b032497a43018b4a49aa17fc45b18010bc6234880e85cf077417d876285cb00a40fb42d58aa6107493f42bb8daa1e5a13dc80f114238aa12acccf046e340a129cffd1111093e9d080e5018a1262125d1051ea5052617f814884173d541e08f8683eb3ac48b48ef4834706dc8754155884e093a04ed2e90077055404e93a1258e44fc0d080c1007652ac0648b4b032f097c8da403b813a055496393a10342030489f831d0076065c2d9810f061e03245a5825f2006011c0648a31131a28fc49f8a41027e079c3b887bc832f02740aa92c727420684060913f01920a5c149838d06c253943a1856f032d06162f7825e82ab090c0fe809d27424b1c0aa831d03ea06820aac09d052e0554064809d198d055604e92c727420684061913f112603241218293071a47241be81dd05fe43e20a1c9a901aa3ecc2db9005119a008c0fb91e30fb21f5485187a710f61c54676900720122bfa04ec1a3291a4a0c01d809d008e050c49c848d012e48b402386ae828700ec02380a128f6040404e820b00662d6411f8291187a1ee409980990346523494180c926c22d2c8fe8155049645f48ab8bbb030a100454981428497011c18687550f8a387c221420b834600ec10580471272025c68f948d091a2eec916924f19a6090a105c03b03460274023803301422d649418291070a455c10587530ade0d3c9be41a3813a00ec019804701c643ac08b81a1012e43148be85c282ab1ccc8d588d926f9027601d8047036e04cca3d8939025e43ac08080fd01f60df41b08ba91776387c04e81b7008e51ec07e81010f7204bc06491fd08024694479814387ae04447e5409d86fa2eec8ab831d008e090c105864d230a23cc1eb403b80761b840a189cb013a45f20a1c09d007608fc18780c926c22d2c0aa84f7063a45f48bc83850eae23640c286590fca050a0c2c0a1052214bc9be861d229a50d41734155807603245a5809d047e16cc02381550e7245f41c2875711b219643f28a17145a28ac49e897f10c9055601d80c91696027411f8047013e0a4418e917d070a1d543a9875711b24df43d6914b02aa523407587f925e22a4c5db415581924d8407182e7069e0614368409d807602749d080c925d244fc0728b4b018253941d591b4813b068c01d823f061e0324974831d06fa2d2c04e917b06ca2e340aa824b250652345dd840118c22882125c0c916962e3484c91fd06aa021402384cd09962a6c39684a5056e19fa0aac0c906ca2d2c5c691fd290e1b3c125409d81924ba45a5936123fa02740aa9283291a03ac8ab848d17761a348d2840118c228bc4cd947f0e2a050a0aac0c901c6106c17386f3010a0d5402384cb02aa23e41ba82d50a5e0444503867e813b47f406492e91696521c367809d01d6455c346824b856e288204ed48701924ba45a5915326c2038c1ff94870d9e47f4125809d012e4b9c38282748497154c1ba9099244a459422a82ba8347095414780a10132027c01d823f008e03243709361063a0df45d4836105ca092c26684cb218a068c94180eb1c124bc20d1c0c90346106a125c0c926c20b945d4888b0142027ca4387b704f64a0ca4680eb25264bc4086846f04a6092a13dd4871116038c06487b7008e09ec26485030577446c53f427b87fe12bc13aca5f14fa2a045788a4c84ab47f401d4253889614c2125c54518820f72101c74927ad068e07184fc820b2a142058a86807700ec07681a322f6068c050809d00764a0c8ab820303860c74121935f1796090c07592f1291a4a0c2fb84a7070a15a42b88753020a3a82101c03b22ae080c88e8bca8407068c04e8243007603ac9418be522ae028418e837d04160d8c87c83f3230a14741ca41a3840645e40d14203a5d2080a105d28322ae448a101c31d0076523494182430496068c1be836522ae448c24c864d0b5e1c9c37c8203250652345dd824303fa011c06484010415092e5d481a284074a0c8ea91570406187a0d1c03b0496068c129831d070a455c075824325061d4c9bf84a706a1) (ReplayFast.packedGroup 6 0x11841c084cc884308cc68b42c384423a5406482c301c63b64006822f076a0f0477d8f090b62013c499919d29fa480ca2891131e0e3ba42ff81072472347c6bb816108c62142161c3bf1e0908860fe822105863c34a1c8ef101920ed41e08efb1e1216941dec58d2711088611082cf81921084784858d0dae17442d28efb076a0ef2110c0c9013a0b3c78681fd07820884778442187820ef6a1c8ef087031b547864317806a4e62110ce951db2088400685890ce6032401182c303ee02743e887d30fba1e3c18b82cf01923b6478582930b350c5e76c80471e1647f4784859d200218bc2e082ed2a490b3e9848f08859b003476c42c381aa3ba412687d90f3e3a548cc8d7705863c241e090d71de10b0e12091d0849b1624011823303f1082601081e1846e264208fd4fd1e0d00060008fa5023e0f0c7d7411f9e5a00047d2811f077e3e5a08fc2091d4600047d280df0b1e38d411091ff0702342a028c31b225500060008f2c801716940808ffb093a11442b686fd15c60fa40f1400184123a8c71a800d04423ec42c280010fa222f4a388f9721ae3652000c0011f3e078471a8fb10b0a08247518221001a43643ee8835119e3e6c99c935107c63e5c77380310bca327c1268d0b000e002c8b0884b099e3efc2b18497087a12747d34001823e342c0f08e351f6216141048ea30442003402888bd03ee3e5c00091fd1f5e479c88c8bce80a3047c68581e11f6208247518e35044200343e887d90faa43643ee881510f6226446791e71dce3e6c7d780770b4a47f47cb82c3234a0b541d38fab05fe3e9c33a80508587047c6858fb11c6a1f5443d91e71f5e47f47cb800d04123a8c11081e10fa2478c2c2911f0c4a178c300881907be4a641e489d909fe090404e93791f55047e7d88e350b0a08247518221001a00a489587d10fb2047c3ea41e19c6a3ec42c282091d46088400681e11a1644ac3ec87d50f4e21ec1618f9f228a33b2161c2091d460a6c773829919f230f20f0c2091d460a6c773829903c23e7c61e828f2a2107867d881e11f5e38d41678e35001a2c720f0d1fd1f2e07841da8f9a83c338d41048ea323fa3e5c45e87d510f61f6440a803105363b9c14c8fb10b0a088400693511f3e447c8c9862505863edc16680e303c219644e392e9169507860ad84590142078455d8d94859b003421288ed051e45f2104c2091f5e3cb42e18fb104123ebc16683bb1f350b361de82cd062e3e7a166c2cd1e5a4ce406f8fa4877b38d479682091f5e08c42bf800d1f2e0d643ea887b223e0ecc7cf8f9b04123ebc1de93b91f490c5e71a82091f5e3cb40068b1d059f1f5443d91e6859b0b3c1048e351f5e3cb400683bb1f362c743ea87ef0462091c166829922390b3e71a82091f5e3cb400683bb1f362c743ea87ef046242cc14c82cc841308246858f2d001a38d4014822f059e1f640f942cf859e3e5c2c78f2d0412342c06c8e35045e1e7c18b8f9b0082470c8648d9502c217ba18bcf2d0412342c06c8e35045e0c5c7d283819f6247dc319831b8faa1fbc16b4317859e3e5c79682091a1638d499c8f9f16123ec2167cf2d0412342c06c8e35045e00341ac87d90f4e0b3c1df8fa5076a3e6c0278300859f342c71a8ced1f3d082610483811f36013c167823f04f242cc37a90a1056a31bc1478702859f0e047cd804f0b4e0eb495782091e5a00347c5911326be4674068828f059e10846ca42cf821e058449e91bb10ed08262d385b31e5a003471a8c1518263e441048d95045e4c043eb87d50ffa1fbc43d83811f36013c1d685f7047e3e2c8898161062e4d7c18d86a105320b3416780df0ee23e948fe83011f623e5c7cf862921fa1c3c62245f787023e6c02782090bee36521c0c3b5070117de71a8f2d045e003498087d50fde48ac9b98299059e454431285d8862f058418b42099f6208241c0d1fd1f2d082671a85850b4e3cb40068031041208bc0fb87d510f60e0411f920302da48ac31280c91182005c88f837329ee3e7a1c0c3b51f36013c9af91130759082671a80310b0a3e442d98f2d001a305460982990702087c11f820903ee3e2c3eb87d5077e1ff43f7887b0e420b347d286310c520ed402d8f9b062e0c6c18086a1188a3e7c38790fc87030e0414c8e3500621614796800d045e07dc3ea85d90fde189416743818dc20e022f7d52d1f15170e3178fb08b6f13641a345afa1f604622d6cfd31369063e9b781b702ce063a2cdc00d195515ce376835b240913f62c686d5090613f453345678bca178c783454f83ba1b2c93e86a68a9b466c3a1451d8cca42d49f745038242487a27ec7290e46150c2d6426f8b1a09bc2eb44d38b0a384224cc013002e426ca89448d8b1e473a225c38f072215a475744478b1e491a191c3230341110e8e0838a856743cc1599234883b032c72c40fb81f617fa172c02926a60b9220dd291055a07721f9c589268a07e21e3c6d90bb50ebe474805d13890e3694c8422869f16340ee923f11b90c5602393c485033a5c8fd424f882643d210ac86f22a9071620e841a82cb1954078897282870cac1e34125900236fa058c12500d6011c1c287830162050c06080c3018a4bc47b4810102c9050e07280970356153a058c125070a1e0c03581c525e203ac0588142838b04941c2878322fa011c943412593ca06dc0e28215024a)))) (q (q (ReplayFast.packedGroup 6 0x234205bca891dde0a7c29d80b680c7185c0318172853f29d44cf8aa306ee1bb40bb829e816f2a243b5862b15121dac777930b27a10256a5b8b7d15123bbc19d926906c217bc2d9900f061e4c1c3c380c9012a093c05b863913d629d4532860f151d18e63b586c711364c2c315c9e314ba31ec52540b794da243455280b7152d17de06489a7155e27c4536890d154a07a43b9880b18f60ffc89b8a5685034c1c140440d881a17dc19d926906c217bc5be900f061e4c1ca5b80c9012a104c5378a8b0c47279453e8a5f0c1f183c02e88f48c1f2a2435086ed0ed607fc30780bd1d6a0afc25b8904881b2df45449307296e03244f288ff14be103454245f78f0e192c89b926906760d84807829302d621d219dcb7d260e1e1c934900f0c464a3c2fb862b0c9644dc19d8639200605ac3784639a8de18c61df82ae8c5749a45be9307201e188c2fb85ef251e1904315863106ea18240d882b70b4a05ac2d64631819218ac3c390b9015518ae320900f24d22df49838e970c464a3c3c394b7200605ec304834103ba0b7c0a688770756034404a81c48bfb205c8b887db1c363cac8178cf48bef163c2fe85d718a20d042fb462381924c1c1d745ef97522884807926917520d948bd930716fa1e1c064928f0bde0d948bd80c90c821754304c25d04c202ec59d45fda51e163c2eb91cf18a20b4c2fe85f7a3fa400a2f7c64b226e072c2eac0ab2005170e4af81dc8b8300dc23e91f08a4f03245f7420f91be271a0c5c20f031513fe91884ff00a2117c6a044ff88ba11ac66144eba2b613ac6b2845f1d0513ae22e846b1ab90f26713880f1e950b869628246845b120494941d58eda0752112ca5915be244c5708a3724b22b02102c2970d260a4a028c0511bb201141df8db683c70f8c16a40519aca01146db8051045a332c1e08deb076a370c2d282051b9e0f8c858886d27ce078a102cded008a36dc102822d199636441e08deb044a00341da8dc30b4a51441ac87d510f6478c22c80e3004a43f438482e10aa606cc29942e19bda01146db82e11bcd08b610280d5044a01146db8ded0b061e941da8d7d1b8613ac116422580a208cc11b82251b3237ac9018d6e840b08146e780451b6e00946f6805107820ed46f58dc30b4a4de46f3852705c2087c11985d90baa3ae46cc42e18bc6160c0fb91e30fa21f5440c887b21fa0b8427f849d07920f7c1d344eb89d637b2102c0451b6e01441da93ad1b850116102858f00a20e3c02280470b82376425e8be88b83011402382050b1e0e3c028930c808b011410291fd00a2364c6ec80ed17d116c625d85d889d72c246c840459bda08142c78393001e0e3c0228dc30b4a483a022cd650b0a08142c783930026004400791fd19960e3c02883b91bb24ea425785590976379c32d85d90ba22d2c10f85a7225613e46b787d11b9e1f741ed84eb07b201141f382ed296513e6034912b18fa178c14482e50a0213e2102cd911bd60eec6e18ded0c5e0f0c1028dd92772373c2f192d51ac901466c885b1199603646f686251aca08bc02845b19aca16c46db85c31b9e47f42e045c39b2208bc0068dbb004607dc3ea887b1bda189488f45c19bd619241dd93391b8516c66c8822f001a36ec01181f70faa21ec6f680c90c4a0efc88f8dd91b9e0f041da8deb1b861694180935128a201249db88f7136a0a4221bc1b311ed08b69a88dce840b35946b7822d007e1674011857f1aae0ffc2938b1510961f443ee8819040a500c2d88ccb078236dc01a93390722373c22c8ded28aa11c46f38de1285a134457884368b6335bc2939403004608b458a87d510f61f643d387d11032355c2bf8ded0b620f046db45b1a67218ac6e74527801a3642218c615086112a6464880907fa1d6c583426b893a34ea110ca3511d905f67a7880f1c550556245816d02fa04ca094c0ab006602a403c848508ea4edc493925d03be4b640db826b09161164293812924b651e45f781550442403a094c48b036e149c01980a900f2121423a93b7124e4b6492e826b08b204a4257815717d219b40aa4129836e49740ef93b7090a04a40d5826b0dba12a494984ca84d709ac0c7926d04d6063c8be426ba86e328c8c0842483a33d0c13581d08b3706e401990c6826312140984535801a495468082891f01111e55680c912110b369f787e1059a176a21ec02f023a461c1c543818aa2163433191cc84eb317413a4363944623a450f8a2d252e289a18cc03528950b3e4ff8a0080f701ec156818506e1070e0c0836303850b361b185348587027412341d58c1617d40ea4221854e01dc17c866c8437194c51d41f3808e05a4763411f9c1a03241108e9505863bc408f8023070207cc78483bb1df60b3c2d8804f29fa3c3404e93f304363c1c77182ed178d07ce11f8446823f3ba41668d77023e3c240b0823304423a542d382c31de2163c01680c901aa174435c8ed9001a07cc3ec87d70f3e1ff4030831900820bb48ce8efa823f0b346bb8ee9046a1f5c44182c31de2047c22c84871e1a46bc32984711e0d047e08f8f0d05864d2c778411f859a35dc77482211d2a1afc2bf83bb0dce047c77d42cd85863bc41108e9521923c2412383bb17363bea161c2c301da0b341da8efa870308bc76c42cd84423a542d8804f27e2011c06483c11e1253f49018f071dd208cc16691e308b2) (ReplayFast.packedGroup 6 0x524405881c68ba7003497485d322f61a54271809d292118b63c492b88ba74ba40238989125626b44db8ba9137219dc099869515760142160c2c1130515460c880470226011c099855100a2302c9748c768aa31a5463992e925ae454474f82171555044e4a7811314fd135e97c84098ef21a1432343b9a4161f221cbd0b107c60dec0e2886d0b7e128c2ac94e086f70f8c7df4355838a0c341fe428da6ee26fa145d34921fd0506145917480c305b408b400586f6369c1aa8d9b23fa32e46a98da9000a47dc6bf40058fb21e9c6d4828d1b4222346b98d53051244a40038585005210246cf80db000a36e43ea887b0fae220c3cf87d1106a0d546cd837b1b4e163c26b80610772079c6ce85a5237a19442a8800f072a0e5c9cc845908e236940288da30cf21c54a8284390ee253140a0455186f6369c1aa8d9b263a4c7c24b8da3106610e226bc4d71aa50a366a9828d09af08bc6bf428d86aa366c1bd8da70b1e0a349d48da4851b0d546cd837b1b4e1f5443d87d910b236a46a98289051a10346cf920908b2135c31284250a8e1544028871517ea142c9a48d728aa30d54a1c8d9a89af1f5443d8da906aa366ca82943900a10dee6a98da90b6640cc1bd8da50786368426b8cb9081a15446cf44d7878636841bd8da51aa6008c2d990331b5216141aa8d9b0ba62c543ea887b25fe014438a90e709ae367a2e9cd5306aa366c14685d31b510dee1bd83c31b410dee6d4837b0b6640cc6a98da90aa2367c2f1862d0d3a32e2316c3552846366a2e9c26504e6527c6b9455186aa366c26bd339077636721bdc62f1afd0d566a983550782369a1bbcb510fa10d566bf84e304ca35fc14883bf045e36841aa83b51b390d561ac87d510f60a346d4935123c6367c22c837721fa1894384937905763694151c46700a10a366bf828d052e0a441518d9b1aa600c46d48265077e08bc6d083590fb21f5440a887b06aa369c1da8d9d0b4a4d446cf919321fa116438482bb28a201442ff89bd280236921aac2a31b360a341328d53045e0d643ea887b1b520efc6d08291077618bc6ce837726a2367a151c28d0546369c2c791ff052d0a8e0648da9054636843168a8685470a341328da91aa60eec58e8d9d0faa4ce443d8d9f23ce35fa146c4e31afd05ce30a817307e901660ce87b50f521f6c55c811900b23c0a0c2c37b20e9052601a8ec681871b5c2a840c19e9e160c7c0407b84ca031406080c90c620ab474881850186174c0a4824100f62d2a0a4c0c9018a099431882ad1d2203040c280c30ba6077c253823f02921aac5a54149819203141328631055a3a4406081850186174c11f94cf04b5030e13286311d2215bc062800d0186038c06081db010a135c33a8e271c5e38b4316814928d60a3427c8a91094d0a3606493a48293030406280c304ca135c124800d018e03241aa8149051a090c3f189dd0546282a33ac2650c623a442b5856f018a030412d800d018e038c0ef81db1872425433a80350dfe4bc42448471050e043419c8eec853f16142bf8f8482933a442b780c50182061406381db019213e4253824705860a7c0a4872b2705135e10f84d719e1174e33485d28c63038c630863123fa038c63083c313090c361868424846b08d43eb88830d7e11ac38a855e8d4f016c47046938fae220c10d45e7a87a15b47fd40718bce01c2345c0690f2119fe3318ffa8cfb127457143498aa6120c16a83e90692130c26286d50da6191c18a434985aa0fa42a98483094a128c1a4867d26821b545dd86cb2492109233ec4830aa60b541f484a306920fac43b434986921af2338c5530906130c26282d5062a1854365466d893a4e6a23dc47b0d910f1e24183c68cb31b8431cc5d90192018c80c46338c861904136462b86f24c8a045c0d90115167e3bc842480e301c494642278082167c11393fc8c47521c05340938516178c034917524de024a307c0f30e01183638c8de4868716041a18680872f12041cb45f7804600846ad45ef917611dc1ca80110026281209ac0ff0fc204d45c281bb1c76032c85a45638742158c45840ad80ee06f414780ac8a07029c67480aa82634c9400488a481fb03f4299852b099a501c3bb861f2a0d03f62418e390e521c8ca0381dc81f700cc0dc8503026203f407d93b48a0706e40f9c03303e513e68ab91f8881b161427c43778b06447a05ec77b0179093e3c2824e86a3051c281433b86ca324215fc38906a10a7e84e824682a315c40a8425784ae02aa14ec36d1a110a060198ed683ff1cec47341f18e5627820f4c0471f8905ce2d28ea6828b1a2c99a40e182ee1db41bd876f116a18cc14e8aa8817b1be44ce40b78c924f4c2e28574816b2cec12f4063a96e4c1c031884313ce33c43df4095a1720d840554063867629dca5b85ef24d20d842068095096e4c1c3c3828f00c6468c132862511b612cc29986f70c190256a5b92690f0e4c1c8078b7d0bde0cec1b08a77050210341478063010a099454485b306aa0c3c06480b5049e02dc29d80950c0a192c8fe93b5097a424c473911b153e188c53940b79dde27ac53a8aa514ca24145288a8f0dda1dac0ff82bf017902d654480c90c4a17dc05b874d0e9e181432583ff016a29d4482899f24c62a8a05aca8902e627b44848a691346294c0a281e9057e02d4070817714f105ce40581eb03e2)) (q (ReplayFast.packedGroup 6 0x15841d44605a1ae48241dd8b828be72dcc1cac28921a90a360c0828d188e0e5422c85f3194211ac86b8b868be74ea49049455110e15b46548013192e114c24e83bb18c50e561468c470a7614dc2f98c63267231e41ca8ca10aa612045878887093a325a1cac069030214f429c837b07962e1c4128037091220ec1ca8c670ada4f522f9c5f3077632a21bdc0690a7a14e41bd45f3851a311c864858f170e4ea40138ca1033a17ca1bdd3bb06f517ce8648b870302546c64b8c4b18cd0a360c08587076a318c2f98c97093a089463c823d051a11642338b87235a32845ed857109ba2aca2f9c3b518c606042c38461047a319c63c883b03c6204c89e8ca08ba7313c2f78c5a8b7f2e845d585ef174d15561448b1c8a3314e429b84d90aa62bb224ccbd107a230ca228c4850a8a285492b8d2e889b03145f043f1818a2fc21c1c0c517d50dee29c853727b10cde24e845285932d0c6358c370b0e0a36236823c84e314e429b913d08ce475a131c47118fd08f641b8821222d089624e837a839b1f6c42d41c3846608f45d741c188ce11b45bf4181818a2fea0bfc97f150d05360c1814d10ee2e5c1f584a882d7060c02686b11d820eb41f88876828f0c343238424809b011c25e84b7185a013413185530ab205ac0a382c902fe493ca1c8391071e4824538844d002215ac0ed818107b60a340e084e3058209c451b41c18592013425e82630aa605fc53881db030230b4927844d02d60e44008838f0ad60f6c146829282ff4b8c13182c90826011c25e84b70ab205ac0a3855307fe013461684c122f61a5488d817f288a070c51281c11d6607320e0d14b0ade0cda0bfcc2d04c6011c25e84b70ab205ac0a3917b09821a5488d82c90826154c02681c123420894550817f177e532a112ceb304490cde8a5926112490b26131804700c6107a0a3c6670be60fb420f8617028d05ae13185590aa630b425b84bd008e060c32289f305920cdc0b585b5054e0e0c473836d09310e0e27783e707ad0cde1318559070d0b263ae90b114c107365278a73039a2a72131c26300c6130492885d884c718b402684b7097a2f2c0b793e3072105be5e588871821051e68c925308a1013625b816f028e15548bd8519009a42e4703416f828e12dc28c8555185a13040b7944502fd05be61681d9028e155425b917b0a320604703816f001e51542a9826303b612f47ff84c128f20ca4a80915d0b7a36cc53f426385920e9c19b81812309051e25b9293028e076c1f582c8828f12dc949837b0ab212f48bd8263034216fc02685b5028e0fa447384ef0705098e9498559096e45ec0c0818304c60e9c8c2833684c74a4c2ac84b722f606040c18e0707d230b425e800f0722199c26085d311ba098a2e9d29307d230b42ac84b722f606040c184c10ada460ca228682822b00b408a81fa86e30dc4947428d9d660a322dcd3c10c9515ce28380e08aa303b4293c07b01d5124e47c80e48227124c08989ac8a432f9468e44d7808e1c7c01980e4883b032404e85d8882f1de44a843b99be238a46678e251f9a386a1d4c5850c7a07da160ce5b0582362422e805086f339f40ce8d5c85972cec94842c19cb6117c2358f7c85631de437c8432854749c40be427588d20a8a0d7c121024e06bc20e4251801a38b41438f848407149c20041c780c645720bbc9e5008e05da0d2c329129e06948bd81c704062a1c8bd899906562a243b8825114fe36b4339809c84a30314257852115021054351420386562a241288203150d09460f781e71365080e18780c5037e2a120e3c31d14bd06fe63285bb0816080a0d2c32912a9031606284e2827715fc80d412d926e2352070c86122b2217c3ff83b922fd031606281bf0276064409685d2818b06fc0708ba90276434c12881a525d2253c52f8a89151629bc37680c9150e1db413a8249018a26640e387c322fa2a1213ac6a106f20384062921124420ac453e860503fa14f43a841c7837e534c07041bf92aa069609d832900c6038400681a504a228820d2c00d14422df45449491027648ec3be876924a203848698047150e297c5458be9150a29bc4cc86a10a6e15cc6e286291ca106160a18a868277279409d817780be253a09dc9e50286011c09d41438192018c4aa413f89620ea209ec6e125ad04ee47f82cb150d038609e800d144204ec070813f02862a2a09fc0e100c6069409f836f2992105c26b413f951604ee07080630f0e0324006813b027a23fc5108a4d129e2a1453b81ed25d245f442e8999034a2a241b08a5f0c961dac53786a1027e104c3768177106229f209dc13b027b038406488ff23da279209dc13b25d22a2209dc0e10f0e0324312800d0d72069432583ff027623fc5108a7706c226649318a6e827749a4070c90b001a28840e380e1025b028409640e181c22662096c36d037d038663b8047129e4ba45448a8709c62ea40e380e1232e329c187831d151616ec3b8812d0dd6293452f8a830c1614e4315412d895e1454949841504e903865428ba91516079c06a800d0a0e23bc526885f10c21ffc8ac812d14be0c741bf836114de03843e4917f23b604ec09e884c825b23bc431889f0c16219c42f85070a6e1dc418987fb0d4204fc4808ce72616432c0c2812d0b3a16e437493bc838f003451081c7175215420e3c5d314360b045d4836d25c6) (q (ReplayFast.packedGroup 6 0x1694a2881b303ae011c07e8bf708de00340e641d7830214e447b80ab263e09940e6cc9715de20fc3ed884f17650506056855303022db462b8c6308da075c0a68c4e805f009c59c81411646009c5a7802f030211b40a68b41039a02b20ebc5390a6e11bc26c8b10829b2f645a94141804e2d3c0568b2703ae2d142a9814d1682178c5a9882910321f6c43c8140829b11e426c8b8f0299075e0188027169e2e2c0c041cd876a078c59e414d804e2cdc23c80ad0a7214dc26c85b7281e32b45508b2d06962cc42a283330aae2b220a0c027169e06048db8b372a42093459940ad804e06045a18141015a053463f81cd186e11b42cd8b76839b009c5a180ad02cb1164927414d88c2508c61b40ad8282009c5a18c8b0302053461b803502ca31fc633883f107220d43ed88231122493c2478b772222075c05681bd17a60f446358caf04ca213c5d241658282009c5a1814d186e00d423b8390829b05040c08c8b0b0214e45d28031029a31fc1c5880d10322d4c63584d908de2b6a0a6c031171505060c08c8b0b02320c0a0814d186e326c42b8813004a0e2a0a6cc83191606040138b43006a0e445da82628283060422e846708d631fc61b85bf16ed009e0a681811916073463f822f19061c541388c37004e08f45bb402788d60dec63587150a6e3e3c42b887d17ea2f4c04185f110b222540ce80270b0222c40b28565180e22ac0a0826519e6075a146c19d0e7a40ba11ec47d047a179c629423d8e2a09c461b90c90776321a117c14d0302322c0e68c7f08de2e941178c37047a2ddc080828d18d6338424e83b518a50a3629e81ae845f073463f85ef045e31aa11ec1cd18fe11bc2c080850a7214ec29b8389221211b4164880d10261364a07878d0fe2220c5868b11180e127425b881d261e314c250896e845f14f49fb88290fb61ea40e68c7f00520a24817934d045e2dda0e6c1cd186e2ed4a958c82839b00ac5c5414d83020a340e6802b17160cdc0c0828d029a073401585810716204c42b8c9b047a089428c827d876a316a11ec02b0b020e2c4098857193608f429b83f118e107361a6844d04fa053414681810b3e16fc0e68b5516fe1c5464d885b10ae21643ed887d112a25845fa8bb1000a2d6c6078b62839b0604146814d04fa11341a6859f0b7e073421884710c0910c60a6828d030214ec29b87151936216c42b87db10fa40bc5fa8b91068e10fc05e8430839b2e846388b731936073481745bf88fa49322cfc4f70bde11dc904838f072231d42b6801308a60eec24e85d2869b113413e814d051a06041a68c6d18ce20fc41c87db10aa326c638935716e640bc5d0434d889a09f40a6828d030214ec29b93390b3e16fc30585c115ca071430c860b069a319c41f88390fb6215464d848109122eac8178b7e869b12c462b831517820eec649858f0b4e0d34a4085d1090218a628284f08b8312bc2e0460ba412221c31445c1817a053414681810a7a14ec566853b082a245429d8aeb15b21c5428a805d191e2eac3f9912a8b7f0ec41a394290b822f542df8bf510fe326a2e0c4af110d16fe2a98c8e8b3f207c40d87db1076215c6338c9b0b7e323c817935716f512863a083150776229a21fcae1087e2baa218c43115b909f60a68181051a09f422644318a7214ec29b8ae5087e2bb21f8c46f0aa62b7213ec53d27ee209442b8c9b1076319c29b83f1191e09f45d543f18aa6120456e427d8a7a4fdc41487db0f5200a4144902f269a2dfc117c1910b8106be9fb92171051053622c8181051a160429e827d029a08bc0d78431187611945b483f10aa6071429c853707ce0f949ae8af915da396465880fc886314f428c83f1986643541cac00d17c106be0a6822f03020a342c0853d00562e2c23683370a3206bc5b990d5001a2d7a19bc0c517d90c5629e853b131506be0a6822f08b206bc9a3849d051a14640c085810a7a0c5400690d5076a313a18ac53d17ce0e545ca41af8aa6071418a8553038a011c0d785530b3e3baa18ac45107da14e429b8e5909ba2a9a117c22f07e1053611783f10aa61c2422c853b0a6e0b54294831509b20f9426f83d315461c242a985330a520b540a684cd280e1e0c0ee431588b21c242a985330d7a14a416a81810cee14ec29b831515ca2bdc25484b912be12842188bbb08490c5616a83eb08b21c242a986bd062a0cdc2d2842da8a2068218ac2d507d6154c24e9347098616d48078314866f0b541f584590e12154c35e8b71066e12940d043378aa64d1c26185b50dc509f61178459051a10b438486052752154c9049455110e15b4009862b04fa1f448908ba7066e182a13ec53d10324fdc6368c750776257c13e85d28c574ce42f7862998ae0eec64946058a7a2eac89087d110324fdc314442d88b208bc0c0828d0b0214f4216860517560a2486a862998e24ce49048c5b07763272302d3a9241217bca2a856d0026114c24e86050c172ebc1dd8b9c8c0b160429e828921aa31d41dd8c4e885b0a340c0858108b2435c29e842d08ca2e9c9048289192643542f9cc6d26720eec62b442d910e2dea117c4590302119c22e846b045e30ec86b8b7a845f0a340c087150b0214f4117842d21ae2db45aa93390be510b629d8537185e2da424e93a715ca02f4575422f8c0a2e6438a802905122f848fb842d0a7a14ec020822f0742) (ReplayFast.packedGroup 6 0x14f45688101235a052c03792290306075c3ae896703aa539c02d891883ab002433f81c083a7051c29b853d15a200240e0814b0706136c0e981d507da1b2c8c541d58012070433181ab235a04040a3853d0a6e2b440a584dd03a614cc0eb81bb15f213dc03790450956055c75983fd2156296c30a861d15ea2b1c0ea8b6f052a28f20ebc877024e032a0e9c1c1029613740a385370a7a2b4400481ab00de0e0c394851f08a20fb472c8132838306ac0a5814700de043c1c180090a7a14dc9c98ad115ba07040e9872309ea076c1a488c907f9074e087806f028e052c29b81ab15ba070429e8ad127260e0c0048533069212a20e0c9af0a6e2b1c00486730e8e073c0e48741197a40fc57c81a783ae26ca0a5c5390a6e2bb40a3c0090916052c1c18147009a01bc0048553096e4e0465e810f001219cc3a381cf03921d0429d938115b2104457589af1586069a0a5c147096e0ec20a3c009091601bc1c180090a7a14ec03e814b082a051c566414b870601f403780090a76052c0a3896282970e0c03e805b0a7624540378009028f04cc28f84b50d2901f629e8539159e259420a805b122d01be0e081ab00fa0e0c0a392a100de1054004853b029645ec34a84b50f45052e0e081ab00fa051c950813300df0314004867300de1d343a587410a7612dc2608ae715d216ec360863e828f01f40d5853d0a76051c09984b71599051e00481ab00fa45ec0268699249501f629e853715a24e4c03e8383001214e429b83e507ce0f8c0a3814b1b7a4fa455f414ba726043c00486730e9607240e987410a6e2ad49f4911309ca139c3658e59061e2bdc9948966828f0e0c1f383e50012051c6de84e509ce043c004867303921d0429b86cb1cb22bdc6918966828f0e0c1f19393021e002433981c90e8214dca1483d30472052c256858d0eaa1aa457b8d2312ce011c0a34239838203140d5838301160e2400481d902720aec779422f8a7a14e429d8537162e104c58241c18706154c1c1800909224d7411783e707ca07040878e59001219cc29c81c90e8214dc5768967156a137c69186cb15ed08be1c181c503d3154c1c141d786b6069a0e0c00922160e0c0e0946503c64fa20e0c00922160e0c1f193e90762442c1f193e909be19c20d5c48b001104d6004858d04e101f60048383026a002461090ab035611fc0e0801100fa14743f041c18cca42ac8d688b90d6a055c7ca81c507b21e042f441ab8a7a14e497983b1159e0f8c9f441358cca42ac248910b026a00449e5834927d219c20c0cb8719420dec63c4167a68631fa045c0092872113200fc00d003e022a0b2c45f279d050632e80f929b104c6a1c8008804f0d24004c027001202b60628b2e801300240b280ad001247f40c09423249e11c40988c93192e323c9d985f282630604633883f0fb605040989419193905065d99409195104c65da8180805f029c0b382a6801302b40138181005e0024098845903562ce46238c3f08d611745b48c3b173207043e8824d226a305c0a08c2483831e3440c81c116a630ca0e0c1010066512ca7b822506e630bc18a8bbc835704c422c802f015a009c0c0846708c207046508b49191e2eac0d587d110320ed45a9823c8357093489a8c1d185605060b693ae826300bc09880250302075c1da88350282319c0c081e9035603145fb41e9815a3284647814d044a31c20ebc131004a06042c3880d071505060c08c5b0356318a098c009005e009c0c085390a6e2ce46238c3f0e2a4ecc61981310fa2214c287819129ee02ac5b48265028104c60138b390302311c0178c3f276630cc38a80090a7214dc0eb850f032253dc0558b690262099444b8b990fb6213a0ebc181188e00bc61f93b31866009c59c800910b621643ed8895026253dc0db82388263060441a8c6718761e340568c47005e30fc9d98c3316d204c41128c2e826314f429d80410ac500260048047005e009c0988b39188e30fc5b4803303ae08bc0f48c3a8473481c5cc422f83021c5405685390a6e319c41c88550a1e064487541e9808e045a0ebc02f001204c4056802716722da4071845909ad04c60238027030204c40eb846708c207045a48c8f0066045a0ebc025015a0604117814d01c606ac638839704f906ae2c381d682632e1c0568027169e2fdc00681811942119c01980e3008e14e429d8131192e0d4c23a81ab06ae0c8c5238449148904c60c08ca108ce00942c393db18cd002606a802f030214e4087802103d20584098858703820ed4307826317ee08e407b80090f3904c60f4816101aa06046238581005e30fc2358be1047204c45cc41e9819200bc0c081e9188e30fc60b846b013a2f8411d8c4305931b8420e423b8a7614dc317823b142228342578a0e83d300840c0810f0382161c29c838b101a20d41da8aef04c6318c64b8c23093a02740f48271878232a2131c1810b0e0e2c4098857015a053464d8c8f047b31c41128c5a845f06042c38027169e2d240ebc4431935073603c8077093100be017844c8283213c5cc402f805e02b407d81cd004a0ed405681e30302318c5c58140839b00bc01280ad0aa606040e681d716e60ed42368c4f045e2e2c636422f8a7614dc237849d161d075e012853b0a6e05345c58ae508da2dec1da9448839b02b416a8553030214e45c383b50782318c65483eb07d2))))) (q (q (q (ReplayFast.packedGroup 6 0x466c08381450db213141858a95143a04fc1cf80af2449041e02384cb099a2ee42d4901281831a2434784cc803350e406280d3008e45ec87b80d50cca51f4397870915aa00640838139026a0d1c085811301822662089c3471a0a33ec675858323261794408887b20061802060c19d01823b7477b8f8082172b546c78d71196a36042c18ef6820f199408593b080331994a3e872f242a006423989a080330d9439780d322f6011c87b866528fa485408382230e560e1c17d86650d1e059c17480190a9a034c06482230e561c94217836f27861ab480188fa820f04d408940d386de45ec11290f703aa08340eb82230e5e1cac392866506ca4ec48608019002e040c117842f05f60b9c083841b09c60fb4801813501a64bec51b422f844a07541119197045e28748a884ca845f088c181830d02cd0896111872b2969075639581d5061e0e1a0eac72f06ca4a4c33282e900324304610820d03ae088c39587250e1246d48cf825b04c20e8c1fc90d328ae17742b585eb213e153c0b382e72122075471b8d0d229e0c0c75282890751088e1b29330841b19941b282e90026186a0f4c19d1b0d075e8bd81d706d202aa0ebc66522f6232a0ead06b1cf23ee46eb8421202104566c58e2b1eee0a7c08a41d39aa2363c1438004839f38a479e8f7b1eca008c0e6c28726b5045607981148393132c35a81668013002486d41c3801221c20e0c0090f5506ce004879a834f00243e34181801221ca0b3c72b270d05366c784691f01051e0a382591c41051e018802d1b0105060b68246826b37dc64c927081d303a4063871a82633aac0e241098252499a045d48128a206cc297407da0be414c9b58dc880df03147a4402b8b1a51ca013c1b10b590026004802b00de009c18b844c804f01f404580270211022e045806f00fa00242c685a50daa17445818beb190616e43bc918a8117022c037807d0b4a0024581821f0b1a1b542e884f702122fac00685b923c61de422c845b02cd0426037807d001216342d286d50ba2032401581090c8619042a18575026246c4a40830118aa003c12b413180de01f4004858d0b4a1b542e88b030c82190c06485390a6e08bc251834f096612bc4b8805b1245022e0628b9480fb06045ce8181005601bc62991fd185e002436a858d0116316c24180fb0aa60aec1378b6d268201f410f815b244e315a045c18100de002436a858d0116315c33182f481170604037802b23fa30bc00486d50b1a0bfc4068835028e05045b68c030916176a037c18100560024037808b25fe30ba045c18100de0f0462f406f80de321c09883c1186d01be0d3806f0116002429e80270382072464e8c1f1926070c210845b1706122c09a8c7507c64ee41228a08826b00ac60f8421170600cc22d802500124d640a68c0d026a0b3461041c9878201ba0e0c1c100dd069e03781a703830f045d741a78116069ca7e85aa834f01bc04581a70782307a0d3c009034e06ae239866c834f01bc080810b29ba1f5c1e087fd17063034a7e810902c2088c5e4406f8116002429d8131004e310c5cc8c17187e08dc0378c3b08e6127433694fd237e09145de830517fe0bbc4fa406f8262310c5cc82370afe022c60b814b16d201bc07f8bff0282059641e940880df00240988b69091600ac0198c43173208dc045853728121f4440c8835039a05043278bff00de09143f0804d13d9052e0b080f308be4c92045c00902961b640988c3718862e640138155187e2da40848c3b02ca20fc3ed808a8213009c004866308e612743368225089e005c08492150e8a0eb20a5c14b0782321a0a5c0090a7a14ec36c802702aa0f0464e8b8308d2052c6498473093a19b458084c902120fac2da414b88d200940a3883b1026464c65440ad893a1322045c395163901f600484730cc6154c16a87230e52130c5d18fe080df00ac562802b00122c945b4402b870650cc2a9807d015a022c29c853702960604037819d0a1a214c42b8835102605948ca802b0706318c1128c9680df50cc1c18559005601bc045800916da0f8c1e08b830b1a1b542d28ae30ba2175c25784a30c820d3a0c0c3b50115052e5d5806f16fe022c2c58181029630741199124830301bc5bf807d00560e0c04587d1106a0ed49e78c5b044a323a0a5c0090db2022c0a58c9d0b1a4d8c5f888bd1789052e0c080ac80fb022c0a5846908c6323c0d38c5b00fa0ecc64e4181967e2fc203ec08b029611a42318c8f00fa00220a5c06f01162dfc22d8b7b034e2db40c0814b1705069e0158225070506061d9808a82970024037808b16fe116c5bd807d8cc61164a5e402b829601bc056808b0a7214dc0158c7116e60674234850d10ae204c8ca8c788057052c03780ad011600ac03e814d030101f60a5806f011611640d58b7f08b62dec03e83c1170501f60a59433070600240d392dd096e01f20d5c459029650cc1c1808b001214e42348463191e06ac64e82bb034e45ec96e84b71b9626c20d5c3c10115069e33185590b1a0aec36a88eb0df2083432d849f0a09052e0f49432828f118c9e7406f838206ac0a5814700de0e0c0e981a7242a147c0e48133008e0c320e4c1db0a7a14dc56880090cc63fec1fe41a7828e14dc0a5806f03a6489456381ab15ba043c00486730e8e073c0e4874115f2069c00481c10cc606ac0e981470a6e) (ReplayFast.packedGroup 6 0x5ae0808090811f0c2410f862502d6008c0fb87d10faa436443d808f21ca401a047c62503a2031404741d19e9e07d468d416b843e03243128f11018a0744011935b09a64da47a44139808a03146c040e781ce031409c413f8b9e03240e486a5099a04a47888ce914ee48da09cc08b008a173c10f8f4f1b023d4c0e486a50b0a008c80784cb099a07dc0aa849708b211d43e887d71eaa3d3441a8883263651dc792944f1e71039e0458045043e18940628f4f1b023d4c67d912b201e1f540aa887b011f54147aa408b808a087c0648625011e12142418309027205ac0eb8d8103a6008c0fb87d50fde022c65d80d905ad022e0eb8045011e12140b58139090601446da846f1b5e194c22c8023043e0c24064813f03a607dc3eb8883115a366c3e887dd1b02154c31281c50c82190c2e585c501164d9414781bd1b5635d490888f70bca089c2698d670e120874297948101ce07720ebc21f008a023c22c846f090604fc09c816b0aa603240f68265001a10649b28f531eaa075c89a8f3883db04e4016813f0aa6087c022808f08b211bc241816b061207dc06281d78fb21ecc3e88835005a3d540eb8f4c83a70994006826726ca074a0b5c139011e120c22c8045043e07b2045c13f0aa607141f585c50c82190c2e580c9011605aa0f6c3090ebe522a0ebc65321fe264488384cf09a904e609f8553008a023c241846f090a11642e780c5028e38847178d511c6238a48c9880d106a04e20b5c55302d60712045c4a303ba102404541399786125c09c416ba8a20fac21b931c82a3517421c413f8b9e075c0228edf2a2e04fa0a2c713087a388209fc5c5011e08ec1279414811f05142a980450f0a054408585cf0b72093c2e280c9027e3b7c8d283a7093a023c00784b705d628e44898405159505460a280c922f60544a6480aa82a301140a285530b9e1e142dc824f0a2e04fc8bd85cb0192192c8e691370b8a3b7c8d283a7011e054400a90e90d86400c1104145819205140e28238828b07b42e784c30b96171430a816b0c86088c0ee86270946051430c917b0a5107b62e585c5290248fc294416b8c2a130c266915f214a43d41d287790a6614a40b5849d09b20fd20bacfdd1fc63f6c0438e448167172c2e7834f0ef24d0a043c02d010d02460ff88e70e6a316424f84e880a7363c7bd802100a5015e6718cc91a9a42440438d3e80a713dc1608d8f1f12021c7174045a192172c2e2821f019247f4904951b243650e484884591f32014c02b8091008a031448f8f7d0e2a3dea022c0c9016607b48d880451cae05d4112ce6f010e3732059c293200623b2022c04512d6067405980c51f1107b606490e5068e093ca40822e816703147498e308123087c86491fd2a3650e4904845900a6015c11e86410c86486c7cc90910b96171431280b3012208946a64091812207b467140b3998633740598d40844b3e648fe821f0c4a07b4022896b1a0e33942c2831b28e107b606481758e2a247a048c08704ce024202bc053047a1904321920908b247f486490912872172c2e2821f00ae011413381751aa2036465941758c4a16240fb87d510f6024406c95051b1d02462c481f70fae220c3128cc90e2a134c5d885dd044a32da02bc0532872482422c91fd21924244a8d821f0c4a015c0ba8091018a341a048c0d9033a02449c78f7c82eb42f47184057843e05d40f68057018a333a02bc0d9033a38bc38a858100ad07b671480d919b905d678187d510f6021c05980d91ef60a24a8240b39e061f5c4418cff1a7e1c544588565001a134a043cf030fb21ecc3e8883513222bbc280910680a7482422c91fd21924244a1c921b2a36087c2d98535048a52fc2a4825704b2162478180f30ca646444c887130e0e1f440f6816100a605743b58835242610e40ba80870166383c5a3889f038109169048245095e12f4127921b287203247cc90c90b9e16cc062891d123e244446389151b161dac0b08840848b546c90d9439241211648fe85352192173c10f8245297e152412b8f030fa220d412c80f30ca6464421c815b28b909667bb80d91a75095e66f80d91c5509168fe921b0a6a08f41ff80c928723e6447480c90c4a0a5c1498a7706c2092446888fd121a2aa4223423da412545c116823b819208e65f7813e845f13ec62a88d3248a2462112c42b0ae9088e261849f0a8a1d942e1420da32a205c3da8118827f04fc0628f731c4e172c2e2821f0c4a47f48a1920919fa361c22c869d225615942ee85e30bca1f442ba8f631db620d41a384cf088a43fc7b6413f818a389c7b9821f0192083413282870dca255c05592d91e7600cc0de813e841b03147b98e270b96173c10f80c90c4a47748f08edf08b2178c2f28f631db6439412784c3093a47ac80781c9018a087c8a1822323ba083476f84591eda1a9405642239ee6389c132828712ae063c79d420d9e96477423081551ee9075e3c385b883ab190424585cf0c8625420e4c5cf0b964d8c8074145838a1864295413f9c4e3d2c968880e82734c1c265411397ae1d9a085c5cf0d29041e1428e268207105c34a40d38daa2c6c5a5936109f903062c3918c815f01fc501401981a6088c332947d003202bc2ff810305f2469a057c7250e561cbc11180d3008e156c057853f039102be395872f01a6156c02380c904461c9433280c11746)) (q (ReplayFast.packedGroup 6 0xffc11683ff03a2075432481c9006a1204244847128722fa41618be907fe33bc94186f71fbe0d1402790b3217642842719163029e1a6a0f6c75721b907268ff8577039207440ea848908b250e406283c31c5a36347c3808701e61c543298ea919e222444998835282507260e881d508e207220ecce7f1a7a377483d908303af0a2414641d58b1e1694866816b001e12c498e41d1910e48241c8800f071e15a41d6849d03930f0c0628f7882fb50e483c907102fa1164238848920d6021c6eb417d871e0e444438569001e4d54835416b8bae000c2e8414d806a140a0a3ce4d010e3fa20a2c0050e2e183209fc331028e2f3420c826712d617f41c541399c622e4c7aa41358ae623ba092c38722a2209a085c58505120b92081cfc1010e38f206ec92d087103062d280b3877a000c58140ad80c62302052c40b1a4102460488cf10dc208aa048c21f0f06535c96b8091016607640ed80c11a3a3f3c00782ab13ce188405684b501ba02948018362815b02cca6b821f0f064b5c04880c11f9e18844f380c50dc210040564091812245ec37d40dd9b7e26d495e40c183b607643ae82cb056902ce10f94d7121e2df43c18521024a4aaa056c1c51d39024610b890f295a2502047cf890d7e3e12045c0ff1a4d020e7988d871e9610847b6406f81922c6c3ab82c9070d00c69748030808b30c400182c5260900c680794df29e229ac064803111ee0864555403194ee0324018900f0dc2138c7798035249e512c05484bb00e60d52018d4df0efe00c45fe86468063032447b8a77276d00be2c28f030e2a2012015c1dd2902343a00cc033005e275a001c0c5043e022c001808300de0064048800d04ce14d46688469101e05847178ccf033a083200cc003010601bc15f80310116173c2e28625003200341338535200611a40478473008a190c320863300561c242ee85f11da61eba047c03100de006400185cf02061904022c3bf12ad00660568031003208fc03780830006022c02285cf043e189408193c1070204d404740ad8062006411f8003010601bc045821f0c4a1164239808fa3c60afc0628e2b1c5e354470d8e2923260ee478d865d101a380c41a828a80df020c01880030116173c10f806f011e02b48f18459029a4f040f640ad811e020c03780310006087c31291e31f921164384810a811f02cc0018083004a00c40568019047e01bc04586250182457c04791a9265e031478d8e251c0630f41479200818302cc0018083004a01bc018808b0b96173c2e280c90c4a190c320802b03ae17748d493268167031471740ad810601bc0628091808a020c01880030116172c2e28625028e024404180310006022c10f862523c611640a6810b0e123f22048ce2b1c5e354470e858308d205841c5932f1e36205c7128e030f6a46f408d86650bf5020e0188155201d01be022806f22be023c045800d0006087c09a880f0105023e01885cf070211cc05940838006003403783bf1c4d01be00680310006022c02285cb0b9e171410f86250c8619040ea802b028e177403780831c5e354423481f51da5020e312821f0b9e022c001803103aa17143208643005617742a1800d29ba203c3ea8459029a21ec5338709184d01be2ee800d1c563e04a6e87d510f60a8c61387090c7500c60458045043e0324018800d00de14d45038e2b1f020a1c79f87cb206205f2037c031001a000c04580450b96173c2e2821f00de020c320880f20620acc0e486a5011d020e03780310006087c041918f12d5020e045806f0006087c92d813f04ea203a037c031001a09940458003008a172c2e286251c5e38c40128fa90bba178c2f285751c4a380c08395110c2e020c321854509da4db2018c625000600c403780c51c5e38c40129505222a0302037c0310116031471540318006087c8f18045011600c40629030806300c410f800306b21f5443d87d9102a01142e7862503921a9403791e32a0a0bfc06284591ec202b47be406f811601bc0628f8280df189410f800306b21f5443d80310b9e478c868855c8063022c01880c51f0100c610f800306b21f6440a8031018201ba047c47502020244266406f80de000c04585cb0b9e171410f8f8900a24f040e486a523c6116422d84cd210a1e140b5406f843e000c04580451146478a001c08b008a172c2e2821f0c4a023c06e813903a203147a78e2119f605142c291e1033a10342ee85e5000601bc2ba8ed501b6197c3308663068e18a47a541f58e1218ca0e8c04503a104e6062813881231e14048401981161e6400c873683db173c08141d78c7611cc8bd93b5012104e606e808f021e022c02285cb0b9e087c3128f4f1c423d4c0a3858503ee1f4441a814503ae18ec09c8f4d02963cba0ebc045011e043c0a38f531c420374045821f01921894384917b0e6e134c72a85e51da904e67a7810f0c7604e43cc81351e9a3c9438693c6828b38842c2810f028e07dc3eb88831eaa1c54458856509a504e6710810f0c761e6409a91d281bb023c04580450b96173c10f80c904ca003420c82af0156426c7108f5322f60a1c79c8e210b0a064408781390c76037409a8f93028904e67a78f5501cf1c54545408f808a0324073808f04ca003420c82af1b0200cc96c40e7808a0314710408f81160114073824f02720724352900f02aa023c0e8c0c51ea5) (q (ReplayFast.packedGroup 6 0xfac0ea8e85008647fc2b49451006a50e4013842d282e052414780d50586384c5cd83c51bf901562388043000200bc8ff856928a215dc24481c900ca4ce49ca80b900a9019600081c900ca03147134065808600d48ff856928a201942388001005e15dc0ea8459039250e41cc8219004e0fac1ef842d01ea505c7368e2502920a3c06a82c3023e2e6c1e28df880cb11c40218001005e47fc2bb848908b207241cc805504320f7c07a8d5926f6390a02ac5f71ab626ac722402f818a38a2000c04323fe15a4a28803503aa1204244847108b20724a1c8055267208641f5802f004e10b4a0b814904ca0a3c06a82c317360004032806d20f63ddc78b83c51d8901b62b38cf10e2a008c1d44065818a3df2000c02f008600d40ea91ff0ad250e40e4845908e21224240945100aa08641f5842d282e0a3c013814905862e6c678826507be4ce42bb800100ca0144a3887d121b21f7440c942d20c63dac78682291d750196000802f008600d40ea91ff0ad250e40e4845908e21224240945100aa08641f5842d282e0a3c013814905862e6c678871515e50006a1c81c908b211c4244848103aa010c8ff856928a20154017803504320fac2169417051e009c0a482c3173603542b68577000200f46f18d8b1af20f146b5403d805a03cc3298035282e05241328047082a213c38387d10d7220d40a84001a672014482f90890bc603cca0487d101ae197428d8000805f50e40e4845908e2122424081d5008647fc2b4945100aa4ce42bb83990e7200bc03e803d00ca02fc028905f2112000407994090bc6197406b87d0805f1204a1c81c908b211c424481d5008647fc2b4945100aa4ce42bb806d005e1ce483d8ddb20fe3f947dd871702c24e1425f895c80db1ce499c91ff0aee0e6403280bf00a242247e180f322e501960738064807b50e40e4845908e2122424081d5008647fc2b4945100aa08641f493390aee00d403e803d00ca01b4002808528ed01b601689ab010e087c8b18df480cb4ce48ff857700a203cc03290631fb208dc4fe4065818a01947a2403d861e0b6422c8399017e014482f8ca521123fc4079802d0bc608dc14393250e2607ec0af815d032206543e887dd01ae195c01e81b30382217c3fb854b05e64004766804f1266458c17b92bb095e027451993b50d3500f601e806d2425035e41a87cf0872167424b89331d9902fe32980bf000a3f5c4908fed185203cca0485e30302082205fc8ad010b225c3ed913480fb1164017907b1bb641fc8298fe5046e00b42f182870e2e134c31781ce805f00bc02890591fd601960168287271900be38a8023005e41540e68fe6805f50243eb8807046e008c38a81f90fae220c340855f0aca01946d185bb005d01960118715050e4d6c03e8dc680ab01546e8906d20ce41a438a9409046e08d43e887d70faa3ed43ee8883100e21ec5d88fa100ca05d4143807d833e0d7a032c07d1d7a4004176827f0f263c3a02ac02323fe15ac2bb808507320154032805120ee03cc11b81f90e261f440cf88351fc602fca7987df21fe4144267914a817f47fc2b6947d017e414427788ae817f47fc2b480be80cb0e6404291ff0aee0154011871500ca07846ea40bfa72a02e64da80eb284101f617b827f23390196847808680ab008c83790731ba608dc0fc82090ca603cc38987d10fae1c5c99281e7106a220c5778439043605e497b87c10351010e0ea8481091211c422c81c928720e6484881d900aa01f48378e7520e634cc6e98c810af2155411b82890412194c07987d10e26464488187110e1620d40c9819902ba1aec21c849b092e21244228933034e070c75f80d700ca010c05c82a1017d01f603e8d3519b634e40ff8cc080fb03147ba8e270e2a03145908d8680ab0764244909103aa12042388459039250e499c821907be01f40fa821700a203cc0ce822100d2181c3d0868b00aa0232110c0c51ed5085e06284590732160438a80f51c4a2c846c241f5873229240fa8cd901ea33920fac0c51a0e29241cc80f51a5a07fc0fa40f58e2a194c2f184d1285a209440c88831076215c43c8679087610d428585110bf21a7c07a81eb24f501f6848839900fa29246a18cc51a8e2d1c3598cdf1a56502410480f30ca6178c0c0c7d10fb61c4438593250f9a20d40ae85970b3210e424d8847030101f603e86c51d0a357c7448e6b01e6194c2f1806927ee209441d8439092e24cc9468dfc80fb01f482f908927ee44342aa407da242194c14483990fa21f6440c88350f664fdc03e905b1b9208248c890ff220e46cc45483b725ed0766240848908e20724a1c81d91a76376c83f90671cfa40bc99c82190fa2414c1ef8b5083b350e422c8471091212040ea81d90392083410b81d7267239a46e382890eea15520ebcdd11ce6075c8364217a872072422c8471091212040ea81d9041a088410b8e72844350e40e4845908e2122424081d503b2083403485e30af2424410b8e8306f21c5410c83df079a20a441288190f52215c43c808d0a2603542a384250c4a17e210cc0810389085e11b840c841b33746988d4119864ce438a8237281234a43eb85e3110600bc2dd855e83ff08dc04341f599824ce465f41d19cea4ce473540dd8e0e056c06e41c983a207540fa81c913b62fa20e4c1f503920ffc07441f583a20ffc11641c983a2) (ReplayFast.packedGroup 6 0xd402b80a9014e45ec02c91fd007a090ca118043000247fc2b485770ad615b401681b1051e0d9c5f2842f00360d440a784cb0a820114908842517d20f5c2138ef8805b45ec10f82911a2600b405b9249061a071462a9132805b06442128be9005e109c016405780b247f401e807500e616d402b40659b163e0c7bf8e2b1eee15ec9c74059a3fa00f4a1180430002016403a80730b6a019452a832512890196927807300f201dc03a801523fa090c01a861b000211c424484ef23fe15a410e829923de31bc2128be9171231845c0901709c6026c0884059806a000405380a9218a493c23884ad0eaa4bb202bc2a714aa263a02ac4bb249d010e01e803523fa010c9da80a711ee01d403985b5249e12bc0d08a5502b1010e8be924f23fa00f412181b117ca01340db803508e212bc0218a55040e0bdc4da810d01960f82021c36d1eb900f6021917d23fe15a401a91fd13ca33c4301803c8087493c238942321ae00d48fe800100aa010ca1080a7015623dc4938057105619243ab813080af10945f4908f06de0b3c77c4043a3fe15dc9278459032245ec02b842517d2423c021903f06da0c6202bc37d105501568ff8577249e11c422c942321ae00d430d91fd0002053486f805500ae4be4415877f1b61015e0c88739084a2fa4017908f0085015686f81910e72056c95490ad04ca109c062811480870b3c016403d86fa3b1c97690ac805f2f8c81f402d9cea374c9c79066805303241fb832c803f005c22940059b2e040c7e34001800a015c000946d003e4b6c11889f8803f50e40008057003e0154002946d0c92508c0be8be9058633ba002c0550052007c8ff856928a215dc9278459284600d402b90d7005e0004a1c933904320fac0328005085a505c0a48265051e0b0c5cd802d0ca600f47458d631cde385c70080f3004201c201ed4390002015c00f90d7005e00d48ff856928a2508c92784590aee00a402a933900ca001410c83eb085a505c132828f02920b0c5cd802d1d9e00f40118de91b1e35ec0218d6c805b3b3c747908d1f123c8c768802300850016002908b00a23fdc0cf8058800b001401680671ac6067c7434067800a00b432987390046019c27089910fa205141ae883501e6037499240679d9e08dc0279087124e0442032c191004e016401680059c9a3fcc11b8004805b00b46f48d63028a008c0f0402d805a4dec743402d81e600b438989ab046e421a02cce8f211a014411b938e80ab007c8ff856928a215ac92784af01020eb40678055082a23dc9db8429004e0a44066937c800b3fbc0a3800480ab020400f91ff0ad2493c25783ad019e0054a28856b284600d486b8623136a19142ad914b03d900a60178001018a3dea00fc05721ae00bc000802928aa1204007838f110e449c2b48d3f1d02377c8409451075a502425187d90f4e019c02a861500b24ce41f5806520ae3fa4034819b003e3dea02cc0592101019e2a98059878641aa02ac001005e015c014848128aa003c0088887224e0e3c2b58569075a420474094090faa1fbc11b8d3f1ef6036402a80590532034431082d10c6a41ac2128047092603f202cc25f040a1eec2994055a0163dea021c03f053604ea014c05721ae00bc00094390052010c84290811d0208dc02a405783aa482202ace811a7e377c235819d1e061f643d987a70232016c55c4043910e122400094390052010c01781d512663b3c06280528087221c0ea848908b200a401780012872125c02a80431a9208dc02b4043a87200040178029110e116424481d5092e015484884b3095e019c036806909a20164028804301e6067481f860712ca1e8402d808c80b31344034865300b210d441c882307960f7c10181c51bad01b68309065046e0892033d439000200a444384590912125c0ea80552672221c22c8067221e4232033c0c51b1e016632980f300b248f202acce31ac63a3c0798653087220fc3da8bac80873534028819d133100a6017800128723514743908b20fa221c3298459091207546f2908701e600a424b8165087100a60798e87005224cc7658ec9007e3c0c3e8883500ce1e2c5778f1d00d2133c1a3905c805f1274238844a80030724a1c8001249e0e3c1c88887224e493490490910ad2003c1ef83ad093a010c02a802f031a01b46888d311a7a33fc38b9339046e18bc26985e31a5101b6926924f031a221c017912707be0a5c0d7806d267241a4076864911e23db2036c29709c63d9202ad4390392000492788872412449c1ef838f0ad20e4400783ad093a010c2519451002215ac2bb924d00aa3374739933907d60fa4734806509d60de473e89990e2a4354570826504ee0dac1304055a8720724000924f110e449c1ef838f0ad20e4400783ad093a128ca288011249a01b469881af20964e541f7807d186a015203ecd31030e075c833406da8720724000924f110e482489383df071e15a41c8800f075a127402184a328a2493499c83eb07d201940368289035e41546e390530aaa11ac3ba406d9a7a09ac27f820c80cb154c02ac61f0369010e741908320da35042aa93390fa22d4482c402f99ba3a0c6ae8e731c8e4ce40498e68800350e4000802f018a38c2017c1c90902000402a81d10bc607547428471005e194c22c8e2b001a18bc0218e490e2e0d0a021c481000238ac0e48e750432)))) (q (q (ReplayFast.packedGroup 6 0x402bc0571b0e3dbc2358055043e0f2202bc05700d9019602a804300b3090ca7e8b8080af015400180571eea1b542c6815525c9015e8648f4b008611d47b7846700ae05b4370863680ab010c02a845900b201949048ede80cb169424e931f074e005c229856d0cd63a5c624866880b3015402c8d87170201947ba846d00023d2a032c0430356004c30d902080b33dc402a8459008601647a585e702e1015602a8d8700ca40d401b8f711c4e01a479880710c363dd2038c57f0086093435f87d711064c3c1dd8f2724663d5a034c0551b0e019481a803700c2010a032c0551b0e432402b80551b0e432402186e11dbe3a5c7fd4055808601940ad81611e62015437080690b4a12741d384cb049e1762034c06502c23cc402a86e100863b7c238933f091a03b410a86a680ab3dc40b880691e4e010c24e8f7100ca0584798815b1c4e01542bf8883206a11c426486b90db24c3c7ba4069808612748df847120690196010804300aa1ec408d80f11e4e01947b89035077611c485b8f5680cb01a4021802100aa1ec408d80f11e4e19bc077807100ca010c2388ede80e3169424e92230aea115c57183d302e501a601080550f62389c08d80f11e4e010c034849d237e11c42378f4b00ae3dbc8b1821505e101a67ab83bb1ee2163c76f406593d2450410a82f7054901563eb80431c4e01547ba84730cc6019c2c894091ee21b549cc85d90d22004c05982b12925015671387d700863c0c8478215054a1b8424694fd1dbd010e02180551eea121c22c8065211e0f22032c04300aa3dd4243806480ab010c0348e27049a3cc402a84891b0e3c0c10f908f042a1b8424640559eda194c339804300e201546c34071890a3dbc7138f4b00461e547b940698fb2205402184591c4e008c2c4806907163d2a034c58900461f5c44187d90f661f4441a8f6d0ca6010c22c84890902361c9c88f6e80873db40218f750ca6389c011858900d2361c079846500e21f443ec87d7106a1ecc44190ff023a3aa426781910a021c242988f6e80e301a46c38e2700863dd41268f031e62087c84782150dc2123402a406980d201b67b890d7204501a60218f6d1eea43247a5846114fd011614491e28087010c7988f6d1c4e0a940348d8700da432436a858d1e96176c79394dd0fa21fc416d82ef008a3a6a036c059219e3d2a034ce270086043c04192091ee20eec0008f56808701a47b681551b0e008423180f308be3d2c7b7859124124f2484a83c71ee233f402182011e4e389c8478b1d042215fc3e887d923961e9c19891f5192a3d8c872937700024ad2034c069042a0114847406980d2361c867806680d33db4079802100d23cc40b0811b0f621f5c0368f712812389a036d20900c901a67b680691e9601b49048f7080db01a47a58e270b2215fc9c79095008501a61c48067a06a01960608ede80b30e248104057854a0f22021ccfd021e010c0cd8f6f27923cea02acf6d1eea3d2c02a8f4b08c60f2202ac0f300be03da028c69521a20142022c5a70165010e0f48cfc807b15bc2b5816a805700ac3218043070d00ae2c7838f007a12ec02191d1007a171c212806f038a163c1c98011001e01141d694e70db61b340154045a7ba00f2004c69f001100f601e80438b1e0e4c00891fd0dc205ac9b185a1008643bca1c841d084a01140298293294a156432d4053a3fa163c1c986e102d61684021856f26c643bc0088196808b010c3709439083a52c2021c003019247f40218297031a0eba021c58f0dc205ac321843301924d8c1c9801123fa010c14988bf2949010e2c786e102d6190c21983930006032400891fd2522400c056403d8b1e4b92017d3751e0500b60149209000250e41c8816f071e062c009856d08a611543248be9096a02f4016802f0cee0f542078afa805f244c2078ade805b0f542078afc805300a4016848108e2000430a92a107f6076c0178619229219240ed84f10eb6077c00085c900c636c2017c001005a18541fd83f51e2615bc2b585ed005e19a40b5402f8c9200b6016822d003603a2016c22d17d100a61168202803747f400d882d0255001600091fd003600a441688e3005a00d430d90d72846493c22c8471000a00bc04c92d7008e00d426590c5161500be06494ed1a2900b6014801b105a03248fe88e319de011c000802d038a00bc96b8dff062100be8ff856b22960cf2016c0c5170100160028fbc8053465c00dc01b00520154a4380350c36027406491fd0002493c25785bd018a0e6a014d423005200d430d802d238a2e244a4402da3fa000401688db007900b601480350c36006c04e91fd0142025c0c184e3005a52342a88bbb1d860f5c8478f6f08e227ea016c01b006a186c050809d09c600a40c18191019247f486b91ff249e17fc2b4845908e2180c6788d1500a60192014c0350c36006c04e804723fa00a402a832f22fa37cc8ff942301c615a4021802f005a180c5554043812e430c4da402f813a27943fa802e805300d430d801b019247f4000802923fe508c2b5914b228e2e24213803d818a235a017c0c51fbd00a601a801b291a00b4000801b07ee00d430d809d019200f420380290142138c68a8f728053000400d80350c3602748ff91fd0ad200bc2978028807b47f4101908e805f0b3c27c8cf0805b45ec5d482828037493c244847108b2) (ReplayFast.packedGroup 6 0x14d4037817b08ce09ec133807f00e242e4956825c80e30ab4099812f0f721b0c038838c80ff1b8401585d9063a012c1be802f083a4d84901803d0c1242e41a08133025e077412f82df253212bc211407d8dc2012c015802f083a00e42ec407380561b84025802f083a4de201cc3291e2900be15e812c8057012c3708003005607c4319402b800601cc015804b0dc200f403e808102f6020c02580c90056138c017807f0dc200f403e808102f6190405d830905a60ce4042896b0a6a54842a981d3007211b494d813f02b63822042c7cb26ca40c471586f7101d01fe20c93651e9d00be02586e1007a00ac03e808102f6138c064808305a60ce403f8e211e4a10647aa8f53116619543e5802f1b0101fe025802b00fa0204370803d02f6020c7ea84e30c4a009469b8f6100fe3ea2041c2a90b29020644782b680ff15943ca407d8006032403e900300fe02ac0269018804f0adc60d85a5004d01fe02580c900fa400c0c7936500561b8403184cd0996125424e82b680fb000c064804b0dc200f40bd868d0b6a406203ac04d015501ce06480ac809749a4025402d87fe00b2038c4bd22d901be13283dc80db03248a3406b81be227202bcb2b19ed00a604488fe803b1e240028386802700ac904921b0052015a008c265018a00dc019801d00260044007806f00e601ac14b829302da548403e859300da01c470c832723be01d47108f531ea201fc7058715011618941218d4b142501d68f1807480fb00cc037829700d601f4001823f00e6107401e80c52a420044a72929928d201da03fce211ea61c548278f2480ef108c03b407d80de01ac039841d02da4062038c21f19e20cbc13c836106fa0bf459481dd24ca0aa40384077a13e010a035c06f02da0cac035901880e70554037c06f00ee011c03980c5232e01ee5f48425008501de8cb8c85292201bc10f8265026611640628037090a236c8ef406f801e01bc471822b024a4dca037c06f006e031403b857d04ca00cc00e80131e6622dc8108ef300ea07dc3e8881900f6252c472866505c6082c18583df07c62a2435f808f27ee3d9a03dc077018a00dc779807b12da0c1a03dc0c500ee00dc81083ff1e6601bc019829304920a5c1888127190a0d848cb815280df01dc062803700663bcc03d94ab00dd01ee008800f019a31a41d640778066352c01982972372031401b800f0daa27c403b806f263a2df48f284f280ef031401b8011001e48b40dd89e909e64c7c15940759c420f0471640738006091a038c21329020a72037c4b916c101b601994aa80cf04e485780671c5e2e4c7a9406780ce2e4c4278f4906ee33ea033cccf1c4a3884a6d919480bf011c38f404ba2fa109401ac37f000b00148be803515090016002804b00ce017c1be806d151216eca128a890eda0c744ef8a5e80bf4ba40bb4005809600145d4806f25d2017a037c035000a2ea4037917d155d01be033804b000a2ea41be806d15121dc42dd805f063a277c536406781922a1a025c047129d00d6023894f006a2a240f780c9061e03140df8a86806b0014a6b8361189a4ba45d48047019200d44ad895d125225342058dc50a0e07ac070403583de00d4052804b00ce15cc02fc05f13e1019e02f89808097017c4f14035934a29ec09a8ab0800b00d400292e9064202444e24005800a03249b0841d23f60af48bc4005806a0014187806f00ce0c7412181fd0095019e2718066800b00d48be878900da0014037c0471cf501b6064841d057a030c136403b8e3a2892002c005258e44fc4f2878922fa0c7401d82430a821d643264005a90e00d400289c704864abc0628ef280cf011c06489cd126a27444e781ef037d00d6023806700de00d4038832e806b01bc03a806d00ee01ec0338265008e0cbc01a8c8d225a2d3201ac07504ca01b403d804700de019c197807f20560df406485d900ee0cfc29281a121860bf40ab803519e234544978fb280df019c039406d80ce01d413280c9031a4e8489f82cb0de20eac1b8916f1f9e16f2033c06701da149c033c26500da16cc1218075063a129c07280771ff20274195804700ce132c8be878920561c0c2a1839f0d6d019e132800d00ea0cac036831d0b66090c253809d01ca01dc7fc8047019201bc9a084cd038a11cc276834707fa013c25284a311f22eec15c877d00ce05fc7c0406fa2fa1e2425785430d2d01b6195809d00da0df403e806f22dd01f6195809d00fa01b60649179025a01b203ec09d00ea099403d80af00ee0cac18e821f001a0df4815806f04863e147168f291ff20e7c01187030a863bfc35b86970fa2125c22c88352636127c7bc406f819201ba03ac0c90fca0df403a809d063a0cac03e898500df01bc15e826c80fb16cc121919d088101d606480730bb216f44c2407384ca0c8404889e480e30c8418e80c90bb216f4036c00d04a23d02034c3ff0051019e4e085bb105d0196062804280b31a4c78140558e2a133c285404380aa010c03290c91dbd010e021805500ae0194024c46f093a4e9c26e8ffb0ae2514498f80491cb240da02ac06700aa010c036805880cf361c7138055043e3d2c81a94dd0fb2205403391091ee9019e02a800301a6015e02a80571eea019c12380030daa1634972406780ae3dd403380571eea1b64021859108f5015e02b8069170201b6a8d804280d3)) (q (ReplayFast.packedGroup 6 0x1f4440c848b005e161400d8f490bc6042c20683cf0c0206440f284cf0e1214b200dc02f1ea23cbc3ee83bb1e8e4ee41f1830b1d3242ac01f812305de3c92009cd07005e004a003c0010512006c003896b0027433c45b40078286006c000828904aa008c339801d00ae091c4f78013000e17d401b83f300be0cd200ec00100364b2c0c682892a4214d400e9409000e1f5c2df888319fe1174039401d80961fa200dc02f2192001c4b54009a1ae001e00085810036008c0038f4f0e2a00247a4806326b63b541438419012a3ce2004c01d0002006c0038f4f0e2a008c2c0867300c63b540128cfb0832448444287d10faa15842b285e10bbe1e3443d90252a0a1dc41ff8bdf21ca4d441ef8f470776010400483a0803b000400d80071e9e1c5401185810ce6010c0318ed5003a009604a8739151500760358078800f001c008c1430039001e000801b004a33ec89087d711061f643d3879f0fa21fc4009841909ee1604087804301b622341e18db922523d440038edf00923d34329806d00220a5ca90805f00563cbc79291c3022601fc0b18313031219ea012c0230002160407d81b9010a010c03b8f4904ca178c0fd8eb70fa21f5440c887b236e3ce404a8ed50806459a00dc14300360efc05180428037004c53f81430ce6119c15983bf23123d6c005804280271164244848508ea004c012801b011e09945c9401b800216041c58b9310260a2429a8883073a33fa009c0010b0219cc7a78f4d00461c54329809d0d023cbc44b87db00fa1064018803304ca023496787e48003004c0008f528027050c0098389077e0f0469b80431f0a00bc0058f891ef611847178143004a00bc7c485870716205c3ed824d1e6a4c24013821f04ca478a009c143003600047a980131f0a00bc1258e2f2612087c4074013930e00060098f85077600047af401b828601bc6c78f3502c238bc11980471f0a0a7c1dd83c31ebe010c00d801d1a0a3e040508059033a3dec7c480750421011e0a18f351c5e08cc0378d8f005e163c7c492e50d72011ca8d8f7a80df050c79a8d8f1ea634dc4c383bf1f0a010c71784211ef653f433e849d000a01bc12083e90b6215646a740a38aa60012034c069241101361ff804d020900b60169020812f0cac04b405188b20142049c035012500660188018814308cc0a5400380060692005c475001501ce67a80731a01027e0668b5c81032a742078080813b43c47108f550d024c44126409796fa025a010c0250046008203dc3bf00850016002807a80ef001403b406f800a01ba04dc0051e2902660029436812f001480c402d800a00b200cc0050031025600287ca812700140844091800a083a047c00502510236002818e811700147884089800a4a2a043c0051325021600294f8810700140534081800a240a03cc00511fd01c6002841e80db00144764065800a247a031c27300e21e4a015cf2f04663882014c08314fd007600e93788007200c0148003005e39c401582c7200606341b281ca8053000c01784e300c600ac064917b058e184c308868702661cfc0148cb48007000c1638615249244c416a86488007018c001402b900600aa027c58310522204027404b806e012a02cc19d08d616bc78140478b120162002c005232e0074023922f0405013e00e93f729aa447a023c065003b0014023801d048e2792023c01d000a238a00ec13d0192176400e8047099a021c04282410ad60e1c3ab801d008e032402789cb29fa17348a594e8809f021c04282410b1a15ac1c387570ea653b41bf8081003a011c06481c51396031c0d184950996013c1cb8079172e431404f87ea809f00740de852f00da13d4a20804f2472514a043c02f01390216064800505c1020e55d894e8103006c00e89ca80ff03e416e405f80be4fba03ec58503f501de461894680eb03bc0d540738e2a2ec201ac03903e500860108d54805f00bc002803506fd00be01a917d24da49a40174071a25e07ea030c05d13d1017e01c87e080a31c240284053808e01d200fc49d003e4c7a026d5170405000e00180c92031012e07f848912ee00e409b40298052266201ac6d5016624dc2d185a102cd00c60dc8039006a0134025803124b6131c3708052806300c4264404b809a00d401c84c9006601340dc86d900c2028400d84e300be4bc4080804a80bf0184026803300bd01be1f5841e80c301840dc86df0ab6107c36c86e1003600cc0268039022e1c7c1f5825314fd0186026803500721312026c0050252026c1408489006a00e453b92e3099610943708bca806b06dc0268061006a04a2030c15500c202740584061809a00e4933405380621922026c03300c206dc051809b00724b8c6268385099a1d5414084ac80970acc53f403982da52440b680390242049c0b481ad0342011c06584e3009a403c03b403982da0dfa017cbe900c900ae06486ee804f1b84025802b005e10742ec8039004e01cc8bd86e1009600ac017841d0baa1b84025802b005e2e2420e803d084a156430483410e61009e370804b005600bc20e93790dc200ac2ec832900a601f4370804b005600bc20e85d9043e00f41be806f031e01c404a83750c12009a038c0950eba1d84006903106ea2e340d882af101e3024134406f8dc200ac2ec831d00960df4029807d001a00bc20e821f240600f44b584192006) (q (ReplayFast.packedGroup 4 0x1489d4001818a0002002c015001a001400b8007001a29fc133801912d611ac29a80110001006600e8695002e001c1338a7f00321cbc29a84692696106200bc26500a6005a00cc017031a099402940078072001c132818d01121f92003c265013205a4132801f2006001c31c803d00321a92003c00d000e333c0b68cd1007209940a08bdd012100660bd80191cb1007e5be8014803b130400b4019855202d200bc00d001500564a7800f80b601e2004c06500ba27c2000c043005a010c0268023000200bc02180090dc2196400c821f00d23b7c7708107004207e43ec8859001e007c51c801c801f00f400c8459095e4c74571800f002a005c1ef880f08b20094291851501060f6c20c8066804b3d5422c854700023d3c02a91648047465c0268042803b050c040401b828605fa00cc14326c1004e0a18070800b050c25e80048017050c0024009a19203140058009020d002e06290c9000e041a004c093006a0024045803319d2021a004c019000f002400380010026006c86b8f55041601ec0a1800b043e08cc9848f368017050c86b8f5522560c9c3ed8f6100160acc2a981e3009e3daa00dc155219e00bc8108143000200bc471912b0fb6091c4f78007003601141e08ef30cfe3de422d8f7f0aa6078c0278f668037000489587d510f6) (ReplayFast.packedGroup 3 0x403c8003000a016c4a94005800a49440054005800601e400080608007002c25e801480030014005800700062a24007800124a20032000c00b00060024009800b000e2a240c285bb21a2001400184590d2a00044c086390a120042009c05d00f1001600580c5000e000c22c8695000a4b8c01d801b1f1100462a9908880170314005400d92ba116409986b900520142003c789012e0e1a001c0010aa645f43bd8003096e0004008800d22f60cec1b7831f0652004c04f86fa800700341b78003000d0046008836f000a026a008c00d06de0ca40e3800511f500363bd8386800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35607 : (runProg 6 (evenMask 217) (s35607,get4 s35607 0) p35607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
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
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h80 h82 h88 h90 h96 h100 h102 h108 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7738,(R u1 Z3 1)⟩,⟨Z935,(R (R Z5281 u38 38) u102 102),Z935,Z935⟩,⟨(R u36 Z2035 36),Z6412,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2778 u38 38),(R (R Z7186 u82 82) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R Z7840 u118 118),(R u65 Z238 65)⟩,⟨Z1091,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z1091,Z1091⟩,⟨(R u108 Z2173 108),Z6637,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2990 u26 26),(R (R Z7281 u82 82) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4818 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z5817,Z1381,Z1381⟩,⟨Z2358,(R Z6955 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z7459 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5059 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6156,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2546 49),(R Z7085 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3661,Z7765,(R u4 (R u1 Z37 1) 4)⟩,⟨Z971,(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),Z971,Z971⟩,⟨(R Z2080 u102 102),Z6484,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7205 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨Z1148,(R (R Z5572 u26 26) u90 90),Z1148,Z1148⟩,⟨(R u108 Z2219 108),(R Z6695 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3025 63),(R Z7319 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z486,Z4891,Z486,Z486⟩,⟨(R u96 Z1427 96),Z5942,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2386,Z7002,Z2386,Z2386⟩,⟨Z3203,Z7487,Z3203,Z3203⟩⟩,⟨⟨Z691,(R (R Z5110 u26 26) u90 90),Z691,Z691⟩,⟨(R Z1791 u33 33),(R Z6203 u82 82),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2621 113),Z7121,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z7612,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3716,(R Z7792 u118 118),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5388 u38 38) u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2112,Z6556,Z2112,Z2112⟩,⟨Z2891,(R Z7239 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z328 79),Z4735,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1189,(R (R Z5673 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u108 Z2287 108),Z6894,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3092 u44 44),Z7380,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4952 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1482,Z6071,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7026,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7519 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z719 u80 80),Z5187,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u36 (R u4 Z1834 4) 36),Z6271,(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨Z2669,(R Z7143 u118 118),Z2669,Z2669⟩,⟨Z3454,(R Z7683 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3759,(R Z7815 u118 118),(R u4 Z162 4)⟩,⟨(R Z1074 u81 81),(R (R Z5513 u26 26) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2144,Z6592,Z2144,Z2144⟩,⟨(R u113 Z2943 113),(R Z7261 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z377,Z4777,Z377,Z377⟩,⟨Z1277,(R (R Z5801 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2330,(R Z6914 u82 82),Z2330,Z2330⟩,⟨(R u108 Z3117 108),(R (R Z7409 u88 88) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u4 Z579 4),(R (R Z5021 u38 38) u102 102),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u96 Z1528 96),(R Z6116 u88 88),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2514 49),(R Z7050 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z7538 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5222 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2002,(R Z6363 u88 88),Z2002,Z2002⟩,⟨(R u49 Z2705 49),Z7162,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3517,(R Z7716 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7745,(R u1 Z9 1)⟩,⟨Z949,Z5285,Z949,Z949⟩,⟨Z2040,Z6428,Z2040,Z2040⟩,⟨(R u63 Z2814 63),(R Z7192 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,Z3828,Z7850,Z261⟩,⟨Z1095,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z1095,Z1095⟩,⟨(R u108 Z2177 108),Z6644,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3002,(R Z7289 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4822 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1390 u95 95),Z5830,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2367,Z6964,Z2367,Z2367⟩,⟨Z3177,Z7465,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5074 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z6164 u118 118),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z7089 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7566 u88 88) u118 118),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7770,(R u1 Z41 1)⟩,⟨Z977,(R (R Z5335 u26 26) u90 90),Z977,Z977⟩,⟨Z2084,Z6517,Z2084,Z2084⟩,⟨Z2863,(R (R Z7209 u82 82) u88 88),Z2863,Z2863⟩⟩,⟨⟨(R Z296 u102 102),Z3873,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1167,(R (R Z5578 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2229,(R Z6703 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3050 127),Z7350,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z498,(R (R Z4907 u26 26) u90 90),Z498,Z498⟩,⟨(R u96 Z1437 96),(R Z6036 u82 82),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R Z2395 u102 102),Z7010,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3215,(R Z7498 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z695,Z5124,Z695,Z695⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6212 u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2632 113),(R Z7126 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R Z7628 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R Z7796 u118 118),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z5418 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2121,(R Z6564 u118 118),Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7244 u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4749,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1198,Z5698,Z1198,Z1198⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6899 u118 118),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3097 u44 44),Z7392,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4965,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1493,Z6087,Z1493,Z1493⟩,⟨(R Z2475 u44 44),(R Z7034 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3241 63),(R Z7523 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z730 15),Z5200,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6283,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2684,Z7148,Z2684,Z2684⟩,⟨Z3463,Z7688,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3763,Z7820,(R u1 Z201 1)⟩,⟨Z1078,(R (R Z5517 u26 26) u90 90),Z1078,Z1078⟩,⟨Z2154,Z6600,Z2154,Z2154⟩,⟨(R u113 Z2953 113),(R Z7266 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4785 u26 26) u90 90),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5805 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2340,Z6931,Z2340,Z2340⟩,⟨(R u63 Z3126 63),Z7426,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z5026 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1535,Z6131,Z1535,Z1535⟩,⟨(R u113 Z2525 113),Z7062,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R (R Z7544 u88 88) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5228 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2009,(R Z6372 u88 88),Z2009,Z2009⟩,⟨(R u113 Z2738 113),(R Z7170 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z7721 u118 118),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7752 u118 118),(R u65 Z20 65)⟩,⟨Z960,Z5307,Z960,Z960⟩,⟨(R Z2054 u38 38),(R Z6444 u118 118),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7196 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3842,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5561 u26 26) u90 90),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2181,Z6660,Z2181,Z2181⟩,⟨Z3012,Z7297,Z3012,Z3012⟩⟩,⟨⟨Z460,(R (R Z4868 u38 38) u102 102),Z460,Z460⟩,⟨Z1403,Z5843,Z1403,Z1403⟩,⟨(R Z2373 u38 38),Z6986,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3188,Z7470,Z3188,Z3188⟩⟩,⟨⟨Z671,Z5087,Z671,Z671⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6175 u82 82),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2575 113),(R Z7094 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,Z7587,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,Z7776,(R u1 Z45 1)⟩,⟨Z983,(R (R Z5343 u38 38) u102 102),Z983,Z983⟩,⟨Z2096,Z6536,Z2096,Z2096⟩,⟨Z2874,(R (R Z7214 u82 82) u88 88),Z2874,Z2874⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5585 u26 26) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2271 108),(R Z6712 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3061 127),Z7358,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z507,Z4918,Z507,Z507⟩,⟨Z1447,Z6051,Z1447,Z1447⟩,⟨(R Z2399 u102 102),Z7016,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3224 u118 118),(R Z7505 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z705,(R (R Z5160 u38 38) u102 102),Z705,Z705⟩,⟨(R u36 Z1819 36),(R Z6224 u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2636 113),Z7133,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R Z7632 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3741,Z7802,(R Z139 u68 68)⟩,⟨Z1051,(R (R Z5425 u26 26) u90 90),Z1051,Z1051⟩,⟨(R Z2131 u97 97),Z6572,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2912,(R Z7250 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4754 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1205,(R (R Z5792 u38 38) u102 102),Z1205,Z1205⟩,⟨Z2300,(R Z6905 u82 82),Z2300,Z2300⟩,⟨(R u108 Z3107 108),(R Z7397 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4971 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u95 95),Z6097,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2479 u44 44),(R (R Z7039 u82 82) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7528 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z5206,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1897 u33 33),Z6311,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2694 u100 100),Z7152,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3488,Z7701,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3771,(R Z7828 u118 118),(R u1 Z213 1)⟩,⟨Z1082,(R (R Z5524 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u108 Z2164 108),Z6615,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2961,(R Z7271 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4796,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,(R (R Z5809 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2344,(R Z6944 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3139 63),Z7445,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z618,Z5047,Z618,Z618⟩,⟨(R u96 Z1542 96),Z6137,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2531 113),(R Z7068 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z7549 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5234 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2016,(R Z6387 u88 88),Z2016,Z2016⟩,⟨(R u113 Z2745 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,Z7729,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7757 u118 118),(R u65 Z28 65)⟩,⟨(R Z966 u81 81),Z5314,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2076,Z6456,Z2076,Z2076⟩,⟨(R u127 Z2846 127),(R Z7201 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨Z1129,(R (R Z5566 u26 26) u90 90),Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z6668 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3016 u90 90),(R Z7310 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4872 u38 38) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1418 u26 26),Z5863,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2378,Z6994,Z2378,Z2378⟩,⟨Z3196,Z7476,Z3196,Z3196⟩⟩,⟨⟨Z682,(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),Z682,Z682⟩,⟨Z1765,(R Z6195 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2596 49),Z7117,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z7603 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3701,Z7781,(R (R Z87 u68 68) u82 82)⟩,⟨(R u4 Z987 4),(R (R Z5384 u38 38) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2107 u33 33),Z6544,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2880,(R Z7234 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1183,Z5628,Z1183,Z1183⟩,⟨(R u108 Z2278 108),Z6890,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3071,(R Z7368 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z511 u90 90),Z4934,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1478,Z6063,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7021,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u118 118),(R Z7512 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z715,(R (R Z5164 u38 38) u102 102),Z715,Z715⟩,⟨(R u36 (R u4 Z1825 4) 36),Z6244,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨Z2658,Z7137,Z2658,Z2658⟩,⟨Z3433,(R Z7671 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3747,Z7807,(R u4 Z158 4)⟩,⟨Z1063,(R (R Z5474 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2136,Z6580,Z2136,Z2136⟩,⟨(R u49 Z2929 49),(R (R Z7255 u82 82) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u4 Z365 4),Z4768,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1235,(R (R Z5796 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2326,(R Z6909 u82 82),Z2326,Z2326⟩,⟨(R u108 Z3113 108),(R Z7403 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z562,(R (R Z4975 u26 26) u90 90),Z562,Z562⟩,⟨Z1509,Z6108,Z1509,Z1509⟩,⟨(R u108 Z2497 108),(R Z7045 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3251 127),(R Z7533 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5213 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6340,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2698 u100 100),Z7157,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3495,Z7711,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3810,(R Z7832 u118 118),(R u65 Z227 65)⟩,⟨Z1087,(R (R Z5528 u26 26) u90 90),Z1087,Z1087⟩,⟨Z2169,(R Z6623 u118 118),Z2169,Z2169⟩,⟨Z2986,(R (R Z7276 u82 82) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),Z4810,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R (R Z5813 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2349,(R Z6948 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3153 127),(R Z7451 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5054,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6144,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z7078,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7554 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5277 u38 38) u102 102),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2027,(R (R Z6396 u88 88) u118 118),Z2027,Z2027⟩,⟨(R Z2774 u38 38),(R Z7180 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3578,Z7733,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R Z7739 u118 118),(R u1 Z4 1)⟩,⟨(R Z940 u17 17),(R (R Z5282 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u36 Z2036 36),Z6415,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2779 u38 38),(R (R Z7188 u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7841,(R u65 Z239 65)⟩,⟨Z1092,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z1092,Z1092⟩,⟨(R u108 Z2174 108),Z6639,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2991 u26 26),(R Z7282 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4819 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z5818,Z1382,Z1382⟩,⟨Z2360,(R Z6956 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z7460,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5064 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z6159,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2547 49),(R Z7086 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7563 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3665,(R Z7766 u118 118),(R u4 (R u1 Z38 1) 4)⟩,⟨Z972,(R (R Z5332 u26 26) u90 90),Z972,Z972⟩,⟨(R Z2081 u100 100),(R Z6487 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,(R (R Z7206 u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1153,(R (R Z5573 u26 26) u90 90),Z1153,Z1153⟩,⟨(R u108 Z2223 108),(R Z6696 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3036 63),Z7331,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z489,Z4894,Z489,Z489⟩,⟨Z1428,Z6031,Z1428,Z1428⟩,⟨Z2387,Z7006,Z2387,Z2387⟩,⟨Z3209,(R Z7488 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z692,(R (R Z5111 u26 26) u90 90),Z692,Z692⟩,⟨Z1808,(R Z6204 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z7122,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,Z7793,(R u1 Z100 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R Z5389 u38 38) u102 102),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2113,Z6559,Z2113,Z2113⟩,⟨Z2902,(R Z7240 u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4737 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1192,(R (R Z5674 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6895,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3094 u44 44),Z7382,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),Z4954,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1483,Z6075,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7031,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z720 u80 80),Z5193,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u36 (R u4 Z1837 4) 36),Z6272,(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨Z2678,Z7144,Z2678,Z2678⟩,⟨Z3456,Z7684,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3760,Z7816,Z194⟩,⟨(R Z1075 u81 81),(R (R Z5514 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2145,(R Z6595 u118 118),Z2145,Z2145⟩,⟨(R u113 Z2946 113),(R Z7262 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z383,Z4780,Z383,Z383⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5802 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2331,(R (R Z6915 u82 82) u118 118),Z2331,Z2331⟩,⟨Z3119,Z7415,Z3119,Z3119⟩⟩,⟨⟨(R u4 Z582 4),(R (R Z5023 u38 38) u102 102),(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u96 Z1529 96),Z6119,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2515 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R Z7539 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5223 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2004,(R Z6364 u88 88),Z2004,Z2004⟩,⟨(R u49 Z2706 49),Z7167,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3527,Z7717,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7747,(R u1 Z12 1)⟩,⟨Z950,Z5289,Z950,Z950⟩,⟨(R u36 Z2047 36),Z6436,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2815 63),(R Z7193 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z268,Z3829,(R Z7851 u118 118),Z268⟩,⟨Z1096,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z1096,Z1096⟩,⟨(R u108 Z2178 108),(R Z6647 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3003,(R (R Z7290 u82 82) u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4823 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1392 u95 95),Z5831,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2369 u38 38),Z6970,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3182,(R Z7466 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),Z5075,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6167,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2551 49),(R Z7091 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7773,(R u1 Z42 1)⟩,⟨(R u4 Z978 4),(R (R Z5336 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2086,Z6519,Z2086,Z2086⟩,⟨Z2870,(R (R Z7211 u82 82) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z297 u102 102),Z3874,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1168,(R (R Z5580 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2230,(R Z6704 u118 118),Z2230,Z2230⟩,⟨(R u127 Z3051 127),Z7353,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z500,(R (R Z4912 u38 38) u102 102),Z500,Z500⟩,⟨(R u96 Z1438 96),Z6040,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2396 u102 102),Z7012,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3216,(R (R Z7499 u88 88) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z702,(R (R Z5157 u38 38) u102 102),Z702,Z702⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6219 u82 82),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2633 113),Z7128,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3382,Z7629,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7797,(R u65 Z128 65)⟩,⟨Z1025,(R (R Z5419 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2122,Z6567,Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7245 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4750,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1201,(R (R Z5789 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6900,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3100 108),(R Z7393 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4966 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1494 u95 95),Z6088,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2476 u44 44),Z7035,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3242 63),(R Z7524 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z731 15),Z5202,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6288 u118 118),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2686,Z7149,Z2686,Z2686⟩,⟨Z3464,Z7694,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3764,(R Z7821 u118 118),(R u1 Z206 1)⟩,⟨Z1079,(R (R Z5518 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2155,Z6603,Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R Z7268 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z4786,(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R Z1287 u81 81),(R (R Z5806 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2341,(R Z6932 u88 88),Z2341,Z2341⟩,⟨(R u63 Z3127 63),(R Z7432 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5028 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1536,Z6132,Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z7064,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z7545 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5229 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2010,(R Z6375 u88 88),Z2010,Z2010⟩,⟨(R u113 Z2739 113),Z7171,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3545,Z7722,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7753,(R u65 Z21 65)⟩,⟨Z961,Z5311,Z961,Z961⟩,⟨Z2064,Z6445,Z2064,Z2064⟩,⟨(R u127 Z2837 127),(R Z7198 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3847,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R Z5562 u26 26) u90 90),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2182,Z6663,Z2182,Z2182⟩,⟨(R Z3013 u90 90),Z7298,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z472,(R (R Z4869 u38 38) u102 102),Z472,Z472⟩,⟨Z1404,Z5844,Z1404,Z1404⟩,⟨(R Z2374 u38 38),(R Z6990 u118 118),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3189,Z7471,Z3189,Z3189⟩⟩,⟨⟨Z676,(R (R Z5093 u38 38) u102 102),Z676,Z676⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6176 u82 82),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7105 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3323,Z7591,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,Z7778,(R u65 Z66 65)⟩,⟨(R u4 Z984 4),Z5348,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2102,Z6539,Z2102,Z2102⟩,⟨Z2875,(R (R Z7225 u82 82) u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z302 15),Z3881,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5590,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2272 108),(R Z6884 u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3062 127),(R Z7360 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z508 u90 90),Z4920,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1452,Z6055,Z1452,Z1452⟩,⟨(R Z2400 u102 102),Z7018,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3225 u118 118),(R Z7509 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z706,(R (R Z5161 u38 38) u102 102),Z706,Z706⟩,⟨(R u36 Z1821 36),(R (R Z6227 u82 82) u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2647,Z7134,Z2647,Z2647⟩,⟨Z3418,(R Z7641 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3742,Z7804,(R u4 Z146 4)⟩,⟨Z1052,(R (R Z5427 u26 26) u90 90),Z1052,Z1052⟩,⟨(R Z2133 u97 97),Z6575,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2920 49),(R Z7251 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,(R (R Z4759 u38 38) u102 102),Z349,Z349⟩,⟨(R Z1206 u32 32),(R (R Z5793 u38 38) u102 102),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2312,(R Z6906 u82 82),Z2312,Z2312⟩,⟨(R u108 Z3109 108),(R Z7400 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4972 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1499 u95 95),Z6099,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u108 Z2491 108),(R Z7042 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3248 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z737 15),Z5207,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,Z6323,Z1911,Z1911⟩,⟨Z2695,Z7154,Z2695,Z2695⟩,⟨Z3489,Z7702,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,Z7829,(R u65 Z221 65)⟩,⟨Z1083,(R (R Z5525 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u108 Z2165 108),Z6616,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,(R Z7272 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4797,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R (R Z5810 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2345,Z6945,Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z7446,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z619 15),Z5050,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1546,Z6139,Z1546,Z1546⟩,⟨(R u113 Z2534 113),Z7071,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R Z7550 u88 88) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z5238 u38 38) u102 102),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨Z2022,(R Z6388 u88 88),Z2022,Z2022⟩,⟨(R Z2750 u118 118),(R Z7176 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3561,(R Z7730 u118 118),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3647,Z7758,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z967 u81 81),(R (R Z5318 u38 38) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6460,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z7202 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨Z1130,(R (R Z5568 u26 26) u90 90),Z1130,Z1130⟩,⟨(R Z2214 u44 44),Z6671,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3017 u90 90),(R Z7313 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4873 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5870,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2380,Z6997,Z2380,Z2380⟩,⟨Z3197,Z7483,Z3197,Z3197⟩⟩,⟨⟨Z688,(R (R Z5107 u26 26) u90 90),Z688,Z688⟩,⟨(R u36 Z1770 36),(R Z6196 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2597 49),Z7118,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,Z7604,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3703,Z7784,Z88⟩,⟨(R u4 Z989 4),(R (R Z5385 u38 38) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2108 u33 33),Z6547,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2881,(R Z7235 u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z318 15),Z3886,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1185,Z5639,Z1185,Z1185⟩,⟨(R u108 Z2280 108),Z6891,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3073,Z7376,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z513 15),Z4937,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1479,Z6064,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7023,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u118 118),(R Z7515 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z716,Z5167,Z716,Z716⟩,⟨(R u36 (R u4 Z1828 4) 36),Z6248,(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨(R u36 Z2664 36),Z7138,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3434,Z7674,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z3749,Z7812,(R u36 (R u4 Z159 4) 36)⟩,⟨(R Z1070 u81 81),(R (R Z5477 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2141,Z6587,Z2141,Z2141⟩,⟨(R u49 Z2930 49),(R Z7256 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u4 Z366 4),Z4769,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5797 u38 38) u102 102),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2327,(R Z6910 u82 82),Z2327,Z2327⟩,⟨(R u108 Z3114 108),(R Z7404 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z565,(R (R Z4976 u26 26) u90 90),Z565,Z565⟩,⟨Z1510,Z6111,Z1510,Z1510⟩,⟨(R Z2504 u80 80),(R Z7046 u82 82),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3253 127),(R Z7535 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5218,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6344 u118 118),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z2699 u100 100),Z7159,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3496,Z7712,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3813,Z7837,(R u65 Z232 65)⟩,⟨Z1088,(R (R Z5529 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2170,(R Z6624 u118 118),Z2170,Z2170⟩,⟨(R Z2987 u26 26),(R Z7277 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4813 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R (R Z5814 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2351,(R Z6949 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z7453,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5055,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z7080 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z5278 u38 38) u102 102),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2028,(R Z6399 u88 88),Z2028,Z2028⟩,⟨Z2775,(R Z7181 u82 82),Z2775,Z2775⟩,⟨Z3579,Z7734,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7740,(R u1 Z5 1)⟩,⟨(R Z941 u17 17),(R (R Z5283 u38 38) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u36 Z2037 36),Z6416,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2806,(R Z7190 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3826,(R Z7842 u118 118),Z247⟩,⟨Z1093,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z1093,Z1093⟩,⟨(R u108 Z2175 108),Z6640,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2992,(R Z7287 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4820 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1388 u95 95),Z5823,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2361,(R (R Z6957 u88 88) u118 118),Z2361,Z2361⟩,⟨(R u127 Z3166 127),Z7461,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5066,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z6160,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2548 49),(R Z7087 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3666,Z7767,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5333 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6495,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2859,(R (R Z7207 u82 82) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨Z1154,(R (R Z5576 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u108 Z2224 108),Z6697,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3037 63),Z7336,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,Z4902,Z492,Z492⟩,⟨Z1429,Z6032,Z1429,Z1429⟩,⟨Z2390,(R Z7007 u118 118),Z2390,Z2390⟩,⟨Z3210,(R Z7491 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z693,(R (R Z5112 u26 26) u90 90),Z693,Z693⟩,⟨Z1809,(R Z6207 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2623 113),Z7124,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,Z7617,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7794 u118 118),(R u1 Z104 1)⟩,⟨(R (R Z1020 u68 68) u82 82),Z5397,(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z2115,Z6560,Z2115,Z2115⟩,⟨(R Z2906 u118 118),(R Z7241 u82 82),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4738,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1194,(R (R Z5675 u38 38) u102 102),Z1194,Z1194⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6897,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3095 u44 44),Z7384,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4962,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,Z6079,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7032 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7521 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5194 u26 26) u90 90),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1885,Z6279,Z1885,Z1885⟩,⟨Z2680,Z7145,Z2680,Z2680⟩,⟨Z3458,Z7686,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3761,(R Z7817 u118 118),(R u1 Z195 1)⟩,⟨Z1076,(R (R Z5515 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2146,(R Z6596 u118 118),Z2146,Z2146⟩,⟨(R u113 Z2947 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4781,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5803 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2338,(R Z6916 u82 82),Z2338,Z2338⟩,⟨Z3124,Z7420,Z3124,Z3124⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5024 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1530 96),Z6120,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2518 49),(R Z7052 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z7540 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2006,(R Z6368 u88 88),Z2006,Z2006⟩,⟨(R u49 Z2707 49),(R Z7168 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7719,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3632,Z7750,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z951,Z5295,Z951,Z951⟩,⟨(R u36 Z2048 36),Z6439,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2824 63),(R Z7194 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3830,(R Z7852 u118 118),(R Z269 u38 38)⟩,⟨Z1097,(R (R Z5559 u26 26) u90 90),Z1097,Z1097⟩,⟨Z2179,(R Z6648 u118 118),Z2179,Z2179⟩,⟨Z3005,(R Z7291 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z455,(R (R Z4825 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1393 u95 95),Z5838,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2370 u38 38),Z6975,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3183,Z7467,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5079 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1758,Z6168,Z1758,Z1758⟩,⟨(R u113 Z2569 113),(R Z7092 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z7584,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R Z7774 u118 118),(R u1 Z43 1)⟩,⟨(R u4 Z980 4),(R (R Z5337 u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2089,Z6524,Z2089,Z2089⟩,⟨Z2871,(R (R Z7212 u82 82) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z298 u102 102),Z3875,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1171,(R (R Z5581 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2241,Z6707,Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z7354,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z503,Z4916,Z503,Z503⟩,⟨(R u96 Z1439 96),Z6043,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2397,Z7013,Z2397,Z2397⟩,⟨Z3219,(R Z7500 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z703,(R (R Z5158 u38 38) u102 102),Z703,Z703⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6220 u82 82),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2634 113),Z7130,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R Z7630 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,Z7799,(R u65 Z129 65)⟩,⟨(R Z1046 u17 17),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2125,Z6568,Z2125,Z2125⟩,⟨(R Z2910 u88 88),(R (R Z7246 u82 82) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),Z4751,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1203 u32 32),(R (R Z5790 u38 38) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6902 u82 82),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u108 Z3105 108),Z7394,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4967 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1495 u95 95),Z6092,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2477 u44 44),(R Z7036 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3244 63),(R Z7525 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),Z5204,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6292,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2688,(R Z7150 u118 118),Z2688,Z2688⟩,⟨Z3465,(R Z7695 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3765,Z7822,(R u1 Z207 1)⟩,⟨Z1080,(R (R Z5520 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2156,Z6607,Z2156,Z2156⟩,⟨(R u113 Z2956 113),(R Z7269 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R Z4790 u38 38) u102 102),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1341,(R (R Z5807 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2342,Z6937,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z7442 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z607 108),Z5031,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 Z1540 96),Z6135,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2527 113),(R Z7066 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z7546 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5231 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2013,(R Z6379 u88 88),Z2013,Z2013⟩,⟨(R u113 Z2743 113),(R Z7172 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3546,Z7727,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7755,(R u65 Z24 65)⟩,⟨(R Z964 u81 81),Z5312,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2065,Z6447,Z2065,Z2065⟩,⟨(R u127 Z2840 127),(R Z7199 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3848,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1127 u82 82) u118 118),(R (R Z5563 u26 26) u90 90),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2187,Z6664,Z2187,Z2187⟩,⟨(R Z3014 u90 90),Z7299,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4870 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1414,Z5846,Z1414,Z1414⟩,⟨Z2375,Z6991,Z2375,Z2375⟩,⟨Z3194,(R Z7472 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z677,Z5099,Z677,Z677⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6179 u82 82) u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2594,Z7106,Z2594,Z2594⟩,⟨Z3324,(R Z7595 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,Z7779,(R u65 Z68 65)⟩,⟨Z985,(R (R Z5382 u38 38) u102 102),Z985,Z985⟩,⟨(R Z2104 u33 33),Z6540,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2878,(R Z7226 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5621 u38 38) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2274 108),(R Z6887 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3063 127),Z7361,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z509 u90 90),Z4921,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1470,Z6056,Z1470,Z1470⟩,⟨Z2401,Z7019,Z2401,Z2401⟩,⟨Z3226,(R (R Z7510 u88 88) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z707,(R (R Z5162 u38 38) u102 102),Z707,Z707⟩,⟨(R u36 (R u4 Z1822 4) 36),(R (R Z6228 u82 82) u118 118),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨Z2652,(R Z7135 u118 118),Z2652,Z2652⟩,⟨Z3420,Z7667,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z148 4) 36),Z3745,Z7805,(R u36 (R u4 Z148 4) 36)⟩,⟨Z1053,(R (R Z5428 u26 26) u90 90),Z1053,Z1053⟩,⟨(R Z2134 u97 97),Z6576,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2921 49),(R Z7253 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4763,Z353,Z353⟩,⟨(R Z1207 u32 32),(R (R Z5794 u38 38) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2318,(R Z6907 u82 82),Z2318,Z2318⟩,⟨(R u108 Z3111 108),(R Z7401 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4973 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z6103 u82 82),Z1500,Z1500⟩,⟨(R u108 Z2492 108),(R Z7043 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3249 127),(R Z7530 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5208 u26 26) u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6327,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2696 u100 100),Z7155,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3491,(R Z7703 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3774,(R Z7830 u118 118),(R u65 Z225 65)⟩,⟨Z1085,(R (R Z5526 u26 26) u90 90),Z1085,Z1085⟩,⟨(R u108 Z2166 108),Z6619,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2976,(R Z7274 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4799 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1366,(R (R Z5811 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2347,(R Z6946 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z7449,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z620 15),Z5051,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1551 u90 90),Z6140,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7072,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3272 63),(R Z7551 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z5241,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z2024,(R Z6392 u88 88),Z2024,Z2024⟩,⟨Z2768,(R Z7177 u82 82),Z2768,Z2768⟩,⟨Z3572,Z7731,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,Z7763,Z35⟩,⟨(R Z969 u81 81),Z5325,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6479,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z7203 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3859,Z284,Z284⟩,⟨Z1132,(R (R Z5569 u26 26) u90 90),Z1132,Z1132⟩,⟨(R u108 Z2217 108),Z6691,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,(R Z7316 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4874 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 Z1425 96),Z5914,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2381,Z6998,Z2381,Z2381⟩,⟨Z3200,(R Z7484 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z689,(R (R Z5108 u26 26) u90 90),Z689,Z689⟩,⟨(R u36 Z1771 36),(R Z6199 u82 82),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2598 49),Z7119,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z7609,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3704,(R Z7785 u118 118),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5386 u38 38) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2109 u33 33),Z6548,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2883,(R (R Z7236 u82 82) u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z320 15),Z4733,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1186,Z5640,Z1186,Z1186⟩,⟨(R u108 Z2281 108),Z6892,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3082,Z7377,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4938 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1480,Z6067,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7024,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7516 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z717,Z5169,Z717,Z717⟩,⟨(R u36 Z1830 36),Z6255,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2666 36),Z7141,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3437,(R Z7676 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z3756,(R Z7813 u118 118),(R u36 (R u4 Z160 4) 36)⟩,⟨(R Z1071 u81 81),(R (R Z5509 u26 26) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2142,Z6588,Z2142,Z2142⟩,⟨(R u49 Z2932 49),(R Z7258 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z369,(R (R Z4770 u26 26) u90 90),Z369,Z369⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5798 u38 38) u102 102),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2328,(R Z6911 u82 82),Z2328,Z2328⟩,⟨Z3115,(R Z7407 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u4 Z567 4),(R (R Z4978 u26 26) u90 90),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1520,Z6112,Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R Z7047 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R Z7536 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5219,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1923 u97 97),(R Z6360 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2700,Z7160,Z2700,Z2700⟩,⟨Z3498,Z7714,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3814,(R Z7838 u118 118),(R u65 Z233 65)⟩,⟨Z1089,(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z1089,Z1089⟩,⟨Z2171,Z6628,Z2171,Z2171⟩,⟨(R Z2988 u26 26),(R Z7279 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4814 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R (R Z5815 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2352,(R Z6952 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z7455,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5057,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1645 96),Z6148,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2544 49),Z7081,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7556 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z917,(R (R Z5279 u38 38) u102 102),Z917,Z917⟩,⟨Z2029,(R Z6400 u88 88),Z2029,Z2029⟩,⟨(R Z2776 u38 38),(R Z7184 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3585,Z7735,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,Z7744,(R u1 Z8 1)⟩,⟨Z948,(R (R Z5284 u38 38) u102 102),Z948,Z948⟩,⟨Z2038,Z6423,Z2038,Z2038⟩,⟨(R u63 Z2811 63),(R Z7191 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z249,Z3827,(R Z7849 u118 118),Z249⟩,⟨Z1094,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z1094,Z1094⟩,⟨(R u108 Z2176 108),Z6643,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2997,(R (R Z7288 u82 82) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4821 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1389 u95 95),Z5828,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2364,(R Z6958 u88 88),Z2364,Z2364⟩,⟨Z3175,Z7462,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z5070,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z6163 u118 118),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2549 49),(R Z7088 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7565 u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R Z7768 u118 118),(R u1 Z40 1)⟩,⟨(R u4 Z976 4),(R (R Z5334 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2083,Z6507,Z2083,Z2083⟩,⟨Z2860,(R (R Z7208 u82 82) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z295 u102 102),Z3868,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1155,(R (R Z5577 u26 26) u90 90),Z1155,Z1155⟩,⟨(R u108 Z2225 108),Z6700,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3049 127),Z7340,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z496,Z4906,Z496,Z496⟩,⟨Z1430,(R Z6035 u82 82),Z1430,Z1430⟩,⟨Z2393,Z7008,Z2393,Z2393⟩,⟨Z3213,(R Z7494 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z694,(R (R Z5114 u26 26) u90 90),Z694,Z694⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6211 u82 82),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2624 113),Z7125,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z7622,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7795,(R u65 Z126 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5398,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2116,(R Z6563 u118 118),Z2116,Z2116⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7242 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4742 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1195,(R (R Z5676 u38 38) u102 102),Z1195,Z1195⟩,⟨(R u108 Z2291 108),Z6898,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3096 u44 44),Z7387,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4963,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1491,Z6085,Z1491,Z1491⟩,⟨Z2454,Z7033,Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R Z7522 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z5199 u38 38) u102 102),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1891,Z6280,Z1891,Z1891⟩,⟨Z2682,Z7146,Z2682,Z2682⟩,⟨Z3460,(R Z7687 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3762,Z7819,(R u1 Z200 1)⟩,⟨Z1077,(R (R Z5516 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2153,Z6599,Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z7264 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4783,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5804 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2339,Z6925,Z2339,Z2339⟩,⟨(R u63 Z3125 63),Z7422,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z594,(R (R Z5025 u38 38) u102 102),Z594,Z594⟩,⟨Z1534,Z6124,Z1534,Z1534⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7058,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7543 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5227 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2007,(R Z6371 u88 88),Z2007,Z2007⟩,⟨(R u49 Z2719 49),Z7169,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,Z7720,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7751,(R u65 Z19 65)⟩,⟨Z953,Z5300,Z953,Z953⟩,⟨(R u36 Z2049 36),Z6440,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2826 63),(R Z7195 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3831,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1110,(R (R Z5560 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2180,Z6659,Z2180,Z2180⟩,⟨Z3008,(R (R Z7292 u82 82) u118 118),Z3008,Z3008⟩⟩,⟨⟨Z459,Z4835,Z459,Z459⟩,⟨Z1394,Z5839,Z1394,Z1394⟩,⟨Z2371,(R Z6980 u118 118),Z2371,Z2371⟩,⟨Z3186,Z7468,Z3186,Z3186⟩⟩,⟨⟨Z669,Z5085,Z669,Z669⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6172 u82 82),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z7585,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7775,(R u1 Z44 1)⟩,⟨(R u4 Z982 4),(R (R Z5339 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2095,Z6535,Z2095,Z2095⟩,⟨Z2872,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R Z299 u102 102),Z3879,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1174,(R (R Z5583 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 Z2269 108),Z6708,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3057 127),Z7356,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4917,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1444 u90 90),(R Z6047 u88 88),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2398 u102 102),Z7015,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3222,(R Z7502 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z704,(R (R Z5159 u38 38) u102 102),Z704,Z704⟩,⟨(R Z1817 u97 97),(R Z6223 u82 82),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2635 113),Z7131,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,Z7631,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,Z7800,(R u65 Z130 65)⟩,⟨(R Z1048 u17 17),(R (R Z5424 u26 26) u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2130 u97 97),Z6571,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7248 u82 82),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4752,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1204 u32 32),(R (R Z5791 u38 38) u102 102),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2295,(R (R Z6903 u82 82) u88 88),Z2295,Z2295⟩,⟨Z3106,(R Z7395 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u95 95),(R Z6095 u118 118),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2478,(R Z7038 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3245 63),(R Z7527 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z734 15),Z5205,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6296 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2691,Z7151,Z2691,Z2691⟩,⟨Z3467,Z7698,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3769,Z7827,(R u1 Z212 1)⟩,⟨Z1081,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z1081,Z1081⟩,⟨(R u108 Z2163 108),Z6608,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2958 113),(R (R Z7270 u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4791,Z406,Z406⟩,⟨Z1343,(R (R Z5808 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2343,Z6943,Z2343,Z2343⟩,⟨(R u63 Z3137 63),Z7444,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5037,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u96 Z1541 96),Z6136,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2530 113),Z7067,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z7548 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5232 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2015,(R Z6380 u88 88),Z2015,Z2015⟩,⟨(R u113 Z2744 113),(R Z7173 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3547,(R Z7728 u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7756,(R u65 Z25 65)⟩,⟨(R Z965 u81 81),(R (R Z5313 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2066,Z6455,Z2066,Z2066⟩,⟨(R u127 Z2841 127),(R (R Z7200 u82 82) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3849,Z275,Z275⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R Z5565 u26 26) u90 90),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2189,(R Z6667 u118 118),Z2189,Z2189⟩,⟨(R Z3015 u90 90),(R Z7308 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z481,(R (R Z4871 u38 38) u102 102),Z481,Z481⟩,⟨(R (R Z1415 u26 26) u32 32),Z5853,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2377,Z6992,Z2377,Z2377⟩,⟨Z3195,Z7475,Z3195,Z3195⟩⟩,⟨⟨Z678,(R (R Z5102 u26 26) u90 90),Z678,Z678⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6184 u82 82),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2595 49),(R Z7116 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,Z7596,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R Z7780 u118 118),(R u65 Z70 65)⟩,⟨(R u4 Z986 4),(R (R Z5383 u38 38) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2105 u33 33),Z6543,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2879,(R Z7231 u82 82),Z2879,Z2879⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5622 u38 38) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2275 108),Z6888,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3068,Z7362,Z3068,Z3068⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4923 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1471,Z6059,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7020 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u118 118),(R Z7511 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z714,(R (R Z5163 u38 38) u102 102),Z714,Z714⟩,⟨(R u36 Z1824 36),(R Z6232 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2653 36),Z7136,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3432,Z7670,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z150 4) 36),Z3746,(R Z7806 u118 118),(R u36 (R u4 Z150 4) 36)⟩,⟨Z1059,(R (R Z5430 u26 26) u90 90),Z1059,Z1059⟩,⟨(R Z2135 u97 97),Z6579,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u49 Z2926 49),(R Z7254 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u4 Z354 4),Z4765,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1208 u32 32),(R (R Z5795 u38 38) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2319,(R Z6908 u82 82),Z2319,Z2319⟩,⟨Z3112,(R Z7402 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4974 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,(R Z6104 u82 82),Z1508,Z1508⟩,⟨Z2494,(R Z7044 u82 82),Z2494,Z2494⟩,⟨(R u127 Z3250 127),(R Z7532 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5209,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6336,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2697 u100 100),(R Z7156 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3493,Z7708,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3794,Z7831,(R u65 Z226 65)⟩,⟨Z1086,(R (R Z5527 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2167,Z6620,Z2167,Z2167⟩,⟨Z2977,(R Z7275 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4804 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1369,(R (R Z5812 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2348,(R Z6947 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z7450,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5053,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6143,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z7074,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z7553 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z887 u17 17),(R (R Z5249 u38 38) u102 102),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2025,(R (R Z6395 u88 88) u118 118),Z2025,Z2025⟩,⟨Z2771,(R Z7178 u82 82),Z2771,Z2771⟩,⟨Z3575,(R Z7732 u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R Z7764 u118 118),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R Z5327 u26 26) u90 90),Z970,Z970⟩,⟨(R (R Z2079 u100 100) u102 102),Z6483,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),(R (R Z7204 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨Z1136,(R (R Z5571 u26 26) u90 90),Z1136,Z1136⟩,⟨(R u108 Z2218 108),Z6692,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3024 63),(R Z7317 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4875 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u96 Z1426 96),Z5938,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2384,(R Z6999 u118 118),Z2384,Z2384⟩,⟨Z3201,(R Z7486 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z690,(R (R Z5109 u26 26) u90 90),Z690,Z690⟩,⟨Z1783,(R Z6200 u82 82),Z1783,Z1783⟩,⟨(R u49 Z2610 49),Z7120,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z7611,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3706,Z7791,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1005,(R (R Z5387 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2110,Z6555,Z2110,Z2110⟩,⟨Z2884,(R Z7238 u82 82),Z2884,Z2884⟩⟩,⟨⟨Z323,Z4734,Z323,Z323⟩,⟨Z1188,Z5643,Z1188,Z1188⟩,⟨(R u108 Z2284 108),Z6893,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3086,Z7379,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4943 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1481,Z6068,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7025 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7518 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z718 u80 80),Z5180,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z6256,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨(R u36 Z2667 36),Z7142,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3452,Z7682,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3758,Z7814,(R u36 (R u4 Z161 4) 36)⟩,⟨(R Z1072 u81 81),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2143,Z6591,Z2143,Z2143⟩,⟨(R u113 Z2940 113),(R Z7259 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u4 Z372 4),(R (R Z4775 u38 38) u102 102),(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1274,(R (R Z5799 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2329,(R Z6913 u82 82),Z2329,Z2329⟩,⟨(R u108 Z3116 108),(R Z7408 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u4 Z576 4),Z4999,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R (R Z1526 u26 26) u32 32),(R Z6115 u88 88),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u49 Z2511 49),(R Z7049 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5220,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,(R Z6361 u88 88),Z1977,Z1977⟩,⟨(R u49 Z2701 49),(R Z7161 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3501,Z7715,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3816,Z7839,(R u65 Z237 65)⟩,⟨Z1090,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z1090,Z1090⟩,⟨Z2172,Z6631,Z2172,Z2172⟩,⟨(R Z2989 u26 26),(R Z7280 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R (R Z5816 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2354,(R Z6953 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z7458,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5058,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z6155,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2545 49),(R Z7084 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R Z7561 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z922,(R (R Z5280 u38 38) u102 102),Z922,Z922⟩,⟨Z2030,Z6411,Z2030,Z2030⟩,⟨(R Z2777 u38 38),(R Z7185 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3589,Z7737,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35607 ok35607)
