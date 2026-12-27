import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s25872 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342709) (lf 134148203708464) (lf 155653)) (node (lf 26940786663461) (lf 1080977167783411736) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035941177349128326) (lf 1117012562409160794) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 95668451147822) (lf 8707800059272789360708) (lf 13624254603)) (node (lf 25841409253391) (lf 9298239962830412316700) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 1004393986301149204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 765688906493804556) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46731190542357) (lf 702640710196887568) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 8855392014166615818286) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 891817740988891178) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 1062930883168141332) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 954848888546885656) (lf 1319055) (lf 1319055)) (node (lf 1126004372998078634) (lf 1135009369001033786) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555817037) (lf 1004411581708681284) (lf 53332555817037) (lf 53332555817037)) (node (lf 3440925) (lf 9003074047650059616292) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 89619861536784) (lf 990906273405468720) (lf 1409359877)) (node (lf 31339370061833) (lf 136347495694360) (lf 31339370061833) (lf 31339370061833)) (node (lf 860229) (lf 860280996443275272) (lf 860229) (lf 860229)) (node (lf 7315742763) (lf 891787497708060680) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771370446980) (lf 102265520750650) (lf 85771370446980) (lf 85771370446980)) (node (lf 62126769446959) (lf 7084369471799921393704) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 1004418175557320724) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846315731) (lf 801717703512834060) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 9297915697060171284496) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 981884780365135924) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 122609505796144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68726792364093) (lf 7231871364596804927524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830173) (lf 1116985074618007576) (lf 6509830173) (lf 6509830173)) (node (lf 68723839311925) (lf 8855401031261475225664) (lf 68723839311925) (lf 68723839311925)) (node (lf 138553297944788) (lf 1004418178912763974) (lf 138553297944788) (lf 138553297944788)) (node (lf 3178801) (lf 1062940778773151782) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 100066497314840) (lf 882806686598266936) (lf 13221666949)) (node (lf 58827831894059) (lf 864776894657495068) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 1099000913752653832) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501005) (lf 1062924286098374664) (lf 8389501005) (lf 8389501005))) (node (node (lf 26939175837705) (lf 131948912148515) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 1116985074618302504) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026216531) (lf 882810541331480612) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028053) (lf 8707754992490189996044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111123) (lf 9150404794865009737744) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 131948912148532) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120967255) (lf 1004411580500721714) (lf 8120967255) (lf 8120967255)) (node (lf 115457138689183988937637950) (lf 936838887815643172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1400995) (lf 119852807651352) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 981901273039798348) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1099000918584492112) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1062942977796046890) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 927831143905607708) (lf 990900775847247932) (lf 22541666230281)) (node (lf 7315365931) (lf 981870486714155036) (lf 7315365931) (lf 7315365931)) (node (lf 51132727140365) (lf 1004410478438940684) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194319) (lf 8707529812508821061644) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 1135043456478969976) (lf 1204243) (lf 1204243)) (node (lf 64325524299827) (lf 1135002771930906670) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852433491) (lf 105014501015590) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 81367887380500) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88521223348365) (lf 9298086833846011674640) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116998273120780456) (lf 864791189114060854) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398278219) (lf 122608700391484) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 936838887815741476) (lf 8657969249) (lf 8657969249))) (node (node (lf 88859811120685952419553314) (lf 963875879145439256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 963883576398102606) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1099008066416705644) (lf 7852597349) (lf 7852597349)) (node (lf 3490145) (lf 891813885987192880) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 990899676335603760) (lf 1204357)) (node (lf 31339370061863) (lf 1080980466318344216) (lf 31339370061863) (lf 31339370061863)) (node (lf 581701) (lf 1117024657037197408) (lf 581701) (lf 581701)) (node (lf 16040911047) (lf 9002749773083725561864) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 1135002774548742190) (lf 936857581124190278) (lf 13624500363)) (node (lf 131403384971407) (lf 7600842277067709333544) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 860285395295158292) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175186128) (lf 765688909446594572) (lf 16175186128) (lf 16175186128))) (node (node (lf 83418980840616371454885892) (lf 702640713149677584) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93694038668630720082395158) (lf 9150548926545760272430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785941) (lf 1062972119015325738) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 9002893894868871446548) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269903) (lf 1080949679992307736) (lf 1269903) (lf 1269903)) (node (lf 35738222026805) (lf 954868679756578880) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398229021) (lf 945863686705791044) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178789) (lf 91263492030502) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 837759150552727568) (lf 1098993765584617520) (lf 4630618117)) (node (lf 89464347826477860678565896) (lf 1135043453861691416) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 663561) (lf 1004400582565707784) (lf 663561) (lf 663561)) (node (lf 15906726091) (lf 1062924286098276360) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 1080966176089964602) (lf 5301739535) (lf 5301739535)) (node (lf 7583703081) (lf 9150404808059149271080) (lf 7583703081) (lf 7583703081)) (node (lf 6510223377) (lf 1098983322371915796) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 828739304229896204) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 7600842263873569800208) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 102259682132020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 122610311200816) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 765702099828031524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346513) (lf 95662612267032) (lf 4362346513) (lf 4362346513)) (node (lf 4094074909) (lf 9150566950839874437184) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 1062972120894373958) (lf 794719) (lf 794719)) (node (lf 3375413) (lf 936842186350526506) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 117660831105048) (lf 1098979471933276216) (lf 4764803079)) (node (lf 1053944579064422562) (lf 1134992876326256668) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928820162635) (lf 860278797688422412) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135039063399416036) (lf 8707745983091911983112) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79724190736521) (lf 981897979403911246) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945163411) (lf 8855392010868080934952) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410953392339) (lf 945860936114782244) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004498644) (lf 9003074034455920082956) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1286173) (lf 7896071233846752313360) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 963886874261880884) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120885273) (lf 105015708975160) (lf 8120885273) (lf 8120885273)) (node (lf 2056383) (lf 1098968476816900132) (lf 2056383) (lf 2056383))) (node (node (lf 55528894308389) (lf 138546787024920) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288176160) (lf 1117010363385823308) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 1062972121699680338) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 7674737340853250474026) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92918464454791) (lf 819747502097350696) (lf 1062960569982206012) (lf 92918464454791)) (node (lf 7315267621) (lf 927827291588378652) (lf 7315267621) (lf 7315267621)) (node (lf 59928551661581) (lf 1004417075508805644) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 6789140486433576091660) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 79168327057424) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 7822284274044454305838) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995624981) (lf 1004413778718703654) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 990873288056373268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720662262378037388) (lf 9150548910053085855760) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 136352328261800) (lf 1116992771199696950) (lf 136352328261800) (lf 136352328261800)) (node (lf 121510733439179) (lf 114362027737148) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 7305793448880598712356) (lf 3195139) (lf 3195139))) (node (node (lf 96218610196615) (lf 1116998268757737496) (lf 96218610196615) (lf 96218610196615)) (node (lf 116561454579844) (lf 9150666037728258162766) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693637) (lf 630578717843881992) (lf 7315693637) (lf 7315693637)) (node (lf 3228003) (lf 990893079265738800) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 936857579513495600) (lf 1335431)) (node (lf 57728185999399) (lf 117654187327512) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047094343) (lf 860264503768612872) (lf 7047094343) (lf 7047094343)) (node (lf 15503777959) (lf 747672308961034248) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167521805) (lf 138549404860468) (lf 9003074066341757288518) (lf 5167521805)) (node (lf 1071961176664227982) (lf 8855220874082240544808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965263) (lf 105013293056020) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 882782497342357516) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558702747794) (lf 756683905725431824) (lf 116558702747794) (lf 116558702747794)) (node (lf 93696104730988573316399126) (lf 1080959575597514798) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 105015708942384) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846119099) (lf 8117513229723985657876) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 92362466721816) (lf 1564823) (lf 1564823)) (node (lf 4094124085) (lf 927847082797678656) (lf 4094124085) (lf 4094124085)) (node (lf 53332555702301) (lf 107764958167108) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162407) (lf 1098969576328527910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 89619862126608) (lf 129749620686896) (lf 9463472261)) (node (lf 101716168319113) (lf 9150341751067296202780) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 1004410478170505224) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 7231952413996934955016) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 927847087293972544) (lf 11745239183) (lf 11745239183)) (node (lf 62125695639569) (lf 8043645199630836695080) (lf 62125695639569) (lf 62125695639569)) (node (lf 16107839694) (lf 860280998322323492) (lf 16107839694) (lf 16107839694)) (node (lf 68727329169461) (lf 909804095509331980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959660571) (lf 9150368766067990708240) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813353) (lf 954868679756480564) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 134153237332016) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527069) (lf 765702103586127908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953329821) (lf 1080959575597105176) (lf 12953329821) (lf 12953329821)) (node (lf 532543) (lf 9150666030031676768320) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 1004423676739420234) (lf 1827031) (lf 1827031)) (node (lf 3359035) (lf 1098971775351783466) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 136350381572120) (lf 891820483057057852) (lf 11208302727)) (node (lf 3288686629) (lf 9297996768450533867548) (lf 3288686629) (lf 3288686629)) (node (lf 42336231399437) (lf 105012756086796) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371817700) (lf 936823496263729160) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114908697043081) (lf 117660831187030) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376418857106) (lf 9150666016837537234984) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929206034056162730178) (lf 1098983323445657636) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 738671706776043540) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569869) (lf 9298023783451228373008) (lf 51131384569869) (lf 51131384569869)) (node (lf 66524816023593) (lf 1135023662652096564) (lf 66524816023593) (lf 66524816023593)) (node (lf 991317) (lf 990896933730746424) (lf 991317) (lf 991317)) (node (lf 1958111) (lf 9002812838871671652388) (lf 1958111) (lf 1958111))) (node (node (lf 125355601207458) (lf 1080963973643681816) (lf 125355601207458) (lf 125355601207458)) (node (lf 12953567392) (lf 1117012562409111628) (lf 12953567392) (lf 12953567392)) (node (lf 1990891) (lf 1062972122370768988) (lf 1990891) (lf 1990891)) (node (lf 3162451) (lf 1062942977796407338) (lf 3162451) (lf 3162451)))) (node (node (node (lf 756683911430455428) (lf 95668450787374) (lf 1062970465587003452) (lf 756683911430455428)) (node (lf 4093943821) (lf 8043744272225569259548) (lf 4093943821) (lf 4093943821)) (node (lf 100949364644900102929465358) (lf 122604942589964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 8117306059743079727116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 954842291477086224) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 8855301942174068244526) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241820741) (lf 1062954526560845862) (lf 6241820741) (lf 6241820741)) (node (lf 16712122612) (lf 6789203541226405904404) (lf 16712122612) (lf 16712122612))) (node (node (lf 990878240020267148) (lf 1080943082923098128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 67623924949035) (lf 1080963973644025910) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 122610311200828) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408145) (lf 7674737337554715590692) (lf 3408145) (lf 3408145))) (node (node (lf 100617059360903) (lf 117653516156952) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1117009263874277460) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8707493781512778776584) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 107756703416368) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 111057654333488) (lf 1335443)) (node (lf 57727649128485) (lf 119853210615832) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047012361) (lf 860277697908342792) (lf 7047012361) (lf 7047012361)) (node (lf 8121032745) (lf 8707628889501600137224) (lf 8121032745) (lf 8121032745))) (node (node (lf 702640716170477700) (lf 1080963977066709046) (lf 1099008059235991656) (lf 702640716170477700)) (node (lf 3288719377) (lf 837761893560385576) (lf 3288719377) (lf 3288719377)) (node (lf 62127843434513) (lf 1004411578487455764) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 990868890009862156) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 7895963147455695224848) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9298276001523035996206) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 107764957872176) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70926889558077) (lf 6272640672762163413028) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8191210140627507527822) (lf 954855485616750616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8389107771) (lf 954868680561950784) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766869) (lf 1098986074036666436) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375405) (lf 936839987327369254) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 1116999919636250640) (lf 1062947375842558002) (lf 10000375941)) (node (lf 101166412513416) (lf 7822203199355556839452) (lf 101166412513416) (lf 101166412513416)) (node (lf 129206509461643) (lf 990896930509520904) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389501035) (lf 882780298319200264) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222791) (lf 1080969474624847936) (lf 11745222791) (lf 11745222791)) (node (lf 32439284441139) (lf 9298023796645367906344) (lf 32439284441139) (lf 32439284441139)) (node (lf 131955422773392) (lf 860288694903832612) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028083) (lf 1062926485121630220) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 927820693310439440) (lf 10537361547) (lf 10537361547)) (node (lf 35737953558553) (lf 1135012667535654964) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272597) (lf 105015306321970) (lf 6510272597) (lf 6510272597)) (node (lf 139105000063196) (lf 90163980402724) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 352291) (lf 105557411659800) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 113256140750924) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 1004423677142073424) (lf 942181) (lf 942181)) (node (lf 3440961) (lf 882798990016872490) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 107759119401020) (lf 11208417415)) (node (lf 4093992997) (lf 864776896805077020) (lf 4093992997) (lf 4093992997)) (node (lf 51132727140421) (lf 1004403881369075724) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 666609713886167052) (lf 7584210991) (lf 7584210991))) (node (node (lf 936828446616682632) (lf 131952334995552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579221) (lf 864786790262145070) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 860285396503117862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 747678905225494548) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736230924) (lf 1116971880478769168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 136902151184567) (lf 131948912312372) (lf 136902151184567) (lf 136902151184567)) (node (lf 794649) (lf 1062972119954849848) (lf 794649) (lf 794649)) (node (lf 8658067553) (lf 9002839860469435924516) (lf 8658067553) (lf 8658067553))) (node (node (lf 30239724216359) (lf 1135009369000722456) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 138546787385420) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 129757338239080) (lf 1990819) (lf 1990819)) (node (lf 3375457) (lf 97863514603568) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 95668450983982) (lf 7674737355146901635140) (lf 5033271307)) (node (lf 11068532865974057385996) (lf 9298140883638609985564) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 131405666967751) (lf 1099000914021089292) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184976) (lf 747674507984289804) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161436819) (lf 1116971880478343184) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299797) (lf 1080959575597350958) (lf 64325524299797) (lf 64325524299797)) (node (lf 5704818709) (lf 860288695306485802) (lf 5704818709) (lf 5704818709)) (node (lf 16712106168) (lf 9002839851673342902292) (lf 16712106168) (lf 16712106168))) (node (node (lf 221207) (lf 9298239956233342550032) (lf 221207) (lf 221207)) (node (lf 138001260109995) (lf 9150449853951027707962) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 129757338239036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 8707800041680603316260) (lf 3277077) (lf 3277077))) (node (node (lf 8486285992611741450374) (lf 136347495530520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834057990151) (lf 1080981565830070358) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 738665108900970504) (lf 16443547845) (lf 16443547845)) (node (lf 3539313) (lf 115454224334896) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 891820483057057840) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1117005965339246616) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 1135026961187078234) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 7674584199774221926408) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 107214061436974) (lf 8117513256112264724548) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 783718697629237288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 860280997248581652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 7231889365801174908940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801155093) (lf 7084252365015470014480) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796967) (lf 9150539919346505515054) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1004411579963850794) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 1098959680723976212) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564833) (lf 963856087935844376) (lf 1564833) (lf 1564833)) (node (lf 1126004372998078618) (lf 9298239979323086733370) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057755) (lf 909834889686761540) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490077) (lf 765703200144965670) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 756694357259911184) (lf 114356189265968) (lf 2483101701)) (node (lf 57728186064937) (lf 138546787385368) (lf 57728186064937) (lf 57728186064937)) (node (lf 565257) (lf 105012487651336) (lf 565257) (lf 565257)) (node (lf 7181262891) (lf 936823494652854280) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771571798148) (lf 927843788759089210) (lf 85771571798148) (lf 85771571798148)) (node (lf 62125695688721) (lf 819747496258879528) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395921) (lf 1004423673115541524) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 8707664920497642422284) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 783705503489703952) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 1080963973643681844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 115461539381296) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658419772) (lf 7674593222366639472676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214797329) (lf 1134999473395925016) (lf 2214797329) (lf 2214797329)) (node (lf 4362575901) (lf 9150548936441364922432) (lf 4362575901) (lf 4362575901)) (node (lf 121510666338460) (lf 1004423676470984774) (lf 121510666338460) (lf 121510666338460)) (node (lf 3162419) (lf 828755793683021866) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221798021) (lf 102265520603160) (lf 936849882932019256) (lf 13221798021)) (node (lf 102816082649227) (lf 954848888547082268) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478159274122) (lf 860268902083624972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630988) (lf 7305793433487435923464) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 82209907356971112272592904) (lf 131948912148547) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 92487031319405306755432466) (lf 8855364989270316662824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618214931) (lf 1004410480049553444) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205973) (lf 936825695286984716) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 9297996761853464100880) (lf 12550627467) (lf 12550627467)) (node (lf 35737953542185) (lf 138546787221556) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510272537) (lf 105015306682418) (lf 6510272537) (lf 6510272537)) (node (lf 2056439) (lf 990882084149395492) (lf 2056439) (lf 2056439))) (node (node (lf 1466531) (lf 6442876952) (lf 1466531) (lf 1466531)) (node (lf 35738222010417) (lf 116554675683404) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 1004423677276291154) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 1098971775351881770) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1677860873) (lf 1134996726765027356) (lf 108858631045180) (lf 1677860873)) (node (lf 7315218445) (lf 85768350040092) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162573) (lf 891817738975625228) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 6125057699778824273932) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 702640708586242064) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 9297996778346138517550) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933397) (lf 882810541465698342) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 882786895388868628) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 8855391997673941401616) (lf 121506840682645) (lf 121506840682645)) (node (lf 136352328261814) (lf 7822284278442500816950) (lf 136352328261814) (lf 136352328261814)) (node (lf 67626206978123) (lf 122608834625596) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657969217) (lf 90166933291044) (lf 8657969217) (lf 8657969217))) (node (node (lf 88859811084653856798556166) (lf 981890277923356696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704884293) (lf 9150548944137946316878) (lf 5704884293) (lf 5704884293)) (node (lf 7047258181) (lf 5460866824533992112136) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 909828284765110320) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 107759119401008) (lf 1335429)) (node (lf 26940786663433) (lf 1117009263874179096) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047012421) (lf 1135039055815114848) (lf 7047012421) (lf 7047012421)) (node (lf 16040911015) (lf 747672308155727880) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 102265520603188) (lf 8707800060372300988486) (lf 1155085)) (node (lf 855780147877691534) (lf 7822203205952626606120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434573) (lf 1004400583371014164) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175169744) (lf 8707628891700623392780) (lf 16175169744) (lf 16175169744))) (node (node (lf 117108525670547) (lf 9150287701274697891856) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 981880382721572910) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 1098983323848310826) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315707) (lf 8707754996888236507156) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 1116978477548142616) (lf 1564827) (lf 1564827)) (node (lf 4362575931) (lf 105559559340096) (lf 4362575931) (lf 4362575931)) (node (lf 68725718605853) (lf 1004418178778546244) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260709) (lf 882796790993518630) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 120953259130928) (lf 2483200005)) (node (lf 101716168335525) (lf 6420223628153316507676) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047094281) (lf 860288693024784392) (lf 7047094281) (lf 7047094281)) (node (lf 15906726059) (lf 1098953083654111240) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 1116994973108994106) (lf 5301985295) (lf 5301985295)) (node (lf 4362477585) (lf 864783492532666408) (lf 4362477585) (lf 4362477585)) (node (lf 7583965201) (lf 1099000914557960212) (lf 7583965201) (lf 7583965201)) (node (lf 68727329415221) (lf 8707691942095406694412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1677893641) (lf 7895990169053459496976) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 954865381221548084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 12818645040) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 765702100633337892) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6509830161) (lf 954858784151683096) (lf 6509830161) (lf 6509830161)) (node (lf 8389107765) (lf 1080969471202164800) (lf 8389107765) (lf 8389107765)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 3424565) (lf 990885382684278826) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 13087014936) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 1053937981793255562) (lf 7822239228152575868956) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388921869) (lf 1004393985764278284) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399416036) (lf 7674737322161552801800) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697059469) (lf 113260637192270) (lf 114908697059469) (lf 114908697059469)) (node (lf 837769598262853778) (lf 963862685677174824) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605092925651) (lf 105014367158308) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513980628) (lf 738671705970737172) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 33537050976269) (lf 864770299735310352) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279119913) (lf 981901273039798324) (lf 66524279119913) (lf 66524279119913)) (node (lf 794709) (lf 122607895019576) (lf 794709) (lf 794709)) (node (lf 2023663) (lf 6789203550022498926628) (lf 2023663) (lf 2023663))) (node (node (lf 88255274414891845003001860) (lf 864791188308672536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268019740704) (lf 1135024762163740748) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990887) (lf 1099000918718709842) (lf 1990887) (lf 1990887)) (node (lf 3359055) (lf 8707755008982864412714) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92918464454789) (lf 837761900606865448) (lf 114356189265980) (lf 92918464454789)) (node (lf 4094042125) (lf 8855364982673246896156) (lf 4094042125) (lf 4094042125)) (node (lf 59929625468941) (lf 945860934504169484) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 738667308729532428) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 864770297587499024) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 7896071250339426730030) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135158341) (lf 1004418176765280294) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131065) (lf 81370840170516) (lf 8121131065) (lf 8121131065))) (node (node (lf 8117288054694580748428) (lf 981863890047156240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1531963) (lf 927841585239539766) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 115461539381308) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 7674728330355460833316) (lf 3219847) (lf 3219847))) (node (node (lf 127005338443943) (lf 1135012667535654936) (lf 127005338443943) (lf 127005338443943)) (node (lf 125357547602052) (lf 963886874932985940) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693605) (lf 6789032397843495747592) (lf 7315693605) (lf 7315693605)) (node (lf 3309923) (lf 101162049536048) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 108858631045168) (lf 1204363)) (node (lf 57727112241161) (lf 1080981565829988376) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436399625) (lf 1004379691844468744) (lf 5436399625) (lf 5436399625)) (node (lf 1108016365720617126) (lf 747672311913824264) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5167620109) (lf 864791194952532022) (lf 8707800062571324244042) (lf 5167620109)) (node (lf 8781505959233624260750) (lf 9150368779262130241576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465169) (lf 122605479100436) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 891789696731316236) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558232961156) (lf 7084306408210998558736) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 1116988373153349678) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 122607894986800) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298289549712696230074) (lf 9002956945263654748180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826967) (lf 819747494782369816) (lf 1826967) (lf 1826967)) (node (lf 33539064504349) (lf 8855365002464456196160) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 122608700686404) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211559) (lf 828753594928267302) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 1080953530431176720) (lf 134148204068912) (lf 10000343173)) (node (lf 828755251310133384) (lf 9297915703657241051164) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 58829979623499) (lf 891817738707189768) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250155) (lf 7305739390291907379208) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 981890282822516800) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446929) (lf 864783493874843688) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027440272) (lf 1004396186398179364) (lf 14027440272) (lf 14027440272)) (node (lf 112434676557187077582389332) (lf 936825693676208140) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107144219) (lf 9297942718657935556624) (lf 6107144219) (lf 6107144219)) (node (lf 31339772813337) (lf 105559559241780) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 134155384815664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1139548161054703836) (lf 8707628904894762926116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12953329809) (lf 1116988373152940056) (lf 12953329809) (lf 12953329809)) (node (lf 516155) (lf 9298239982621621616704) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 122609103339594) (lf 1827023) (lf 1827023)) (node (lf 3391803) (lf 801734196187250730) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 136352529055768) (lf 909834881834975292) (lf 13355786375)) (node (lf 4094042155) (lf 864776895462899740) (lf 4094042155) (lf 4094042155)) (node (lf 59929625469003) (lf 122604942131212) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554573168868) (lf 8707800026287440527368) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 114909770817677) (lf 1080981569252753494) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 9298239969427482083368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8043744303020015894674) (lf 1099000915631702052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 7674584206371291693076) (lf 16712130775) (lf 16712130775))) (node (node (lf 85835946946058649289785356) (lf 927820693310636048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 66524816023577) (lf 117654187327540) (lf 66524816023577) (lf 66524816023577)) (node (lf 696345) (lf 1004423675531460664) (lf 696345) (lf 696345)) (node (lf 1958079) (lf 828752495416639524) (lf 1958079) (lf 1958079))) (node (node (lf 1026913085091496068) (lf 1116992771199516696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115624272032) (lf 1135026961187029068) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925315) (lf 1099000919389798492) (lf 1925315) (lf 1925315)) (node (lf 3293523) (lf 828760191729549360) (lf 3293523) (lf 3293523)))) (node (node (node (lf 92368171745412) (lf 819750800632234030) (lf 129749620686908) (lf 92368171745412)) (node (lf 7315365925) (lf 963856088607408156) (lf 7315365925) (lf 7315365925)) (node (lf 100949364644900102929432590) (lf 1062954524816015372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695729) (lf 738667311682322444) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161207443) (lf 981863889643962384) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 9150449847353957941294) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852499029) (lf 1098983323579875366) (lf 7852499029) (lf 7852499029)) (node (lf 136905708437688) (lf 801722101559345172) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 990879889489035404) (lf 1116971880478933008) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 94905178124558541550665770) (lf 9150666024534118629430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855771) (lf 12818645052) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457297) (lf 8707755005684329529380) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 119852807847960) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839118407) (lf 1135023662652194900) (lf 5839118407) (lf 5839118407)) (node (lf 16443613413) (lf 6051198663690790535176) (lf 16443613413) (lf 16443613413)) (node (lf 3457393) (lf 108856349261872) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1062960569982206000) (lf 1597587)) (node (lf 31338833158153) (lf 1117012562409111576) (lf 31338833158153) (lf 31338833158153)) (node (lf 663621) (lf 1004392885984198664) (lf 663621) (lf 663621)) (node (lf 108807751488355205487820840) (lf 828737101985349640) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 702640716170477700) (lf 1116992774085738550) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703087) (lf 864783491727261736) (lf 7583703087) (lf 7583703087)) (node (lf 6510223437) (lf 1004413777510744084) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 76972793659404) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 756683908678221840) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 864791188308672564) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 122608700391472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366109) (lf 747687701318516772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 963862685005709336) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 8855392024062220468288) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 1099000917779185732) (lf 121510733455517) (lf 121510733455517)) (node (lf 3457325) (lf 1062940778772791334) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 1134996725959720976) (lf 1098976173398392882) (lf 11074117765)) (node (lf 101166412497032) (lf 783712103512260636) (lf 101166412497032) (lf 101166412497032)) (node (lf 1053962173398212802) (lf 1004423672310235144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930637) (lf 936823494652952584) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 1080971125838446656) (lf 13892706439) (lf 13892706439)) (node (lf 30240126951443) (lf 927833887450169384) (lf 30240126951443) (lf 30240126951443)) (node (lf 16107839632) (lf 1004403882979688484) (lf 16107839632) (lf 16107839632)) (node (lf 136905641320661) (lf 1098955282677465100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550643867) (lf 954842291477315600) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023607) (lf 116553870311476) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120885333) (lf 122607492366386) (lf 8120885333) (lf 8120885333)) (node (lf 139104597410012) (lf 882795691481890852) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 417827) (lf 5100699672) (lf 417827) (lf 417827)) (node (lf 1564859) (lf 1080977167783411788) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 114362027933776) (lf 942183) (lf 942183)) (node (lf 3473729) (lf 891806189405831210) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 89620667072540) (lf 1062957271447273532) (lf 13355901063)) (node (lf 2885984269) (lf 8855301932278463594524) (lf 2885984269) (lf 2885984269)) (node (lf 59928820162629) (lf 105012756185100) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 666609714691473420) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155233932) (lf 136352529055840) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325255864371) (lf 954858784151732270) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 1004400584578973734) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 747678906030800916) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 927820694518611984) (lf 86322065875085) (lf 86322065875085)) (node (lf 136901614297257) (lf 136347495694388) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967193) (lf 1098983324787834936) (lf 8120967193) (lf 8120967193)) (node (lf 8658067521) (lf 882795691481989156) (lf 8658067521) (lf 8658067521))) (node (node (lf 30239321546759) (lf 105558217064472) (lf 30239321546759) (lf 30239321546759)) (node (lf 1614019) (lf 1117024657037197388) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 134153237332072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408225) (lf 1098976173398310960) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597722763) (lf 927837191689322542) (lf 891820485338775620) (lf 9597722763)) (node (lf 11068532865973654683660) (lf 1080949679992864796) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8781650092566125297862) (lf 860277698713649172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 747674510937079820) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7748434236364146507923) (lf 1134986279256260624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 1116988373153185838) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433429) (lf 105014769451050) (lf 7852433429) (lf 7852433429)) (node (lf 2056315) (lf 882786895388966932) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 9298275985030361579536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138001260109979) (lf 9298023806540972556346) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 134153237332028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293461) (lf 8707854084876131860516) (lf 3293461) (lf 3293461))) (node (node (lf 8486322021408760414342) (lf 138546787221528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023109831) (lf 1117010363385905238) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 6789140484234552836104) (lf 16443547813) (lf 16443547813)) (node (lf 3178869) (lf 120952453562416) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 909834881834975280) (lf 1106053)) (node (lf 22542605918217) (lf 1135020364117164056) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 9298239996915272777818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 738665112659066888) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 1116988376039227438) (lf 9002956971651933814852) (lf 11476885643)) (node (lf 96218744414351) (lf 7084333443002902364200) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 105013292957716) (lf 1712209) (lf 1712209)) (node (lf 132507124990160) (lf 7305676342096147333132) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46732801187861) (lf 7600761199080276983824) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 963865984212058158) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 1004413778987139114) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599019) (lf 7748515297854340235284) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826977) (lf 981870486713761816) (lf 1826977) (lf 1826977)) (node (lf 1126004372998013082) (lf 9298276008120105762874) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555816989) (lf 1004413780731969604) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522845) (lf 801731996492890150) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 89619861766160) (lf 1062963868517138480) (lf 1409392645)) (node (lf 57727649128457) (lf 1117024657037197336) (lf 57727649128457) (lf 57727649128457)) (node (lf 7046995977) (lf 122604673695752) (lf 7046995977) (lf 7046995977)) (node (lf 16040960235) (lf 990866690986606600) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 981886984287633466) (lf 1171471) (lf 1171471)) (node (lf 4362477609) (lf 7822239234749645635624) (lf 4362477609) (lf 4362477609)) (node (lf 62127843418129) (lf 122605479460884) (lf 62127843418129) (lf 62127843418129)) (node (lf 16309182643) (lf 828739301277106188) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 7084333429808762830864) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 1116992771199516724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 122609640030256) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 747687705076613156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346521) (lf 95661001654296) (lf 4362346521) (lf 4362346521)) (node (lf 8389140541) (lf 981890278326222912) (lf 8389140541) (lf 8389140541)) (node (lf 138553297944732) (lf 108864469794886) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195187) (lf 93462515286058) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 105564055535640) (lf 101162049568824) (lf 1105927)) (node (lf 129205167055019) (lf 981870486713958428) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 1004384090159480844) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091627) (lf 7674728314962298044424) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907429036952849072140) (lf 138546787221539) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816619585683) (lf 7896161319033439420456) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438002440724053245970) (lf 891817740586237988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461525) (lf 8707800028486463782924) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111115) (lf 864770298393133072) (lf 14698111115) (lf 14698111115)) (node (lf 35737953542169) (lf 113256140750900) (lf 35737953542169) (lf 35737953542169)) (node (lf 991319) (lf 122607492726834) (lf 991319) (lf 991319)) (node (lf 2056431) (lf 90166933192740) (lf 2056431) (lf 2056431))) (node (node (lf 1351717) (lf 131948911951896) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 981902372551442508) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 115461539561554) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 7674728333653995716650) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2751602697) (lf 783718705078321192) (lf 1062958370958917692) (lf 2751602697)) (node (lf 4094042149) (lf 1116978477548535836) (lf 4094042149) (lf 4094042149)) (node (lf 59929625468997) (lf 1004411577950584844) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 6272631652368769122316) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 756683904919994384) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412517) (lf 864786791067549742) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 1004410480183771174) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393785) (lf 909808493555744788) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506840682637) (lf 9150539902853831098384) (lf 121506840682637) (lf 121506840682637)) (node (lf 136351858475176) (lf 8855301946572114755638) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398212635) (lf 111063492804668) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657838145) (lf 1062939679261163556) (lf 8657838145) (lf 8657838145))) (node (node (lf 88859811120682653817520134) (lf 105559559241752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 1080977167783559246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 6051162634893771505672) (lf 7047258149) (lf 7047258149)) (node (lf 3162467) (lf 936849882931986480) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1062957271447273520) (lf 1138823)) (node (lf 57727649128487) (lf 1135023662652096536) (lf 57727649128487) (lf 57727649128487)) (node (lf 4765294601) (lf 1135043453861691488) (lf 4765294601) (lf 4765294601)) (node (lf 16577781959) (lf 6567788562548890320904) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946296333) (lf 105564055535668) (lf 8707809067571555745862) (lf 1946296333)) (node (lf 1071961176664260774) (lf 8043564134837543878696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523155985) (lf 860288693830090772) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 828739301008605196) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 9297861653864642740240) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 8855419035764380090414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 1099000916034355242) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250203) (lf 936830093333495828) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 1134992876326060056) (lf 1826971) (lf 1826971)) (node (lf 35738222026781) (lf 1080969471202000960) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 990899682979577924) (lf 53332555767837) (lf 53332555767837)) (node (lf 3309861) (lf 936839987327270950) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 878307490117713936) (lf 1062970465587003440) (lf 4630683653)) (node (lf 92919941079177) (lf 7084306414808068325404) (lf 92919941079177) (lf 92919941079177)) (node (lf 860169) (lf 105012487749640) (lf 860169) (lf 860169)) (node (lf 16040943819) (lf 7674647250169005228040) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 1135009371618508858) (lf 9731956875) (lf 9731956875)) (node (lf 7583834161) (lf 7600923341861002149928) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192721) (lf 860278799299035172) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867093) (lf 882782497342455820) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3825410069) (lf 783705506442493968) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1135009369000722484) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 129755190755376) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245789) (lf 7231889378995314442276) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6510092321) (lf 963865983540641816) (lf 6510092321) (lf 6510092321)) (node (lf 68723570810909) (lf 1116998268757999680) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 1004417079669555274) (lf 778319) (lf 778319)) (node (lf 3359031) (lf 93465468076074) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 131952334995480) (lf 882806689014251576) (lf 9597689991)) (node (lf 1053944578863022218) (lf 7084387479601361141788) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688581) (lf 860280996711710732) (lf 51132458688581) (lf 51132458688581)) (node (lf 131957302051044) (lf 891787499989942280) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 114908697059465) (lf 1080977171206242382) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376620322978) (lf 1080956277062631464) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211795902611) (lf 122606553202724) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 6567779561946705330196) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 8855301925681393827856) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279119897) (lf 116554675683380) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967253) (lf 882810542673657912) (lf 8120967253) (lf 8120967253)) (node (lf 2023647) (lf 801730897652367396) (lf 2023647) (lf 2023647))) (node (node (lf 125905424130181) (lf 100060658843672) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115624272032) (lf 119853210615884) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892547) (lf 120959097700444) (lf 1892547) (lf 1892547)) (node (lf 3408207) (lf 936842187961401386) (lf 3408207) (lf 3408207)))) (node (node (node (lf 756683911430455428) (lf 1080956280485314600) (lf 1062963868517138492) (lf 756683911430455428)) (node (lf 7315365937) (lf 8043735265026314502172) (lf 7315365937) (lf 7315365937)) (node (lf 100344827939109294114947084) (lf 1004418175020449804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040714415) (lf 7231862344203410636812) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 79169937670160) (lf 12013707411) (lf 12013707411)) (node (lf 64325524332597) (lf 8043645202929371578414) (lf 64325524332597) (lf 64325524332597)) (node (lf 46734814781461) (lf 1004423674323501094) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032761) (lf 1062930883168043028) (lf 8121032761) (lf 8121032761))) (node (node (lf 990879889489084564) (lf 8855419019271705673744) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064487979) (lf 8855364996966898057270) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 122609640030268) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 882795693897973796) (lf 3293443) (lf 3293443))) (node (node (lf 100616656707719) (lf 113254932774936) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 9150548947436481200212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 630578718649188360) (lf 7852564549) (lf 7852564549)) (node (lf 3211625) (lf 1062950674377408560) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 936859778536783920) (lf 1335435)) (node (lf 31339370061861) (lf 1117010363385823256) (lf 31339370061861) (lf 31339370061861)) (node (lf 860231) (lf 860268901815189512) (lf 860231) (lf 860231)) (node (lf 8121098345) (lf 765686706665242632) (lf 8121098345) (lf 8121098345))) (node (node (lf 86321394720907) (lf 927841589735833654) (lf 1062963868517335120) (lf 86321394720907)) (node (lf 3288719401) (lf 9297942731852075089960) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192783) (lf 882810540257738772) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 909804095509233676) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 756683907336044560) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 1135002771931267118) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206549) (lf 12818284592) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072701) (lf 9003001981259928535060) (lf 2072701) (lf 2072701))) (node (node (lf 1564815) (lf 864783491727163416) (lf 1564815) (lf 1564815)) (node (lf 68723570860085) (lf 9150512907644345892928) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556749) (lf 1062957277017636932) (lf 68725718556749) (lf 68725718556749)) (node (lf 3309863) (lf 828753597881057318) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 1080971122617221136) (lf 828760191998033970) (lf 11074084997)) (node (lf 101166412513444) (lf 783712100559470620) (lf 101166412513444) (lf 101166412513444)) (node (lf 50032947060747) (lf 1004411577682149384) (lf 50032947060747) (lf 50032947060747)) (node (lf 15772246187) (lf 828737105206640648) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 105564055797824) (lf 11745222795) (lf 11745222795)) (node (lf 91882494649641645491159056) (lf 8855301938875533361192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131955422773392) (lf 105014366699556) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434528969722038816768052) (lf 945832893065166860) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6107389979) (lf 864770297587728400) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136309) (lf 1080969471201902644) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553853078) (lf 860288695843356722) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105000128748) (lf 801730896981262372) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 303139) (lf 1135002771930857496) (lf 303139) (lf 303139)) (node (lf 516151) (lf 9298276011418640646208) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 1062972121162809418) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 828755793951522858) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 138549404860440) (lf 936856480001851452) (lf 11208351879)) (node (lf 3288686605) (lf 7822284264148849655836) (lf 3288686605) (lf 3288686605)) (node (lf 51132458688525) (lf 1004400582834143244) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 1098953083654569992) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817673) (lf 1080983768276009050) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538930286643) (lf 819750793317351470) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929188018558074372242) (lf 860280998456541222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 738671709728833556) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280076) (lf 79171280273424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 66524279021593) (lf 119853210615860) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120868889) (lf 105015709335608) (lf 8120868889) (lf 8120868889)) (node (lf 1126035162746568894) (lf 828752498369429540) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 125355399856260) (lf 864793387331960856) (lf 125355399856260) (lf 125355399856260)) (node (lf 565315) (lf 131948912312396) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 129749620686911) (lf 1925283) (lf 1925283)) (node (lf 3391835) (lf 97860561813552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92368641532038) (lf 837765199141748782) (lf 134148204068924) (lf 92368641532038)) (node (lf 7315169293) (lf 981870487116922908) (lf 7315169293) (lf 7315169293)) (node (lf 114912858300615) (lf 1062972117002059788) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722499121) (lf 8707601870102859120652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013756563) (lf 79171279847440) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 9298023799943902789678) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241820693) (lf 1099000915765919782) (lf 6241820693) (lf 6241820693)) (node (lf 136905708437688) (lf 9002812830075578630164) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 270363) (lf 1134986279256850448) (lf 270363) (lf 270363)) (node (lf 94905178124558541550600218) (lf 7822284280641524072506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 14966128700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490065) (lf 8707773020082839044132) (lf 3490065) (lf 3490065))) (node (node (lf 6715398561535624495238) (lf 6443073560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6912860231) (lf 981902372954128470) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 6125057697579801018376) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 111055640952880) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 1098989367538040880) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1135026961187029016) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047094341) (lf 860278797419986952) (lf 7047094341) (lf 7047094341)) (node (lf 1925227) (lf 74770817613832) (lf 1925227) (lf 1925227))) (node (node (lf 79174300680324) (lf 1135007172595253302) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622121) (lf 92365419610152) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583965261) (lf 936853735786283028) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 1062926485121531916) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 8855193839290336739344) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669463) (lf 954863182198259764) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 122608834625584) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329366077) (lf 6789149506826970382372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2214830105) (lf 92365419511832) (lf 2214830105) (lf 2214830105)) (node (lf 4362575925) (lf 9150539929242110165056) (lf 4362575925) (lf 4362575925)) (node (lf 139103053766813) (lf 1004413780866187334) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359023) (lf 882796793409601574) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 95668450738200) (lf 8707755013380910923826) (lf 13221601413)) (node (lf 1400875) (lf 9150368772665060474908) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 105012488110088) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389533805) (lf 990866690986704904) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 1135012670153392192) (lf 13892968591) (lf 13892968591)) (node (lf 63225610018867) (lf 92365419806760) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728595) (lf 105014366797860) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 7674728317161321299980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 79171280076816) (lf 14698127515) (lf 14698127515)) (node (lf 31339772715033) (lf 119852807847988) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839167513) (lf 882810542271004722) (lf 5839167513) (lf 5839167513)) (node (lf 1056879) (lf 891802890870849572) (lf 1056879) (lf 1056879))) (node (node (lf 1351843) (lf 116553870114840) (lf 1351843) (lf 1351843)) (node (lf 1564855) (lf 1117005965339246668) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 122609505992784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 936842186350624810) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 837759151358033948) (lf 1098986069003108412) (lf 13356032135)) (node (lf 7315218469) (lf 9298023790048298139676) (lf 7315218469) (lf 7315218469)) (node (lf 44535388872717) (lf 122604942229516) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 7674512144379207122956) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233928) (lf 138549404860512) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538661834789) (lf 95663954493486) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241820755) (lf 860288695038050342) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 801722100888240148) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230805) (lf 8855364976076177129488) (lf 121506572230805) (lf 121506572230805)) (node (lf 136902151184553) (lf 138546787385396) (lf 136902151184553) (lf 136902151184553)) (node (lf 991257) (lf 1099000916973879352) (lf 991257) (lf 991257)) (node (lf 8658034785) (lf 891802890870947876) (lf 8658034785) (lf 8658034785))) (node (node (lf 56628540153895) (lf 927847081589604376) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630403) (lf 1135039055815114828) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 134155384815720) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 101159096746032) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10403029131) (lf 963865988708352046) (lf 8707755023276515573828) (lf 10403029131)) (node (lf 1433647) (lf 1134992876326617116) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 1004392886789505044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 8707610877302113878028) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1220629) (lf 6198808649475800924176) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 9150512897748741242926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 882810541734133802) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 909808493555843092) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319067) (lf 864776894657298456) (lf 1319067) (lf 1319067)) (node (lf 138001260044443) (lf 1135009369000869946) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 134155384815676) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 1062939679261524004) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707295297670) (lf 963883575726948376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575865442498) (lf 1135024762163822678) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15369543845) (lf 738665109706276872) (lf 15369543845) (lf 15369543845)) (node (lf 3277173) (lf 6979813424) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 1138821) (lf 3187075) (lf 936856480001851440) (lf 1138821)) (node (lf 57727112241189) (lf 116554675683352) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436399685) (lf 9298276025712291807322) (lf 5436399685) (lf 5436399685)) (node (lf 6912794663) (lf 8707601867903835865096) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 1116999921649516590) (lf 9003002007648207601732) (lf 13624369291)) (node (lf 131403384971431) (lf 783718699239850024) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436465229) (lf 122605479002132) (lf 5436465229) (lf 5436465229)) (node (lf 16175186156) (lf 7674611223571009454092) (lf 16175186156) (lf 16175186156))) (node (node (lf 83418980840614172431630340) (lf 8043483056850111528976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 8855401021365870575662) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 122606955855914) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599003) (lf 8117450179329202356244) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269911) (lf 85768349646872) (lf 1269911) (lf 1269911)) (node (lf 9224227823600260169882) (lf 927847081589702720) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 1004417079266902084) (lf 68725718605901) (lf 68725718605901)) (node (lf 3490079) (lf 828753594659766310) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 819744752043212816) (lf 1098992666072973360) (lf 2483134469)) (node (lf 57728185999369) (lf 1135039055815114776) (lf 57728185999369) (lf 57728185999369)) (node (lf 860241) (lf 860285394489851912) (lf 860241) (lf 860241)) (node (lf 16846266603) (lf 74773770403848) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 102265520914490) (lf 3154255887) (lf 3154255887)) (node (lf 3288670225) (lf 819747497601056808) (lf 3288670225) (lf 3288670225)) (node (lf 7584096337) (lf 1062972117538930708) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 7231952416195958210572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 783705505100316688) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 864793387331960884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151175) (lf 120959097602096) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672121417788) (lf 8707610890496253411364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830169) (lf 864786790262095896) (lf 6509830169) (lf 6509830169)) (node (lf 68723839311901) (lf 8855419045659984740416) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297895580) (lf 122608834904134) (lf 138553297895580) (lf 138553297895580)) (node (lf 3309875) (lf 882798990016774186) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 117658683621400) (lf 1062950674377441336) (lf 2617319431)) (node (lf 837765199679471754) (lf 1080949679992504348) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140427) (lf 1004392886252634124) (lf 51132727140427) (lf 51132727140427)) (node (lf 139104396091621) (lf 882780300735184904) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82209907429036952849072136) (lf 138551552344140) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213631667) (lf 954855486422417448) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020455122562727954) (lf 1004411579561197604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 1062926485121990668) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698373275) (lf 7600923328666862616592) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023605) (lf 1080977167783411764) (lf 66524816023605) (lf 66524816023605)) (node (lf 712729) (lf 1099000916571226162) (lf 712729) (lf 712729)) (node (lf 2056415) (lf 1062939679261065252) (lf 2056415) (lf 2056415))) (node (node (lf 3557105701) (lf 136347495333912) (lf 3557105701) (lf 3557105701)) (node (lf 96718788228421268288241696) (lf 117654187327564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 122609640210514) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 8707746001783609655338) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2751668233) (lf 92369915904040) (lf 990902974870536252) (lf 2751668233)) (node (lf 3288637453) (lf 1134992876326453276) (lf 3288637453) (lf 3288637453)) (node (lf 51132458639373) (lf 1004413776973873164) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 738667307924226060) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 783705503086870544) (lf 5570453523) (lf 5570453523)) (node (lf 64324987412501) (lf 7600923345159537033262) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045651) (lf 1004411579695415334) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131113) (lf 936830091722620948) (lf 8121131113) (lf 8121131113))) (node (node (lf 121506572181645) (lf 8855401004873196158992) (lf 121506572181645) (lf 121506572181645)) (node (lf 1116998273120780456) (lf 9150449851752004452406) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 104576584825608357357895706) (lf 122609103093820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 1098968476816998436) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 1080969471201902616) (lf 100617059377319) (lf 100617059377319)) (node (lf 125358554259650) (lf 1117005965339394126) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852630117) (lf 6272523563778688778248) (lf 7852630117) (lf 7852630117)) (node (lf 3195235) (lf 945857082320945200) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1098986069003108400) (lf 1204359)) (node (lf 31338833174537) (lf 981902372551442456) (lf 31338833174537) (lf 31338833174537)) (node (lf 663623) (lf 9298276037806919712880) (lf 663623) (lf 663623)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 131952334995508) (lf 1062958370959196230) (lf 42333143965709)) (node (lf 1071961176664260750) (lf 783718700582027304) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223439) (lf 1004403881905946644) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 76969840869388) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771907383428) (lf 6420223621556246741008) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 9298140893534214635566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 105015306240048) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250171) (lf 8707800032884510294036) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 783718697226534936) (lf 1237135) (lf 1237135)) (node (lf 68723839311931) (lf 1116998268757835840) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057741) (lf 1004423676336767044) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326245) (lf 91266444820518) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 927831143100301328) (lf 1098999263142838320) (lf 4630814725)) (node (lf 101716168335497) (lf 8855193845887406506012) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 122604673794056) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 828737102253850632) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 105564055633984) (lf 9731956871) (lf 9731956871)) (node (lf 7583703057) (lf 7822284270745919422504) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595473) (lf 1004393987374891044) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867061) (lf 891789696731414540) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 8855220860888101011472) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 105558217064500) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 129757338239024) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067180253) (lf 7674611236765148987428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805813393) (lf 95663954444312) (lf 10805813393) (lf 10805813393)) (node (lf 8389107741) (lf 1135012667535917120) (lf 8389107741) (lf 8389107741)) (node (lf 1827035) (lf 1004418179181199434) (lf 1827035) (lf 1827035)) (node (lf 3424567) (lf 1062942977795948586) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 131954482479128) (lf 1062950674377801784) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 837755299040804892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710789) (lf 1004396184787566604) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168874) (lf 8707754990291166740488) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 88520417976457) (lf 1135020366734786638) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 1116985074618466344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605361361107) (lf 1062972118612672548) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 6789140490831622602772) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569877) (lf 9150449830861283524624) (lf 51131384569877) (lf 51131384569877)) (node (lf 35737953443865) (lf 1080980466318344244) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510256153) (lf 1004411580903374904) (lf 6510256153) (lf 6510256153)) (node (lf 2023615) (lf 7674647265562168016932) (lf 2023615) (lf 2023615))) (node (node (lf 92370051022980) (lf 954863182198259736) (lf 92370051022980) (lf 92370051022980)) (node (lf 12953567416) (lf 1080983764853276748) (lf 12953567416) (lf 12953567416)) (node (lf 1892515) (lf 122610311299164) (lf 1892515) (lf 1892515)) (node (lf 3490127) (lf 8707800044979138199594) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79174032212100) (lf 1134999476013858856) (lf 120953259130940) (lf 79174032212100)) (node (lf 7315267597) (lf 8855392004271011168284) (lf 7315267597) (lf 7315267597)) (node (lf 44535523139655) (lf 105012756545548) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 7674584201973245181964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 927820693310210064) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 864786792409727022) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 105014501376038) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 1098959680723877908) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889489084556) (lf 9298140877041540218896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 32439015923739) (lf 9150539923744552026166) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855819) (lf 120959097602108) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375377) (lf 8707745998485074772004) (lf 3375377) (lf 3375377))) (node (node (lf 127005875314855) (lf 116553870311448) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276495052932) (lf 1080980466318442580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 7674476113383164837896) (lf 7852564517) (lf 7852564517)) (node (lf 3244397) (lf 1098979471933243440) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 990902974870536240) (lf 1597579)) (node (lf 26940786647049) (lf 1135024762163740696) (lf 26940786647049) (lf 26940786647049)) (node (lf 581641) (lf 1004384089891045384) (lf 581641) (lf 581641)) (node (lf 7584161833) (lf 765686707470549000) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321394720901) (lf 100066497658934) (lf 9003002015344788996178) (lf 86321394720901)) (node (lf 4362477615) (lf 819747494782468136) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412305) (lf 1004410478975811604) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 936825693676109836) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558702747780) (lf 7600815242275805528080) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802102669491) (lf 9150666020136072118318) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 14965768240) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732084797) (lf 1062930883168501780) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1826959) (lf 92364077334552) (lf 1826959) (lf 1826959)) (node (lf 4094124061) (lf 7896161332227578953792) (lf 4094124061) (lf 4094124061)) (node (lf 68725718491165) (lf 1062972120760156228) (lf 68725718491165) (lf 68725718491165)) (node (lf 3424553) (lf 882796790993616934) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 1116982327450206224) (lf 9002839868166017318962) (lf 13221568645)) (node (lf 92919873962120) (lf 7084333436405832597532) (lf 92919873962120) (lf 92919873962120)) (node (lf 58829979639883) (lf 1004413776705437704) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 8707691939896383438856) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 107215269396544) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 9150449844055423057960) (lf 1466419) (lf 1466419)) (node (lf 131955422773392) (lf 1004400584444756004) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676543674628493180980) (lf 76972793757708) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537361555) (lf 79169937899536) (lf 10537361555) (lf 10537361555)) (node (lf 35737953558569) (lf 1116998268757737524) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 1004403883919212594) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128732) (lf 828752495148138532) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 319523) (lf 100059182432280) (lf 319523) (lf 319523)) (node (lf 516143) (lf 954876376337989708) (lf 516143) (lf 516143)) (node (lf 843877) (lf 990906280049344592) (lf 843877) (lf 843877)) (node (lf 3408193) (lf 828755796904312874) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 756694358065217564) (lf 990899676335603772) (lf 13355835527)) (node (lf 7315267627) (lf 8043645193033766928412) (lf 7315267627) (lf 7315267627)) (node (lf 59928551710733) (lf 860288693293219852) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 6051198665889813790732) (lf 7584211023) (lf 7584211023))) (node (node (lf 720655664502898824) (lf 1135026963804553306) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579237) (lf 837765192095268910) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206032956583854226) (lf 105014500917286) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 9002749779680795328532) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663780156267462668) (lf 1080943082922934288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719529) (lf 1135026961187029044) (lf 106115288719529) (lf 106115288719529)) (node (lf 991329) (lf 122607895380024) (lf 991329) (lf 991329)) (node (lf 8658067577) (lf 8707691955289546227748) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368103) (lf 1116994970222805016) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 136347495694412) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 129749620686943) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 936846584397054000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92368641532036) (lf 864786796906020910) (lf 1099008059235991612) (lf 92368641532036)) (node (lf 7315365901) (lf 9150566931048665137180) (lf 7315365901) (lf 7315365901)) (node (lf 131405666967755) (lf 1098983321835044876) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129454063665) (lf 747674507178983436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 1080943082922508304) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299813) (lf 95663954690094) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852433477) (lf 105014769352746) (lf 7852433477) (lf 7852433477)) (node (lf 16712122552) (lf 828743699323617300) (lf 16712122552) (lf 16712122552))) (node (node (lf 270351) (lf 9150666003643397701648) (lf 270351) (lf 270351)) (node (lf 102816351084699) (lf 864793389479493690) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 129755190755388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522833) (lf 936838889426518052) (lf 3522833) (lf 3522833))) (node (node (lf 8486322024707362447522) (lf 131948912148504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5302181895) (lf 9150566962934502342742) (lf 5302181895) (lf 5302181895)) (node (lf 15906676901) (lf 6272631650169745866760) (lf 15906676901) (lf 15906676901)) (node (lf 3506545) (lf 114354578489392) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 872488965) (lf 95668450910254) (lf 945870276460675120) (lf 872488965)) (node (lf 57727112224777) (lf 131948912312344) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436383241) (lf 1004393985495842824) (lf 5436383241) (lf 5436383241)) (node (lf 7315742795) (lf 882780298319101960) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771571798154) (lf 864793393975787578) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737416622097) (lf 1080956277062271016) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436448785) (lf 945860935041040404) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 1098955282677366796) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 9150341744470226436112) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 963870381587218484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 122609103093808) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329235005) (lf 747687702123823140) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346525) (lf 1080956277062172696) (lf 4362346525) (lf 4362346525)) (node (lf 35738221977629) (lf 963875879816708160) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 1004417079401119814) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408175) (lf 936839988938145830) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074183301) (lf 10939170840) (lf 8707800049377184710706) (lf 11074183301)) (node (lf 3959808043) (lf 837755296490618908) (lf 3959808043) (lf 3959808043)) (node (lf 1053955576127045770) (lf 122604674154504) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194637) (lf 74773770502152) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 116553870311459) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 1080956277062467624) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618231379) (lf 122606552842276) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 8707745985290935238668) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 1080943082922737680) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 6443073588) (lf 66524279136297) (lf 66524279136297)) (node (lf 794711) (lf 1004410480989077554) (lf 794711) (lf 794711)) (node (lf 1007735) (lf 909817289648767012) (lf 1007735) (lf 1007735))) (node (node (lf 1368227) (lf 117653515960344) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 963886874261880908) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 1062972121565462608) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 93465468174378) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 864780749122306076) (lf 936857579513495612) (lf 7305658333200028598407)) (node (lf 4093992973) (lf 954848888547278876) (lf 4093992973) (lf 4093992973)) (node (lf 59929625501773) (lf 882810539720867852) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194343) (lf 666609717644263436) (lf 16175194343) (lf 16175194343))) (node (node (lf 936836693155217544) (lf 1117024659922944112) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538661834773) (lf 1080959575597154350) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704933445) (lf 1004403883113906214) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 828743699055116308) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 9150512881256066826256) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565532897448) (lf 1135039055815114804) (lf 105565532897448) (lf 105565532897448)) (node (lf 1794139) (lf 107764957872188) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 909817289648865316) (lf 8658034753) (lf 8658034753))) (node (node (lf 56628540203047) (lf 954868679756480536) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 1135043453861691468) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1099008064269221996) (lf 7315726437) (lf 7315726437)) (node (lf 3473761) (lf 882806686598234160) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11476770955) (lf 981880387217866798) (lf 936856481612562500) (lf 11476770955)) (node (lf 26941189349415) (lf 9150666010240467468316) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 860278798225293332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 765688905688498188) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 29139004497941) (lf 6420169578360718196752) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 954858784957300782) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995510293) (lf 1004410480452206634) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 990873288056471572) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319063) (lf 85767007469592) (lf 1319063) (lf 1319063)) (node (lf 855786745484361882) (lf 9298122885732774887482) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555817045) (lf 891820491177246788) (lf 53332555817045) (lf 53332555817045)) (node (lf 3391773) (lf 1098968476817358884) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 113256140750872) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 9150666042126304673878) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1099008066820014244) (lf 7231862342004387381256) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309941) (lf 129749620326448) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p25872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ee0df81fa83ef06fc0fb41fd837e07f2126c1c104990b2e0e182ca859f070c16744d987c21362269c3e109a507d60df81f488070f7420145378b6214da29ac5b10a6914ce2d8853286470ef41914327877a0c9a865c3bb21950b4e0e182d2859b070c16642d183860b42127c1c1049d10161ee840488030f7420043fd87ba0ff21ffc3dd07fd10fe1ef843e88830f7c22044d787c2135a297c5b10a5d14c62d88530879f0ee41e7457b8b5e15ea2bbc5af0aed15e62d78578a30b0f748c2519d8bee44928b2c3e122c9455e0e09156a33717ec0e950ed8b6243b2881c1c3220543ce1de90f28fdb01043f651998cc61a228cbc0ef0229465614580b900db02c40364797900a1e5a3d7c8050f5d464e02a8198a323198c343518f827605a28c6c1b107a11ffe3bd87fea31717d41f751898c8a191c2ed5187828a045a8c2c05d0c2210128c1c0b9016a00728c0cee91ff6052c74c517f854e0aa44a6517d89c213ec27b8f04a2f71c1c2ce873689ab0f8426a5179877e02c4873508389de420a3c2c7c10f0945de3848380a2eb09141c043ed806e0fb28b7c5550a9a14ec508513b8cbe19742ed4ba7974e44ec4ca833b132544ee1a9834115412e9e1aa833f06a2272a5cdcb9b174212fc5d350978bfa44ea843cf15210e13b484b44d58d4a13525b3cb6722dd40a68078eef09da40a226ac0f909a945ce1ef86350bb50e0e1dd838296cf2d9c1a7833915512d9e55b833d16cd45c602183eea2df274c4d0833713d145b607784d6a2d7458c8b3516985a6007412181430709459e02881faa2cb16bc2d884d0a2c7183c3058754858306ec160516184da09dc733515f8e120e0a8aec3e109a90e161dd8384a2b70eec3848384a2b304ec0b751578c6a02241264291877e0a421e6c3b903620f320eac1bd0bf607528aad1551d163a0412b8eb89d17427c1298e8aa2ab39fc74782611d3942de13590b6a2a70a348a8c66b0cce176a8a7c98b011a23e259bc1bd04560c9c0fe4b25a182453c59b8b1b06a62c9259bc33906822cda8a7d0c1138e26dc19d89b8a29b00fc087514b8e861bda5e7cbcf17ba160c5ea51499f16084c80551478052451289ec1bd227945162f483e48f8b1f5c3e251438bf61b1a3bdc7d70ef5450601d81cea27f0d5435a513d8076075289dc0431011433630890cca27319641db82a3014e0a0a89bc0b101b50f263ac83b1035a0e941e451358eb60f1a899c5a90ec212b42da513183660f42897d11d0ea944b61ee85b30b6210123d1c8070f45037e31e863f17b1036606f818101b1074e0de803f03a544ae07c84d8861b0ed418651298a72150c4f7512786264332164c01d023e0b24193512580762022891c081087944862d88653003a04dc0cc479d90321e7288fc7db0eff203c3bf511d8e0a1c0c2ed511b81620372051cf411f1a0814711409f813e001c05141f9837e07e288cc081087d43360df90cca22f4094227901487a70ee41ac83d2a22b0ee41e951138e0e167439c447f8b6602f423f511181021102886c5a9035a44342da910f8f7a1f863f187e0a21b06b41e5510b8072438400e51098cba1d52883c5af07761c443aa43eb80820faa882c6c10e6d440e35280f9059d440605881b301ad05ce34a85db0da21b220b8c17102fa05ca87fc2e70a06038c08450fd869e0cf45b050fb8bca072a87cc039021d43de3848754a1eb17142df84009007034404e47ef90061fba879c6df024e0c9a878c00d000e01ba00bc017000e0faa877c4ef01ca0422876c6df024e14ca3bcc78b0fe21de2875c03d07d543a60c0817f05221d2c19450e78cc60a4208bc7070aed044608b8009022101de03f809880eb01dc0028074a1c70f7c87150e5a1c2043a871c635011210fa870c0eb01d2066286fc1bd0456073a86ec3db0bea0faa23fc66d08fd0a3e1df828ea1b716cc3368482a167070c85950d78b6611fa404c1bd03a51fb61ed90d68ed71dac3f647a58bfa434a3c9c79310121e9286cc8090f25435e2fc851707d90a2e1df828aa1ab0f6c1f54791900e1e42869c1bd03a943463ef87738fea1dca329c121024a0072327c6530b82193a08fc123023e00721e8c3b907a1433e383813d0aed11b6320809108d9433602e81faa19706c41e850c987620f22863c0ed059d4316034806b0039430e8618347065e0d0c55450c3a1862d9c1988ab6a1870cd41a58aa0a18342fc860834d066a272a860d0bf16ce0ccc4f450bf868e0cbc1a289d2a17b42ec73f82751f5d42ee134826704a23a2a85cce671e8e098c79450b784de09547e050b58a9e153429c8a1496eb0e445ba50b381da1a6c16750b182fe061c0b750af93f22f5c2a18bc8a15b06040c4816ea14f0c4c1b15037a06e42b48534ea19d4239ac1728ebaa15b42b47b382d7207540de81b82ed05aa0ba47a850a9a1520bb41748f48a15b0b6c1788f4ca1573ce41728fd4a14f429c81bd03705c20bdc7a550379eb20b7481b50a99e6e0bdc7f750a79ea640d41729048a14b429433a86711ff942967ff867720e5428685090a3893a129c2488bb8a143256c5ea84a912ad256e24d849f090e256a72bc05500b206626f9c03d07dd009e01c8114803f4284013801f0046395a013d0a11be6009c6f150a1804200940158de4a13f09dc13682611cfd4276130826d04e63ca284dc1ad078d) (q (ReplayFast.packedGroup 6 0x1b74195524f836649361ae9114a497432c8db52498b260552923c21b1e89491692292471eaa085c7f55247844a087c79b52459c3638d410c8dfaa21701fc0e0910aa48701fc0504a6b894e123c5355241a48209d41378f44a4833a6c1348e729cd3490474682691cd1490613a826f1e6d48fe75582671ead48f67be903104ce3b1a06fc0df181619045ea4beb8a9215545f5523ba4722884508c545142148e62a3855d17f548de2ab854b141548ce2ac9232a46b14fc4cd498d8b06263289ac6fd226948ce2ab8a158a7e285207bc55b215d03ce07b80f3033148c62c785910b0229e2915c03700e5289e915863f144d48be1378f7aa45b120c258522b8c8218f44fb5229800a00340505227834a0e843ad8345078d123624689730912257a246c4a3091a2f9a912c3bb02760662911c13b070947d6125866523e9487690e8c0897d3488c6048977092e2fa2911d223095a12645f3522392e612544af47b384b632d23cecf391d1e096c7d2430d823a0c323ccc7b30f6d0a0e03f82798c56092a0bbc659071608fc13c87990f361e743dd828302ee468a910c24b010601fc06d521f894e48765ed848917d1486e09d915ea1a31a6c364479f8e021e7a062d0d101891dde3b081ab0eed48660188098a42f13242995215862608da909c5f30d8d079602381e4a27319b489c52118516063c195520f8dfa1c9a906c03300dd482e07682caa413049c29a52078152029c57e51358eb244d2902d1830521480e2a18bf6a27302f4148479f847e44e43cf8374861b1b34186520188fe455c5ad51ff801e043a8fec14103311f961ab91148f3f1ecc3cf476b8ed61f928a2c1e70522063c1944b5b817a45124e3c9c716b5462e01e918aa39b0eec8e651fb8066442400e51f9831203728fbc03707d147d631a90d6a3e71834201516b835a45aa8f8c0ed0225445e88b9006a3df17042e886c8a3db17ec0e851eb806a47a62fb90d28fab1f543ed51e79c46401c21290228eef195c0548776a3cb40941398f40a3c707c4162801c827304dc09c90c4a37f025c8904131826246fa8f0c137027200728efc13f033146fe1cd91be8f9b1f543e651dd8276456a8edc137021605b28ecc7430e71475e74c8e91089a3a528eac23f1f49474e228900ca3a31b5c3aa51cf8862196e32d8470a39b1c2c1c1869f8d3e1d528e5c03f21a547268e4846708aa40128e4d00908a2405a8e3c633049d471605386590eed470e2c98759076547063a28384a37f1bfc1ba51bd8c560922743c2671d0d46ee3f587b6a37300f41f451b785160a44333824c8f8f1e3c3e351b58e0210c42b351b3815611ca8d8c7110af5271e2ac89c6a35f079c592467f815211cc20c867e902f39bc74382511d2d1e163c28816a35b02cc06e51ab80a207e28d4c7590b1e190489ad1350765469e2fa83e6a34b17dc0e8473d827a15e2340c611080519ee340873d0cf5468e3b190c8a34316c426490cea2ff02c4147517d806a20228bac0b1228d45ae3b290c9221f443c1d95169826205528b0c0810141454e3df87f88fef442403847e187661f843fb51478cc60a3a8a2c66d051d40a68be9028a26b1c9c3f587daa21b084c7a25109809a013c0cc476d80061db23f3c17b0fcd1dde062867d0eee1fe287fc661090143ee3308688a1d300d40e7509b8cc60a32745c0f90d4a0b425d3c1c322d12cde59b81f885930ef41644b67877e454a40ec1bf22d5206e1358e8a90330ec4886480f854a45fa406c3bf22e9201e2349146900b1c1488447fd84e645823facba716cd1fce1d891348fc70f548a247d7830643a23e7c1b521f516d601690fe87970ec41e54283876e0a0a1d9c5a90b690c3e1da830e83cb06dc0f241e1836e07820f1c1b703c50c461da831086170ed41854309876a0c221b9c3b306e5072e0da81ca858706ec16147c18762426a1e3c3b1078d0f161d883c487cb0f541f244c587b213122b3c5ab0acd11c62d684708f7f1f043df47778f821dda0bdc7e302f51e0e3f187828f6b1f8c3e747758fc61dd23c7c7b50f1d000e3eb80028fa71f5c3e947f18fea1fca3cdc7f50f351eae40287aa8fd7203c40647d5901e1f523e4c80f0f911ece40787b28f9720643e547b190321ec23d6c8190f591fa63f887fc8f0f201c3c34767900e1d9a3e8c8070fa11d0640d87408fcf20743a045bd8fd216f23f2c7e70b791e1e3f285bc8edb1fac2de417b8f0e05ea001c76d00051da63b480028ecf1d9c001519f8082144c1f7437587660dd2239c5ad08e5131e1ec84c6a3170f6c8c551878b5e461a8bbc3bb22ed0fb61ed83ec822f16bc08b5167837e459a6f9c3db1be545c61ed9170a2e707048b9515f8776457a8b6c3e122d9449e3089126a28306f48a05133835644ca89bc1b3226d448e1ef9122a2571a94895511187be444287ac05321e944661ef911887d70f6c1f550eb87b643aa873c3bf21cd433e2ce90cea1bf00fc86f428d877e0a32149c3bf0525073e0de81ce83a306f40e844838b66120a123c1c1048d092e0e0824a8493070412445758b5e15d21f4c3db07d10fbe1ed83ee87cf0f6c1f3444387be110a21ec3df087910ee1ef843aa18f070c863447d8b6611f223dc5b308f512062d98480864b0ef41924329877a0ca2195c3bd065513461f084d0870f0eec1c3438187760e021bfc3bb06fd) (ReplayFast.packedGroup 6 0x44f463b41c987760ef416582cd0b8617441df8013049e1a3407082410392052c2f385e9227a317c6268c5104fe140c01682f3077a0efc1dc8ad518922b622f4d13d1885179e1dd83bd059a170c93f85e7227a317a2f3d13d18ae08c4608842518dd07262af81c90bda179c6608c5f251236520e4c55f07760ef495e85e90392334463b92891bbd157e15b855f0be217bc6c8455f8abe30cc6e292c10482157c6198c4319b231ac0178c9d029608046284c8d801a0272631c0311be5026e0048013013530ce1dd83bd0596305600480130139157e960802f048233640a5855f065a080c60a8c9f252a32a464684eb0d1e072c3c587e9186530560a5855f04064b0401782ef03961e2c3f48c151bb6318c2e8869b1b0634c41288d0a9bb7140c631868d18671ad43718c32982b052c017820305de072c3c6877b19b231ac07284ed2569157e960802f0482157c66c92c7182a31ac6218c9d1b8b4a5463b4c15982a00bc66c92951b8a376c64ec2fb2586072a60ac423182a034420d8c9ca58f052c10081ff077a0ee41af8d10a583090466c82b70296362464a802b25824af496181cb258b080468c52c38d1e13bc07287890f1a1e2c3e8877b0fd2131408385490d694b0617d8d90a57f152426252bd856e3642120c3bb077a482a0efc1df04821e1a946c201040634426c1c3bb077e4a32310c6e90d69157e21082b707760ef42af920b1b220bec64a455f99b236241ec8c5f0296181410382b7036e0eec1de83bf0596482c1668d9101c2004c64a868d0ba200ac277824f0f9e33f43c487d10f0e131c31086230abe365489f8d82a57733f495cc27f1a314ade1dd83bf0c564a3295ac12d020d4ace14c82ab15e1323617882fb19194ac637186b4a55f16fc89e4c33877a0ee45924c218b9219420a5cc211866052a93ad275152d4ab637992ab8dd2271a954c6490ba21b1a8aec0ef0a1e4572953c005001e044a6d2c3bd077249a26c8c3bb077a36640e48d3c986730cc6d28d90a51b01fc1274da5a51a35fe2048da498674a3421084151afd30860a58c21077e0ef42df81fd00a24a3461952a58c421e1a619cc33082e10b46d24c339866105461e40f78a4a2f1c07b89f0a547156c5e352a18456074a94fc9f925374a6c5b445258a4a42bc2a0854913e94a762e4843ea5370ce41a08b8ea533001486a4c218296308486a52978ab62fd294ac3bb077a0722947c5e105ce4a3a949ca1b0b022882948ca1b1803150c6004d018bde0b940e5496992d223e42a18972998b1bdc5924c6387760ef4166477981c60b8c3bc4c21a51a0eec1de83bf000a001c01b8043007a07f42e4824f18c63084680825b198930861dd83bf049e105c60c825b18414a3e3488cf098c731bc631841918214a361de83bf1ab7184402e81fc9aab355437686eb1bb535566aa86e71ab544fe31491109be701bc006809a99e7014c2014cf18dce13ec35a4ce18bf214446f94cd987760ef407c86a505a5335e314864899ab2ec41a08b64995b0eec1df926698ff0eec1df91bc98930cec19c8c48867f1a44071833f05821e9c3d1877b0ff644fc083433f867a0cfc624c1070ffe1ad20a5ccd5029633c4670826d19ad052e63f83bb077a33840a582f905be33cc66c81c98d360b320a5c1c9195a4a246248c7f19c2052c0c1818b02d20ee452081c9195a4a241dd8183031633841d18169071628fa944c5f722792cb61c68b2c99ab4a241de83bb241633640e48cad007e0efc86985c10bee09246788cd50c6e33cc3a483bb19c21cd4170871d25170db45965289839232b4943c03f03a94a1628a928382ce044293cc013022533be1de8ce387720d8a0e4ccef03921084671402782ce009a938c6990e621b2a936ca41147e0e3c524526b8de2498e37389c6839307240e29263046d499e03f8246a4c700dc93190d48ef3041c3bc87cea4c7335c2fa826919e13376592829d8e9e1bd20e4c1c919b2498c14e4c1d8fd21e2a0e4c1c9195a0ef41dc926b053b0ef493683b916362a5c1df829c839349b41de83bf0772307493f8cd9212e338c0e4926d077a0ee46798cdd18fe49e4016850324e22c6c34882c10f4e1e8c3bd87fb020e1ad41a99266a4ff0eec1de82cd0596170c0048808a4e3498c1738cd899bb33cc1dd83bd0772482c9388cd905b63374934d26f06c107260e48cf30bde17b493f41c9a4d232b42f881c919c61fb463f5269a4da0ef41df83b9183b49a458d8a97053b0a7456a41c9a506307493683bd0256264c0e489b6a50717748be8cad0be2338c940c03721a949fe656909719c549b61de83b906be49b293ec5f907d949ee34886b4a4f30eec1de80e101c60b2c66c52778d3245b2936d26d0772337493ad275066e0cf44dc527593220ce454d5273877a0ee41af527199e60ef41dc8cef24de271c1b086e919b949be3a786f0a4db0ef43a783b924c633649368cad24d233cc16d8cdd0de20d82936d26319b20ef41dc926b85ae499a934d26319b20ef41dc919b18fe0b64933c35f19b90a7614e8cd6a4cb00d42fd8808a4c70eec1de82cd0596482c2e1869b001231fc4048cf305f632b2930c3bd077e01440fa50ff895e43fa92fc1c1037e0a3234fc6a30d3d49762fc90eaa4b71af43629150a4b318ac324465b8156196a92bc74b0d0d495636086f4a4a702b4057801ca4a3))) (q (q (ReplayFast.packedGroup 6 0x27046268db3130a144428a8d93194a11446388d752512333417a853f138526164fe874d0b6626124e0c5250c8237623d2c0430f4914962d989c11bb228646de8525193e364c2588cb10965149667d89c113fa1d1c4fd87350d82149267dc9c1003627f42d885af19f627cc4f784bf1b8e459426a84d30d3235146528ddd05ce26ea67dc5af0b4237643a38c9f1b2632a46d9845718e2338439a4ca98b5e16cc21e843b000e17041f74c9f9952113c6d94a198ea212143428a19143a27d42458a1e943b122424a89f6943316cc4ff89ed93da128450049c18b5e16cc6268db313822874502843113f527066268db300361cc44fe874d0b6627044c2c6f1130a10c44ff8541140526162d78a1913fa1d343788984938327f43a686f10a49006e2d78dcf0036327c6ba83ab13811c8e8dd8722999317ec89e4c9f943a327c5114c738b6216bc6394cc18b6216bc2d983fd07fe1724006844297eb0cac1b142c9a50e1cca00dcdcf13fa1d1c2d88185031a16bc6ba87370e722704164801b02de00e4944913f199a36cc16e8d450d3603b48ae81131b8e1b042b08a19130b150450d401b85921d1c39b801b13fa064c2d881850e9a16cc08886c10a1e371c2938da7230a2614076832b07a20d8a4c2c5b30b62043c00283fe859335d46e78185031a16bc652816d029e261c16489848fff1ffc35b42c98b0225fa00dc01b17ea37746ab8dcf05920bcc6608ca497eb373c5fa8cc91446161c4fa4cc98b06327e2c089fa97eb373c2d78a19143a163c4f9401b803627024c6c98d17ea28642c98a1c97eb16142c58a229383373c164c5af138627042c089ba8037355c00d8ccd05d235d200dcdcf1992006c6ab85fb250e2fd200dcd5713fa06143a685af131a327c66681bd0bf644f4638814d194a453401f86f70026006c00791430592334688a90c0993f355c0c985b10e9a16cc64f4cc99aae373c4fe81930b621d342d98cc919a2333464fc2ef05ae32946a281112166143c64f832899a3355c0c285af0bf644f46389287194a05344c389850afe2604360898b068e44544be4cc99aae1d1c0c2818d1aea05bc39c82e92512333264fd1851b8e149c6d34bf5830a0634652816b227a0bbc6664be18b6216bc5fa85b317c22f1c8918c9e979716c42d78bc50b062f2a660c7470d521ccc1788c5b199932c66588cbd832e06142fa928121d6035a658c7510d0d32a62d785b32246313463884691bb127f62d985b113fa16bc50789f1196232a42188c711bb236cc13190e31a0d32a62d985b113fa16bc5078c4d195132c62d985b113fa16bc5079123195327c464fc4311b6532766198c70992b16c42d7868d0d1e31b4648c0ef09b132262a48b5289a716c42d784d2990703b48a64c7b8d32459263bc1690b45134e07784d298e70f848954c6f8bee45f2635c2fb0395318e63291851895316e2fb91ca989b16bc2d98c498c5210ea621c05307fd30ce2d885b30816319421283ff00a6304a608c7590e512ca6388814707092b5e8e491d695ab396477284511dc5295e0df81bd04691a0602e8680946b15f42c1857714ad26364c2898d130d1f8e1b5824c8fa71dec3e992bf020d012e02581e28edb096c70c45eb897a15f42ba856108aa2f022f4c5611781179e31586508b7318ac326455f8c6a1102262c2251e910f8e3c587e919e10f5618981fa849f1c2439a41e1a1b21da20efc313059d021e04380890709077600980a082130e340e481df03ba07842f3810905ba0b8c64841098bce17c401784db049e324451a80e30f1a1dec08481490846106c61683d51ad1093e2f385f1005e136c2af878d0ef6093c071810902921084211841b187a0f546dd424f82960eec1df8cad19060db41f18ad683c317a462d41dd83be0e340e48c5f1a7a052c64a81dd06063534171802b1abe07842af85eb1b2a4adc12c8cfc83c3357c69e8c9501c60b8c01584db077a0ee43c4878d0f161f443bd87e90212041c0a78d8d03c236641b185ef0d224ac20f0c0e309b6141c6c48693049d07760a592c500560b8c071814b03ba0782120c5ef0d22072c16087a30f1107861208789039616e42db82c10f260782120c7910f4609020eeccad2575076e0db81db03ba1db21eac0d118c50e3e01880a083bf0e340e4838f1a72357c6488c5b005e17c417180e3146a1e343bd87c503be35dc1ea87e30212113c0a48d6501020284018842318590f5627c8c9083bf00bc2f88d3919220b8c51a878907aa4adc67d81df09da13fc2818d6b1ade13146bd42bf8be61b2a0efc14b036e0eec1de83bf163a2cac56d82bf03bd28d60a581cb040234521c7c38d071e17a612c8273189a31fc639438f871a07241c781c91a7a0b740a583bb077e17a467e836d25722b5a2f4d2b704e636522f3c4211a85157e0a581cb040209646568cf687c709fc642438f87760e3c2af8c8905ba2cac1b683e28abf0eec1dc82f516560e2c598438f871e13e4644438f871e13e41f144c58be649c21f1ccad19050e3e16e836d07760f8c594438d99821084665424f8a8e1312120c1e10b760b020e4c55f039233641dd83bd0596482c16680130d360eec2e883bf049e32c46688cc9198231ec276814b197a0be4120827f196909061dd83bf07722b6c56b8ad90a420e3c1c68ae10b3e28d20e4c3bb077a4a5416685c30392) (ReplayFast.packedGroup 6 0x19cc2de822d23361bcc63c86e915a116f620c8c128acb327467d8c60837306e42ef92a485931d1c3b38565059215943b385bd007e075430d8de11ba61c846be461b8c361c6c38f8d788c37374438e8d708b7b15943b387510d0e00fc00d874d0b5e07542de86f30c361dac6998d130dd23034603858117bd1dae0c291150ed619cc6f08d590dd20ab45da476b8c3616bc60287ef1815186e6e88d291ba6354c33986e9181d16f601f90df2396073c2e085c30bfa08c426085bd1b1e109461d45bd832e1d4414885af0b6610ec2de861b0ed6037c33987ef8b022f3a3b5cdb50ac2372230dcc0505362c3a2dec5af1a3e34bc69284530c3515963b3802900361d1c2d885af0b66311453c8ca71946177c3b58cab0e661c6c8918c9b07ae187c22988c5118e2f4c2b08ca12256322c34885bd0fde15923b5c029199231123b3c02918b64a24622461b8ac22f4a060c76b0c3500a60148c4d018217ae51a801a83a7141c63d40c1978210dc01489fd0182098c65940c1978200a4060801b084233043b340c193fa022c00d8751032e06143a685fd17ee32a428986f10bd634346e9846b176e29b495081d3051e1a1c6998cf5046219cc13f8c4101ae030449745eb9952022c00d86e70e9a2fdc37887470a261ccc2fe801b0ea21a1c0cb81850b662fa494085ea97d3065c0c285b301b62fa46dc8d210e3619cc6074bf78a2e32a25e0c029194e10dc66785af0b6610ec2e091ca94cb004c0874437805227f421b827504b6342221bcc4d00532f041338029086e2f0453282751a5d299667d801b04ce29925f5c0ed021d2f8e2588d8697a32fac5054bc58bfa45c24b1c5b10b5e258a5e0c43700362f045e28ccf007e434c2fe84211b2d2f262588dac978b00a421b801b084233ec62d8cc2978309bc13b8d1694cb108468d496d9a0e331a4b1c96312da12fc4b346438c560932269c50909a514163028603195e461466344378052326c3218437192e102c00d44378116006c3a68525195632c437886e70a0a10dc2938ca08a4b144429246439932190c64b8a65194e17d42d885b325320ffa532c2750f4a31f2321cc9914ca006a2b2c5650c8529962d885b3084a0ffc0298c168acb19cc6434029811606140c680290aca328c64d816b14c929e62d885b30c0a180c64091851931299622a8cab00361d3437886e714f229942c28bd6946b10b420a8c171a0e32622b2c02907f228d42b284551a992ede2d890ae94f316bc5e8456587f200a42b28a3508aa327c00d86e70b5e372c2b08bcd0b6216bc2a08bc494db1b9c3768d5c946b006c2168415186e341c6ce48bf8b6216cc302860319d246146ce47c38b6216cc302860319ca46146c0456587f200a400d85b10e9a16cc3788a451b0a366c37385650ac2362c20a84c11b02172c1fe4767882a36022b2c5b10b5e4a445fb45638aca158c3f345e3806608bc2c6c05100e5130e2d885b319ea46146d544c18b6216bc64843f9803610b41fc44378b6216bc2d98bf717c610c45e443f99876341c20a8da2808b16c42d986050c0633b48c28da2805328d453687ed1a7216346c784510052006c2f18c7b1b8601e41eb85b10b5e16cc6528bbf17822edc45f83e50982130c21b87c30ece1e1c02283f914f1329663d84df1b8517ae06b84b68b1b34e42c684f108aa022c652458d88aa31ec0458747030a06342d78d8b0ac217ac5e6858d02de298269ccc7b011636bc6d88d8508ce1394652c185031a16bc5e08bc30b0a05bc52f4a6d98f6022c0c2818d0b5e328c64d816b1942158465284dd14d9329664d8ca318f632842b084550e8e17ac2d7858d179928d651a8c9304d6321a63bc421192d29e6300912d1b4529de34d8a7181da0b42522c421003528d600d85170a1e022c3a385b1030a06342d7816f0842362c6c28d8f1ac215840a88a7114ea29dc3608a4514f20f441d08a34987f08c48be4be18bf6261601a90d287db16bc2d9912280372f841f689850036145c652812b187e31c62fc928097d72fac2d88bed0a862fc25f5c5b10ab62faa292cce1030a06342d787ed18ed0fb64c285251b260fb43f68ca487db26142928d930bf2006c09583ed187d300634787ff21dd26164c28be18a4a364a4c2cd450b5e16cc4c28dbd17c231c48918db3180237642298dcf1a72355c61f8d6581a212ca600c5b31a8a16bc5f08c71224636cc2fa918b250230fc6b28d571b9d2f8600d8be11b66115c22a8dd91b9e33ec2fa8ca5250204ac61f4be18b5e16cc6548c4d087637642e0846b2502373c6ab8c3e930b35145f08c710896118c4c24be19a8a006c2d8874d0b5e16cc8918db30892111c6ec8dcf231614146ab86f11802371c61f84311a0e369c2938be10ab62f8a6b2c01b180204ac2b08ca5193e371a6abc01b0a2604ac6524d459a9a006c2d88d449a9b16c43a686f1215d26164c28db29a8b15249514c01803616c43a685af0de235146008bf69a8b16c42d78549252d34f6029912c9a731d1c2d787350b41341e2d885b31885149629284091b4d30862df8c2099f717d48cf4ccd88a20f92658c185031a16bc63b4a778b5e29d42a08a76993f14342694a198a26168a4fec5af0b66022431a844293831a6c1684985989a3762292c5b10b66108c1ff8053187d006e4fe801b0a7e27d200dc5af0036149438a85a113fa)) (q (ReplayFast.packedGroup 6 0x10747b8440d884a103484445e18856104c83d45df8bbe39442058e4a8bbf10742038e4c8b9f4a340a545bba33636922dbc14b040a08046114561831a062c34f82d08a4f16cc05981988a0b06fc1ee86112239138642388490bb5137e3719239142113760d681a51441040e0818465089e419a081d05708a6414a080c10302022cc407f89de8203041408089b8820725f4520810314a9134e0d181a712e5131e85a8a21216a14f45fd44c38c6a02242ce8440818f195c05487bd0f761dd43da87f10cfe031a260c689046e197c0fe40c58cca176a053c2a3014e12b40629132886f1d9440c43ef80fe09321f1c5af23f90f6e0998155834205521eac44908de2eea16bc02b05f63002160c69909b106ee028806e836b10540214107846201ca073c5f90a220fba021c1071a0e358c68e8ce700860b5c1328cc6808b123c5ac40438086173426180e71a0e0112073c5b10b5e1a3c348896322560f6a022c045198e06d467380510986178402185cf0b9a172c2e4800105820f5401485eb0ece00cc26080e70a4e258c6ce83d90f0e188c681807f003a038407681bb07b50f560228cc709860bec01585e11a3a08641f181ca858317843fd82c105f633c2160c7fb0f12339c2f080430b9616fc2f583d50066039c0e5802f1b02178c3b586e90d6a136c1f740e785ca0bc41ed876b0626431a022cce7008616fc116917c80871d3469e8ce701ce0f6c022876b0086331c0dc82d709861bcc17992aa8087039c1ed80450ed634f467382c100860bc42f584c3086e10846c042c181ce0f6c022876b1a7a1d341608d81098e17ac21b92ad098510de3a685f90a2e1bdc86842c181ce0f6c022876b043a1794639896307b234f401781cb0f1a1f142698767086e13b416088071b3a31346d444d3805e179469e85af0b66134c8918d9d088a35946cf44d381ce0f6c639896309be0f92263c0e707b631cc4b180450ed600ac10e85e503961e343bd80e509c64ad225ec4ef0d690b062768ccc81cf34f4673805103261d3415b80e7064e0b040fd41bb93fa36741eb807f0f4606ec3c382c30c3a1f8a160cce7045a331c68e82651ac5039e69e8ce70e3a039c25e8cc705ae130c1738ce705ae130c2f08ce70d220b043d187fb19e112f60738ce7045e01442d885af0bca0b8c0158d1d0432072c3c487a305821a34349896309b2002403943ed959a123c56143d584323472073cce70bc617aa000c6010c0a180c21688c51a7a339c00085eb07aa0f6c07385e30ed50f5630086050c0610b44628d3d000201141ea876a808b34f402240018c0a180c21688c50002180467380430a0a0b5c26182f91ac5010e17182ef07b6010c3b542d7845a4992073c00105ae0b6407343db8b6216cc50a43d58002180c0dc850505d2358a160c3010626350407182c081f730740e540e783721412022cce7008708bc02883d48003181430180010fde130a000c6030c0a00044b18c7b0a1628d2000c0450002180c30286010b6228d42fc80e70086141407d85eb0a2e2d342a18b4881f712f40c9818d01fa04ac4628d0719ce1c7418980fb07b5010e0dc8043101208ac0958231183d039e51a804501ce18143018107885a2312073c0010c0618142dd86011a0e339c38e822f00a20f5418090971a82141407382c10f4e1dec2ef802b020d0f6e1ed8751032e04ac4628d07006e339c6b181bf045e01448d58271003a1d9c03f828e825b059c2d140458c06181426d8045098631ec096896309be1f0a022c6030c0a138427984fb12c6011426985ea825b136c301860518f6258c27184dd0052011467087668003180c302812d00521d9c53689630002137426f84e1008a1f0c67084c2800318143018a6d12c61dac09681b90a0a08742f580290ece1bb43a686f70b6e16ec2d784210f860fb445f8a79098618843fd88010fa21e3c0e58001098e15840228167143129e628b8bd094db04b42f58c9f146b10843e14a159a82461466d412d8c0618143b5812d0e9a1bdc3768a210b6228524b1c5b10b6633ac8c28da08c4316dc2dd8620918f16c42d983fc918b16c42d98c35230a307a3f7c6a90e9a49aa3b5c5b10b66353c8c28cde8ecf16c42d98c628e3b08bc8b3471b8ba2170c32845058b6216cc28246b380fe092a2f4c4e5089a17a230fc61f1912270a30fc5410ab626fa30dcc9d18c1177e3f685ea8b7b0c4c16645658bea43aa293c5af0b66020422141b98592006c63b81b9097f17f489e42c983724a2416481b902ce16bc2d182c9037212fc289801b0a4e15946cf841d1b0115962d885b3255e0ff2293c415003512fe3a885b30d0e12c20dcc2c90052006c622861b250e31e400d81b918ca134c63685b10e9a1bc4373852709c22fb20dcc5bd0aca31d42698c6d00361d440cb85b1030a16bc2d991850c3606e463c919b04620f4462986870522035c3398b9b12c60a7c5838b01097e2c320dcc5b30b62461462585df09a631b41ec8c9509c206e43fd861f0dce1aca30fc71d18b906e630281b70bbe06e22dec01b03261d3462c85bd0652312c38d86f318f21ba43b341b98f0e06e430f8c4f13fa319a3b3c71b18f2271c1768c5c8e37134c63685b10b5e14548598c5d18aa0b541818b21163e12fc58e461b8a2630cc63045bd8b6616c48c28c6518b2159463a801b0ea21d3462982230d0e) (ReplayFast.packedGroup 6 0xab415782a912fa463409d8aab21c6244c55c8aad07063dd404b81af0e3e10c40cc8f7b1562194c2bd859b09a9177613591411d8d048e3f88678810f170404381230ce609b412b85dd0bf628447a98f2b00fe088c1258287046a2b4a2eec123010e095c13686730b821d143a587350de617745088f671ea63cac03f86e90446092c5688287046917763a586f30ce60f3c2ee87670f131e241a3834514491e264e3835313891d9e5d88b35069a279a2eec5fd0bba1d2c379825704da09bc33983cf0b8241248208ea51f6a01fc125828704721aac155878911821d9c4bc48c18c821abc5ed4789927e1d9e068841d20851aae5d98bb10d5e2cd22eec74b0de619cc1e785dd04462ad45688353133d177612b826d0ce63ed44248f93041a2a02091c087079e170409185f90bf63dbc7b28a111eae094c11183c31e6601fc1258287046a2ad433b82af1ef2109448980d11c0d048e04383cf0e961bcc0918f651eae3e04129822307861ba47998ab7176208d4143846282471d2c37987450e6a0f3c0918a19055a17741d586151769177630a89c687ab2b641d58af482471d2c37983cf0b8a170c3a29077208e1ba411183d5039a271c16d82f320723c040768a71059e048c00e8143070a090c2318bb1052e2c5a231c2ad05362bca1eacad1055a2ada060c2870cdd021e2e0875308c61e24339826d04ae021c5088f2b00fe092c336828721c608dc7af8a790ece3d841ea8f5c810f1e24231826d04de17043a285fd046207342ee80c10d56021c58688bf9d62113c75646ab84da09bc35588bf08b63ab2355cb0100fe0274050824b0c7302c40d780dc8183118c0ff87890bfa17ec1158231039a17743a2873504da09bc51680c1161a23122eec25704da09bc2e085dd145a0fbc302c4251c2d17767dc83ef1d59030613686730bba2f7446088c3168218e420e905d1f2e1aac357860501811e2623185c10ea6254c2fc85fb1eca28441298f3300fe092c3368287046e29e43b387891ef1254e23185c50b821d143a88735142a3d9450885ff04a600f479983ef00fe254c04e80a1046e032486280cf027648940788382942b17f411881cd173629b45868a1504d62ee2587c4511d7129b62fe8a6d143219dc5874b9b846217f42e08a6d04d6094c5cd83ef17733afc5dbc4251be12e6e7e384251c312c8603f809c92a71d1401e895316012c7e0be818901ad2c362e185c10e8a1d44580807f0496028404e82890276034c5864b0f9ca610948404b0d8706489418a80f1059d2c061c2922302860282536c5fd1429118e2318a6d0ce62b4c106826d04ae3c7c4248f2a95a717043a28a81157e1cd4508826d04ae17e47ad8f2b089e116c1f78f5f010e3d82536c4630b821d147b28b0115a619dc55f8a1104a629b4799873500fe17e41258f6f0cda11148718f7496033d941068f271092094c7994ad388c63de47b287451422094c799807f14da1cd42fc8f6f14f210947034a6d88c629b47b24abb9c0e29e60688a0d80620272043c74508ee021c21f4803835e05a2231c7450bfa17ec39a88030cee2834540820d044a29e4136846294f30a941538b8d2262255a231c5c10b7e116c23184491c723e5c7568a7920a5283640186770e8a17ec39a8a190bfa107482d4803941a09b450686730e8a17ec39a826f04ae2a04106822515763e647088e791f0600d403f8802957721248a0915495032afc3208ad294f346ac3369118941b1d142fd8735141a29b41548a1894db2864156897d231a2ae41d58a9a941b41b42fe905b084a102c5068e40946b014c2004a2d9d5a10946f64a1994320eac1d283af148e463459a4a1996be0ea41ce8a81231a2eca50ad05b084a3902508ca1104da09ac73a4a119cd609bc7b24a0da0ca11e487a48498b8216fc424497d855a0abc4b883d1036624841d788fc92e32ae41d78a2c92c700fc0e7495b835e035a4a9c2870d6523167b085fd046241542128e3a917f22fc136826b1d8922fe759826f20d9212614381f9001a092a255c4ab04da094c7e744aba0da095c7de40c78956031a19fc2f3067d211e3a28688903b070c8f1481985464712120c2e5048120362c191348ef300ac3bc4807a48248f23bbc4990eed20060d0924882ef0a840bb47fba4c220723c3c2990f0d158607a8560898f45bc26340a78356029a1edc58507b51fbe1dd90f6815702ac8e74603826a46d2091c1230c051f8e0d091c28e1f1c3c40647c18eca1f02164c0fd0591143e28792768fa302cc87f47c58b5e433a3e1cfcd04fe3e7a3d3c26504a23efa3d1c17d0312036a3c7c26504a23ef23c4c411083a3da23c3c29510451dee01e916085af13bc16b4775a48a08541118e048ed72aec24b8abc8ecf171c2e285bf0062014c050809d080a033c06491208ad315a4220471da36e091a08ad0e102291ad636f92088d2701fc03d828e8d1b04f42bb467f80b60ffa311c6090801188602b81988c3b256c30e895509262ee230ec4a9091e254a24fc49f0952129c24d8956893f127c4b8849d12a9127e255849f17a9180e0f683288c03088411392468bc317845f98553144517862a585591419177e0d780af0331103630085df081a10642f045df8c02177c72284111c8d1806301840d0c021782301c5df1c851806206842b20f117862f0907e881b107c20645e58816)))) (q (q (ReplayFast.packedGroup 6 0x99c1288269038a181c1f685c10b7e08dc60586b301b21c644ab4c0b8b7e38647e8841918163f2c38c8fce95a319d42e3808704a209a40e2860707da16fc2ac8ad10cda08ec51a8c4e95a3171c30384d515a1313e11a828721763f447e580d117f710447e746758b8e021c133826907da16fc14d82ad189e15645fd8c6d0cda314c51a8675183f307c76346758b8e0fb4303808705360ab4636835d18a608bc2ee8069016219b413485c50b821d4c3a880d1019e1ba41f78675218a2ccc5c8813f05c612440cc80f1207d314e0e28c53046d31b61ae8aee97f7171c303913117f5318e8708128988b03443598fce97f7156462785c7010e0fb43038c6d188a0d8c2ee80b1038a08dc03585c70b8a17045fd80cf0dd20fbc08f8c6298db0ab414d85c707da30cc5774c6589222e42631c7530ea21d2c1958c5986ee0662627c74b0dee313a629c25104d209941438fc0989f171c30384d5055a1564625c55d17593116156829b15dd30ee2ca8728986b03d40cc46758ea61d44068910b0ce930ce0f383628c0f021c3038bfa983f10547604c1d824e0ca2607cde71d0a10647444c0d882a422a603c0ff17ed2ffe76482e505f63a8c8638bfe980300bc0e543f59cfa0fd476043f7801e01ba1fac3f707ea078a4becec718023afa4abcec71be21064760460787da021c4ab85c10b7e301c13482510c0e19bc3598e19181625f47e74c0b88563f42303c66d096a19b460381c52142181a603d0f1231a48625e7c7450e71255e04383ed180e255c4a6826504d2094433690a1179d255e1288269038a253433684b5129a19b44ab8606980f2534336808704a209a413283ed038a0ab415789470922301c5e7c5c120da2f3c7e04c078cda251c24884b50c0f3f3c14382368097181c02543ed87da30165fd808697e712c406c4ba78d861bc21f6c3ed22622fca4bec47912f92ab670c8fc7084a3f4250aca151c9e10247244a158846105c83e497d9f9610647e848498846416a1f6c08717e6285454080b10cda094413482651f82212403f8f9b04020fb4050803112f90fb6069906d07da0ab45564a1597e62a04058808704a209a413285c5035e025404b8c05012e06bc05885c50b8617043a287511f820fbc912813b070603c45d3804f1429055e0ab817502b130163a98751023e48940cc91b7026e07c400e4bf3810e2fcc5fd4c0188163b025ffce5f0ce639825fdc26504d2099c75c4bf78b261f8c88f815897e71b945f6d18d013d2fa62df8bdd0b8216fc3378bdf880202e41454bdd97620174336862297a3150c5ff4bcfa1e212e4336824a976b0ab4157894e971b04fc8624b1780622ed40188b210515088e11182091e4925de58b829912ed25364a682ad055e0a6c4924aad955a12545594b0d80b207ea580cf7d161a381a578caf116012be65c6829715f12f069199239143d2ee6040809c95933a2c195499f884239b248ec99f1592153c566480f923a0abc14d82a9121d1b96372880f055a0abc4894bb5816a02725d9cf7904de39ba5d5c23121d110a655a8429083637fa55acf6b0846380a540ca81055a0a6c1548a8495232eac2ac89e695032a0455a829715212ec602e81f8973737d41068e0496232e4c2478baa918301644604b0d884a3dba580cf3304aa39d2374c0b50dd12bc613782571cc925767bc82571e5d255e578895d090e255a578c2ab09262e4a497c55d162d2476578891d052a24ba578c299054e2a424d8c8f7053226c256fc55714492b4e2ac923695a32eac14b8b1095732cd414b8ade95632d642ac89c4929b4acc4a68297125d2a06152829515e11b96372880f123929b62ad89c6945b269c50cc55b15dd19d633a8a1889bf137c5f846758cee19d478b4a199e1e19cc7864a15816219b40d7897d896203724bcc74b0ded254e12588c5800e003403948c380a2013c19548c1863207ea38bc8c10cea1c5a460cf7d0cee3de23b3c7671bfe10247004767882e108c7b447418e961bc41b1471988f2017420047178ce63dda374c07f05151aae0c780d689ab06cc88a41cd8cda12da091c74b0de1021e0438123039a09b47b1825704da09bc1e785c10e8a1d2c2fd87350de641d48228eb71f7e01fc125828709aa1e2435544d584da09bc75b83cf0cea0ab4157863d09aa41ac4a880d10471073613681cd1ec51b9615582a71569135615682af0c7a0aa4490913115710f562118dfc839b17f41ea8231039a09bc13682571d6e416471f8fbf09aa15ee20f906a89ab170458683ee87ab09bc13691411d6d048e04390730af613541e787450e6a17143a987512132413c17683c30246286459c826b04a60abc14d8399075e3b1c7e8893507aa2c9c520807f050e06bc144813b047206641c180f12189048e82783c30e961bcc84c8dd51bae0f3c3a287350b82195413582531d8e3f4403f884904963e843368209155a2ae455b8ab50e321c5c3728aab0e82122c091457b8bf63df226ac08720e613542bd8f7c8cf3108c7b745dd81620a2a2bdc7450e6a170411881cd04d6094c50c8ec71fa20ab4157807f07de092c144857b07a246340d980768af7177459c8951075215ec52e45dd875e0eac52089350af706bc58680dc89ab1d1439a808720e617142e082530bba28447c08f3300fe0fbc125866d051228641298f33142201fc3a987450ea2) (q (ReplayFast.packedGroup 6 0x1dbe2ae8bd68ed71dac1528295134d1dae4c782971329196e3ac87db0fd61ca4358865b13551ab62ab89b28ceb0a5c5594493843208047094225844a3ddc1008f9e844b08641068f22834f089410582171e4905663ab86ad1875023e85d8af0810f01dc331808f02b2021c14b8922810f021c047893502b3023c04380770cc2198c3ae8159034e0a5c33a8926834f251c244894482b3198c3ae86af0e96056414b89270ab6124c49889b1126505660d3874b128a05644a8855b1362253a0acc74b07561d64320858f07661f6c3f581591822253c35486f08ebb252c14b892c8d5f239c14b88ea8cb71d2c5d344938eca06942c7910f244d023e04380770cc6023c155829915b1023e04380770cc2198c3a5849305560a644d38af315de2b9c572808f13622bd2047c4970152068c3a2865507561d6404786410b1e28dc40683b315da1f643ed813d0f961fac2388729085e1ac42bc859b15d1124e04380770cc60aac14c8a2c82a7167439e408780ee021c3b7865b090a1a2c32381530cc2123424989371272122449e448d891a2562249c661231a124a33ac929091224b2249c6750eba0ea43b587570d5e124c477848911e91dae4b0848912e91d764848489120919d64aa855b11d9196e04381530cb6271c3b7865b0aba23a232dc077010e054c3b7865b231a25cc47c84d312b2027c4858093075203fc17f876b12f5124e04980ff0925196e3c0876f00ee19843a2867511de23b447a8155231a238a0aac75d0342024c1d4859107661f643ed87cb0efe1fac32d80ab02ae05540ac842f11e6041409788fb0af216644784675a31a1dbc03b809f0ab625544848093075203fc33a89750ed7191c3b5478180ee021c3b7866311ce198c496855b02a624c23b7c29900ee021c331876f0f02054c4d94781853201dc331876f0ee3155c4d7476f8532021c03b85590aba198433184b316261a2c2f98c0c8ed71d1472d87390e6a1454088467587521d5c35784938c82165c0ab87850e510bfe07f898882b31d741d586410d5e163c39441538e960d7437b408f834603fc0478988810f01dc331808702a605641528295124905660a9890f052e244a0a9c2a705560a64542408780ea01dc3318911010e0a9c0e3829511ce019c8c6892711fe027c07f80931bca258c6f14133824e0caa043c0770266198448b8915090e01dc3318087122104ce33189110cc20a644c78a8900c6124c099918d145504ce05481a30e8a19541d4808d01fe030c3b787710f961dfc238815902a610bc2be812f026615e454640878cc6021c15381c7052a239c493892d06920bfc8c688fe85ff069c3a583a901fe024c2c881590f021dfc3d587db05fe0ecc354875d0ed5021e3308663231a1d2c50088e5122a23f448d80870b220ea407f80930cea0564490877f0fb60ecc3ae89b1123d28063a58299131e2a1c5158a8f010e02442c883a901fe19d40ac8a950efe1f6c1d9875d152626c635f86f093130eb45fb491192220a9c14a89229223244414c8a828ed71bc44984675875619d44728917122a23f40d3848901fe024c5fb467587560a640d58675131e2a1c5158091180d19d6251876a80ef19d4898807717f6271433a89b10cda280447b8a1f092e46344c4809f096e0ea40468eb297f719d489882af053619d403b88e70cda23a447788f5092a463447183a9013e23b425b80931d652fa637491b6956b2ad433b8ed504ce397a55ace5d04ce3b4a407c1e70469021e0d381a3123501de33a8077010e203c55a407797fe01da55ac5f3181a2dca407cbff17f601de407866d00ea19d404385f50bee16fc25c90a1081a2ad45f48bdd08020a24002800d249601dc1338def1d86109475e4bfb8cea021c2f98bff0aba2fec606c74b06ba1bca605c29b055e24c2602c2af053624b25ffd1310ce92fee2ac82af12e52b7e15289e68ceb021c2f9874b0de219d456f80870be61d2c378867516e715642ae8c0895a30d4c19c8b7294b70d8c11a4675855a021c2f9874b0cea1bc44abcc4b13c919d60438675055a1e862ac8c1e8bcb17941288fc908163f122f2c5e51ed51e460c3832a8ef306841cb91688e331d9488787c08ceb17cc0914607846e079c1fac36304750fb61d48a5a856b03fc0ab40878b8e181c3bc89570e320fb426a822f078216fc3368a3504fa19d4043826704d202fc0ff8bfb14020ad43d0879115a20fd25fdc4d506ae493c2df866d146a170c5fd8ec712fa18542fc8bff138d2fee2df866d146a03445fd867718192fee847840f21291de63bc85c718091de62df87190b8e181c1f689570cda28d4058806b00d219d4043825104d207fc2e285c10ea61d4406880cf17f601fc1f7910b218a04fc079819901e2194c1348c0b1402284c1f9908f211640f4785908d0ef21074277907d0bf24242605c2ad13ba278424883f321152fee7e88bfb1f951c662e3808707da1c640e28c0b046d2b7e56f8a1e983f155c4f44c0b84d209446054ad1845e01ac05886e9249602821f2c02f07c919d62df89570cda171c04383ed0c0e09a412882670cea2b446228a35183e08bc2ee806b0162171c2e285c10ea61d44067807f07de431409f81990ca61564627c54717f131160e2823718170a1c60549578b8e1c64303808704ce094413482651d7217043598c45084e3f4238cc5c7010e) (ReplayFast.packedGroup 6 0x1ca658482a11745134e2698b048d5f2c44632849509422e1a2cbc5970b162f32231c7530e8a1d4423145e58c5a10fa2cdc0b3096115466048bad05422c4a269cbf905422e7a267c07d00f6066202bc0570801132e317824a891b02140cc4463a2c607f215ac2691f8104960ad80a0810f049404382b508c6155c394446393660a5c4f442ff82fa47e2061d1311501021e2ae80c3052e021c898855917590ad6898808683470d3454d419d8f1e3d841298f2e82ab06241c340c388c604944978087226204940d18155024a01dc3a280c30ab6132c4408883147644ec2cf86bd0e6d030e03b819d14321d7c1a983a3078e1ef43c1855b09962204441913b07461974330874515ee030c57b857d0b122c2c26791870aa10556092815503471564589415982fe24420aac12502aa239458a415580ee055409287570ab62bbc0d283a50f861edc3f581590e8a2bdc51d88811106190489d859b1616161c9074159874a049457b8aff0c8205620aac1250ab606745778b1507461f0c3de878315ee165c061c2b515b9021e09280870186068c14c829b11f223dc47488f5231a238c33088ef0e8a23b424481548347049404387711365030e35782990556269a043c087024a17942ae80c30532118c4bb897b0346463448541a392b225cc330848d09a6024c17f89c68187049423180870aba25dc49881251626049458c87590cc22bf424b81a3240e2bec2c7809107661f7c3b98063018517962ae877c810f04942f2877d0eba0aac2ad80868ebb04942f2877d0ab61d723bec77d12620aac579477d85320a5c4a745e588c604942ae8977138e179458989310cc22bf424b89c7231a28f41d4808d00ee2214443913b0e8a153c58186bd0e6a027c3418eb28bcb01dc2ae8299106e04942318977107244ec8c6890b075219844af89730caa1d2c246854f12ca25642c882b50efa25a43e585e48aeb163c2c18b3c8aa310fc2ba44cb8aaa2bfa231c1250996157489884628a8b18bc12444cb9816156c602412580ee132c4168663109a213c8a8866d144a19ac3a58551024a151450945518cc628942a88a08905b132c49c892d055a2792265c4cb0cc62dca265c82d0c06132c1568939125a198c03b88b7106a496c47e4835855a24e44968834929701dc47d44cb855a24e44968077099620b43018663120a199c3368745116e2e445d791510c7a20d45c5848b0b362e94218843b0962424a41acbad0aaa2e62416c2af055a24e4496894a89970ab41548939125a01dc41686030cc624143a58a59116e2acc5d783af22a218f45d68b33069a15248238b9f09960d8a416c0770cc6241415782ad12721d2c5da86e5105a20d44a8890322a218f41d78935069a411c2a483630996252249cd131127224b43318a1f127224b415788f49273198c496855d127230224a3c04f025124e689882af0aba24b44b949338c7a18fc5a1492d8ab219ac33680770e9624b4301855710a645445698125246524b62ac86630aae2894494c2af11f1249e2a08a12924b095c79548bba16e45523f2ce69247d166e2cd87e4906b20d441982ab117120d615682af105520b641688bb055620d2416c2ad055e20b2491c1c1037e070c90849219652168a48bc5cb0ba219ba48ac1430495244e0c780dc9223063c06d45e5a3660fc42f2490f82fa0f42482c6250c9523fe31786b291fb1d1439a88fb8c4a1932062c669018923ce8348b0f20b51f96267868c8997079c09390ed0d4a0caa092c4cb0a6614bc092840087c30f841ee852e8faf0adc1c1478583860f8435285da8eeb0d5c3f286ad83ce1f5a32dc03100e5180e0e081bf0bb91796265852e8b2b01dc32642218eea088492242958d5a0a5414b8aae8983196c4ae40878eba0a6457740778e8a13042ca88f300ee180c33180870e52179414b854b13bd179603b86630c06021c2f28728810f01dc04386030cc61e1450389af052a2674927880d8aa228823c2c077010e180c33185e5052a1e149278ad28f0b152c4cc45e58a9626aa2cac077010e180c2ca8663136a0a5c14a89eb1346493c5148557144513063018595010e01dc33086630b8216fc2fb85f50c8e1a0c4fd89b5140a0a5c14a89eb134613540d983572442130451a822f090e1792301c0770e8a180c32388f3101a0a5c3c285590aa62e62406c0770c06191c3a2880d11e71b1439a48e7868a271a3e6c0830495180e3c285950c060a5c2ac8bae8c0701dc33188e68157180c3e680aa91d7154c2ac855d17e1196e134865a91cf156458a48e58ab62c62406c0770cc615642a98afe8d5b2ba41528a8a8cb73f3c1288f788b2b01dc3a5865b0d1617cc37880770cc616543c286ad0e511ac686589d68983036426086b1000a00340d780a08ceb203414a8674901b2bbc1528a8e8f870e941a987f28bcb17943e147ab8aba2b3a358c0dd015e130232dc0770cc61d2c24287850b2a1ca4358865b052e152c37886c313bd196e3ac89a7135226941d281ad0c82163c32d83b28e5326bc14b89e48d6316543c286ad8d5a0a5c60f46ad8b2a01dc33186ac8b2b1e1403b86630f5615642ca82970e96154c37886c3173116563a58aef15ee2b743ad83a50c82489c3db87eb0b2a2e9c57f45958b2a1ac439447ab8f0a01dc33185590aba2eb414b8b128f0b44c404347818aae27e215ac0930569))) (q (q (ReplayFast.packedGroup 6 0x53c747495f884a006a07dc5ef01f6257a5dac75121ba1a1a5d9ca59017a2c225d8d21b027645640b6803923e12ebe0bf91148d771b0c35d85da974f0efc3358754828b44ec3444141828a05025bbc03116ed2e962e886ca8d2f121487d468d8d2e1a643464b8d828e1c441c143e78bf20f9a1efc3df0be62e320a0c141003929960038a6497434a0406c4b9b828e46c25c8c66121ad1476059848087d70fac28e4b8d8c52176a5c3c5c90c99041e01a81068a1314248b64b77810200725bac07f00392dce03d808121ad2dc6077801c967b17d41f54719835a1c6258cc6b90d7e031258ac3bd0daa1d522afc0890abd2c4e25780b121ce2c2602e8b089623002c00a809c961f395c0fe4b0b8122024c4804b098c221002583c4091c9923a6033806511d12c1633190e715eb2bd41464b03849a18cc3aa4afd8d3e0b3257dc4091c411a76350869d0ea92bde05a828e95eb02d412647998d2e1a543aa4373865e0ae43e0879906e52bc636886cf0bb52bbe8c486cf0d721bca546c6df15192bb636986f095d71b043784ae98d721bc20b5c16b01160422527c52b00b6100a3ffc6d30a6916d633084af0d1113c62f685b50d221ffa10ed02f09e2403a101ca4f040608741088f1a95cf18343aa47738d020a44336877295bb497c00e918300a20a4254fc615153d085610082151f292b4e0df82928583148c160851a818f06a43b180c721912b46568839d07162caa568cb7516612b3e2e58056935b26b4804902f0a063ba2566c071009a014c2404a4f9fd6293c79b4ac980820fa2325c6270c952a562cf873a951f1d143434a8d824e1ad48768a5915912a2e3a186f0836b42947fb4151836a006a0a6c14d02a23b8251dc3dd14752a262058ff28cf7185c33d4a859d36096c7d64939a0163a6c228901885af17bc16b408f811e24e2060c62f0181124e341849292cb059c4b241538e0e054a541c6df183929663088bb08ac716ac2b147d381ca1f4a101cf8f04063d12528c60b17b911e623c8622949f081c7c34a3d9fda3f7c2348e8c947718242ed4a378dd61bb48194a2d81a21a2a515c009001e01ca50cc459088e401249cd0b9127242f412d8e9c92cf259c27b84f91ddd26d6316843a935326a483c841520fd26a621084092111089611289a8890f26d48518487091e2eea509c00b002201ca502c0530c4528062048421083642224dad0a3090e2f524d8c49d1599101e203841d20c5121e851849b090e2f924d7c5f5250126b64d68eef09fa3b8a4d6c50109fe403a4d4cf412046081c7c649a38d0603624b0c0b101ad23de30581f68fc323dc5d6467d8ec21f8433e41a7834e258247ac8f50795263e29e8aca8183182c0604989932e2aac19c8aa2927342e412e90bc84c724e413182751bed242e2458be691cb2394485497b91ea468a4bbcdeb084a3a9a47ad15311e925ce12c8de6892717d447d41a7834e124c5cd4227844e25a47028df5042237ea4b4c969043a080c709496992d238d2113c973044e083c10d8f2492e7081478e82131ea9081610f82051f2907e630581f892d3081c70746b78d221ada4b3d00f09f63b8a4b2c0390a12465a4b0c9651c4e25846fc496592ca443478d4965843e08147c749639c4e08746fc41dd801207724b0c21f040e382a4afc68f0d6d25767148df904ba38524acd02504ba3ea24a8cfad1ffa09647a2494fa3ce253c20e842b1c3d253e713841f20151f7e33291110fbd1eae3d585570ab226823d5c7ab1339252630c861717b515ee2bd8e3f1c72107471d457b8af610ac21290548af715ec82c49399bce09746f2476d9be21db4703484f850e132a352c1c3109d03e635280f89217242c52c492f976609a47628267176524b67a082751d2d249e49390130812402a493c4150842400a488c927122124ae4958e270846402a22dc45b1e8924ae21684211c3d116e7d6825d20611126224845b200923be49588ef2016101c809492ba00e40442059022924f42747d782591e8d24567d282631ffd244e12f909f1f5d24467d28fff04ba3ce2485c39716ed05de31f817691fb002c00a80a091d73c442758f06901b2b4c475880d140d0f2e3b183ca91ef2e7c2a489e484830cec1a989cc81c7038c12048f58ec619f2477c411083a400a476cb710672287a472c3a30716293a471d177122a457a3afc745027e1d7c1c347c98f921f6a45bd2170b490e561c9839514b9221e11d8319046d220e11d823500a220e2427c75f00391ede3a987510f6e464c0fe409b813643e207cc0f909ad20e6018806e85470a8c41c892a8547213c151829f1741213e57582b3160d20e64a482a112cd20d628f8523099216923b7c0ef0a3119262f986488ebf1d4c3a880f118691ca62ab89c28aa3050c5c644d38e52154426989270ebd1546394855117a21dba394c72909a61d7c2a089e1054226b2269c55b0a92134a394c5510ede150c3944673a0da19cc835482d8d360b3a3efc0b308f91f2e4e8833b13cd1f0e5688cd48f6f0164231478f8f1e10842168e388f1f41642118e3e8efb1ad426f47738c120ff2355c17f0d551dbe3b78a2480bf0044006800503da047c02f4771a0923bdc17390348edf27a415089b28ebf287c4f282a1135d0e863b789f4873f0e241cf83a114a11d760bf89128eaf14d426fd2332475131e2638ad309bd) (ReplayFast.packedGroup 6 0x1b7c679420d84ce0954137820d0e4d0a5601a807281870a5406180d507a22a02348c6330495088e30686d319e5085610a82230df9083613c8f19041a3cc233ac05324550a568988294880b10141008690880b39ec10c8e62852b014c0618479095e014c2008687080a0a545758c20852b19d43b5854f0529030e06186890fd7198450247e3868a0ccc55046258c4a189c3aa47dd850a477c32147dba2a2176c315828e8fb318a42b485f307be1af4328431f863e31623ebd1e1035e066406d8095023d1f4e395872f0a450406156810115691ebe312862b22fd1de63bc87af06720ccc59a47c9899a04841c744398d32135a05bc0b708711ec635c86bf0bb5128e5ac84a3127d1ebe4e2832f13cd1e6e89c90e28f070eb45bd4673a14a19ca3bfc6d30dbe0d923bccb2313a20d145b247758496091c3198382880b183436984048eb3070402983dd00622dd239fc23124c91c9e393820d04323c9a393cf7d04023e82392c6d5065515fe315857e8dff1bfc790820d1ed91bfe10c82011f391a461068e7285871a4416146fd842a3c741068f548dc7021c344421584320852358c69301411a3637189de8cfb1d2c34444e389c61f4a2bfc6430492020c14844398872435a2b6d1031fad137636986f689532a2c39a446d81620a421f1c06f006a08d21edc0b30cc212bc86b438f8da614ca1bac62b07dd0dce35d8aec8623455440d8912861f0c3c1328a10861f1ff47a382711d3904ce36f813286173f6c1718eee861300d42c642a78332035403a427b8c6215b4220423d88ea2c220d0c55f16b610f20bcc5f921a905d617282f705f63bca0abc15705c60bd481d41579e060b7477a413186720a8447a41058b822e9205fd26d073e0e545264093812628944948093144a44c426e409383421a1c04981050e1202fc4f481a1055623e48bc82a5134207ac1df885310a2462426f81198b624742082c0bf13d20aac47c9179054a26848ba823d020902fe8988093231a262c0d0885310a223e48a782a71342271c1d4918d077e0f3c1e88181030a0a440f5822b2322462404f87990d3e3a82049c09313d202fc15588f8820b275c18589c6817f28844fc849b145228841b9809313d20e94510809313d202c40d082910e320a948d789a0812728a451081a1077e214c42880bf11f202c40d98291051e024c08286fb0dfe1bf44eb8a1b048616bc0a381990232262c3f1848501b60e3c06e411980b206cc05883bf222a0e0c18c80f106ca04a411791bf220104160d080b1051e08f44e381b3145228841d5830f0232262c098880b0f62055c242810502ea0dd43584157834202c414881b3077e214c42880db01ba1a4c04b80512242137a08cc3ab034202c4147823d0522075c3ac83bf10a621442c987e30e4e121440888151026036c06e87af0f061e6c04586930062014440083db02ae09ec00e817914360b8c177830907c6047c4e94093817e23e45108a290fba1f6c3d787eb0126262c08c8131938e28a43ac83ab061e0dcc39341198df61bfc4eb813b0fae0462049c7db0fd61f643d887dd0f5e068405f88f901620a3c11e89c7145228843ac859302620eb44eb830f241e1c9c50d814701260462187c64113f104660d080b10522075c0d983bf0e7e1bf450d85af0332046418884a8812728a40d080bf11f202c44e383ad1442164c3ed877f052206cc3ac83bf08da1cfc37e8a1b0b5e06641878157012627e2187c1190fba1ebc0eb82d9061e12a64e9831909a911b61d687eb0efe1c9c392826f05ce055a05fca21055e0a9c51289a1017e46344c54105a35227e205fc4a9145205243f1911f1452262c1d78593017e453c3ba81a107b61de40ab8a1b13ae441c4e38105141615fc23686e118424642236c5af0b2606841df869d08d915fe2c984c908db2e6c21789f909461f8c3e4846c85a71a7c16944dd855a27a2218c4db022226b20d0c1a114410f1e2f9864c834306845148373034228a40438663144a19b450184950caa10c431e867c8343021c3318a250cda280c24a8655078e068431b867d086306ac0d688f9226227a20d0c1a11316021c3318a250cda280c3339113143627e421d84310c7e406a1e3c1a113161d1442988510afa1ce439b85f324b64544505868d0afe286a0d0c3c70342021c3318a250cda280c24a86550cfa18fc4fc43c78b2227e2185ca2103ae079c18589d286e7163c4fc430b85720e2426e8765217e0dcc1e3873f0f721ebc1854c098bee08ea2b4c5230ad2147a5b8c1270dbe43cc19581e706d1287600390dc93ff3e8c7e9836d1fb927b60d7816c91e31f0c51247d580662dc2245c7d5143e27d424589fe8fab28744f64567829630641058cb48767160421883b30faa159a371d18d130244c447886e31332023415389bd013e0ea47474c07838e37e2371c6e3141630161ae83ce97ff027c6f446e38dc620325fdcb090d692fe61738f4893df18fc4f7448d848e020c2464bf786b22fc636a86f6937726ec47389f893770d1c1a989ba97cf18a42204be5a0b24154208905097bb318c0cc4bdb8baa171c3284bd5938e15744dd4ad383822b4a5e8c35b0ded2f3636a832683c744ec34341e183c2078a5ddcd19177636545e68cad04de317a5e6cbbb1b2a346412b8cfc977734646af8c7f04a633f20a7d0e10066044a0a6c14d1cb2)) (q (ReplayFast.packedGroup 6 0x20ac0d682ad07163ea47a0825d12f5029605180e7038606fc0e0925f21360a2c3a587450312248c1c380a510da21ac43480a910cd029607382b1014a497c3a58923038206fc1458181018e224c92688410ab6226a063c0e70562029406385591089031e0e1925f0e8a07040df828b03120e1c0c0909b249a031c536883e818f070c06388df015222aa063c1c30ab6213442180a985720abc7eb40a5856216a407381db037e07040aa80a9023a031c92f828b0e96195405289230352225208ec0e70562055405482b3038607047eb836d1f5102a61b583c1060e08041d980a9035606fc0e0925f05161d2c32a87450312063c4918899023a0ce4426411d8eca0ec43e087190f7a15f43da847308e20fc421785350af2234c46a86cd023a158a0aac0e705620ad40e181bf0382497c84d828b0e8a0554454430783b606fc0e0909b11990ad60ed81c305660ad48b580c711461c4446485850b06218490d88ce818f0acc06342b583b60ad445181bd03820c1c3bb826104e63cba183c1bd0382097c1388f2e8563039c0ed88cb0402236432b85ad038606fc0e0860324be0a2c41884950e961d1405281890302248c1c38897114e06a41e888b483530ed40e181bf03820acc3b181a91fae3ea47c6836f06e20c1418387e6840306fc0e0909a8147039c0df81c12136039c0ed86030e02028c24a8833092e2332051c1c301ce497c3a281c1037e0a2c0c483870e96248c30181ff037a002c8ca80a309320ac44148827104a0ae41008f4e8933070c41988a91132213424c888e8e03039c30181ff037a06fc0e0800b11b220c41588495232a028a24cc2b900c238b224ac0e703b6126424a88308933039c0ed84ad0932232a24ac495105d098e0de81c104c510d60328067104110ce45e8399113d0ece45c838b11510ad60e181c106fe0e040c4874515a5076e05e866d15a5039e07381bd03820aec0ed89110766094415a43b3837a07041d6c9251ec90aee0de81c105760d641c9ce6b04aa3caa1acc25104ce3a0215dc1bd03821e720edc5c70baa076c32640e781ce21dc1ce887083b7039c43b81c3002a17540ed885910f22f6c58888e30b6a21d4440887b087e1d940d6848902a621fc09a87010765076e0a488fc81cf0aec43981db01ce21d40e181bd038221c415c8f4d1f6609447ea42bd837e3e2215dc83d038606fc099887d05760d642a488848577070c0df8baf0645076e073887510e20e4c8c6885882eb243c1bf40e783860704275885910e2039c07f883c81cf070c0e084eb22ee0dfc0be8189031a0e0488a81db111205d40df81870e860cac439885910e20eb4388887f0b16039a0edc3b900164392073c871103e17640e181bd0b8e00540df800b1dfe3c0c7798ed11db609ec36380e7057a0aec43c8efd06ba3bec219843510ca00bc2f881da82eb216443883ad038600640de800b107a043c07f81751da11c460a387108bdb1b541af433f97ae2ef424a921c805b00b42f6833e90a30e0c1bf884b8c661aca41dc9c50c7a272240dc6830f3120663688612902b205450c9017088a402240ad01520421134803481390de019441d414d829a46021cdc39b16711c460e181c10e220e1a408ce95200a11a480d480b835612b440c48019c66102c71a476d81a20c3a131c2630ed91ff63a287368fef1d0c39b4103820641a482d844d20e10f8624483e08baf03fc76545d38cc21a1a2e2c59f0a4115761a48355138d13867d18f3704b63a321bec37d09c214fc1be85c48aaf109c83d437d86fa155c2ac855d11b5138627088d08b9b3abc2048eac8b472e6c2d145c591a2151c42544e18bae17142e985cd0ab213822abc37d10a6155c4254201842e080470647eb831a1d5237fc51502251bf62f88c00864b1b5419244eb82760dfa153c02f09d603ea112c2a7044915be36a8bd0880b1d0c39a4203842a080a1f0c58101550f760ba815687a737b44b98de4873f243c8af437d8da60f82154c0bd21b5045e4e08e8b01ea045a061c5bf0b96078a049c0c301261fac03a8b130d110a9e1d380be844b02fc1cf8b2c82031a0489c8c428127030c0298093063e02c403a409380ea030c0498101219a1bf45848d0714a22d6c4628224852b0a5417b8156852b0a5476b82e11d990a5616f82f91ea1091654e85591321040634090cd024e1bf429991271612014c1ee8d07037e2ecc5288b5b0cb628ac30883bf02020a9c1be875482032d6c12283bf0f46435c89b8369070615bc1b9820c81272c2402980c317661a0452890cd16b61bf432d80730066049c308829501260efc87982a90a4e06cc06a81af21ae18d429987850f561be4361810112390aa634090cd21e62c2468380c317662d6c1df817d055243b214ac05305290c7e89c862305210aa618f8e8a81270aa40494225877e2c0a049c6ff00a6196c049840516b1024e11290cd0186156403a8adf03660f4c2ab80928dff193c1ee80c3044a06fc5d986110d02433409386fd0a661bfc0298073006e00cc52883bf1a0e1bc4394876b8a462032394c72f0ea91c9e4e3855d0e51169e45b85a68dff1a642f987da880b071c508422581860efc68380532272188c1488189030202c43fb80370dfe12d411240c3818601d2112c41b0449083634e84d68187030c3d5805300e600d4462865b14b2083420246fd8c1a) (ReplayFast.packedGroup 6 0x125a023c5d10b86193200bc017008e16cc22c8447089a2f8c229801708b2011c2d984b108aa111c2ea4453802e011c2d984b108a5005e2d785b3189a005c21d4459808e16cc22f8d8508b22f2222fc0470b6612c42298dad0aca118463340498bea1932023c7510d0e1d4434485ad0b6616bc22f843b008e16d46c240478b5a16cc2d7845f0876006c2338c67096603442128c368087011c02480428b5b113422a84470ea21a1c00d85b30b5a31846c384b30b6e4a2466145b79a360344618825119fe0a0c58984191b0116b62d985650b6a31a222fc5ad08be16dc2238455089a361c2eac56518d116de2d6862908be36b42308c6708b215946c2445f8b5a18a42e4845f118e16dc6ce45cf800a32322dbc5ad0c52117c3158d051a3e16dc00d85c121d6102c6c245b784aa319a22fc5ad0b66115422f861b0b6b32f4259445f8b5a159400d85c9089a16c42d983fd0966360406884191861114e2da845f08a636b22dacdb5088e36fa2d6c5c10baa17440f140178b8216bc2d99123087a005c2d68d9708d631822d6c46508ce31d22d5c4d70d321c0c39b41ab8b9e06aa2c7c58f0e3116a619684d50fe90f8e1f18074824b17f48e54121824a048429845758aea2cfc2c38b548af311ac806456785f63bc22b1c5c70baa19322a8ceef1dba0b9476544eb82461a220b5c18b030605aa24cc05b0c41125e156897a8113022431a824a892b04ec4f64489a27e1104318873888e73d9c1738f4c88e3025c40141258a5e1ad436b82ce80fb01f40924435a2322e6a219c74b0de510be02080ef0a1a044a1f8c60915cd0df61be87da87a70df43eb43c586fa1ec2061c37d01850ede1be920486e70df41b943b586fa1f521d9c37d0d750ec61be8b7683c70df40f1414186fa05020a2c37d02890e561be8adc87130df48df438786fa47821b8c37d15dd0dbe1be8af0864b0df458c430786fa1a92182c37d0aa104e61be813880bf0df402f40c586fa0312181c37d24b50af61be925285770df488542b986fa454215ac37d10390ace1be91fa85630df48c4429986fa44ea14bc37d16cd0a061be912e84c70df4890417386fa05ca12ec37d2239047e1be811e847f0df4329422586fa431200ec37d0039086e1be85da840b08141288e86840b3cbc12a8e6e8343438c0d089b515ed080630f89c683b72fe479a41ab8296332c1088cb88353062c3f5419f838606fc392417b80661bfa0aac3c10449031e0638968826b16dc2b3412f8d9e2ba205bc665016d04761be827d0146460a08dc7df0a39031e10d820481530e241ca40998c161eda032c1bd038200564ac8f408023028c0e08099018e08fc7d280a3018e02a40328011002a175414c8297231a20ac45a85b5115e10fc458815307c222ca054c0990382028c063823f037a3cac2e385d50c9a02a207fc1350f3d031e063809916220aea063c1c3038200448bb80ff018e070c0e0801122ee229c05181c3038200448bb80ff115244c444f82a10cb2228404c81ad0c7e25ea07fc1c3038200448bb88a10132019405180150baa16d489888a7087e03fc44f8153052e22942c0916a81ff229c45184891141039e05990d6818f22a445084a1114d029673f82591ccd0266032918d0132070c0e0801122ee02941ce888a814b0e2c04cc1c3038200448bb889f07222232038c761101501960e181c1002245dc05288fd057500460518011047e01940e08bdb01323f02008c0710022028c0de81c1113e0a5c5ed8910813307040de8065014608fc79582690c6e2442038c09900e102a67e08269122102660e181c106fe04ec47e4071857601960328011038607041d283af086613ac42f40658022070c0e088bd00ca0e2c1d188ad09d6218a032c0a3002222f414b81c100e221bc04c81d9113a01948ea88ac8133028c00888bd052e0af2038c0a30bb2070c0de85c70382224404c88ad047e3ecc79582b905ca22747e180710d8d02660518011117a0a5c0e08fa501320cb400888bd01460a5c0e181c106fe04ec431819f078a1ef438888d70b56019444e812f002222f4431819f1122028c1db8019037e002c42a810f023603fc0bd82811db502660518011117a0a5c0e181c1015208fc456871106fe019409d88d7025e227443185ab033e224419780990f7a0f12054c011117a070c0df81c11f063ecc7da8303113a01c4470835310a9026605183b7038606fc0e0832f206a3e4c7da8305050205ea038c1c3037e0d6c1924065838606fc0e0838106fe1d0c3c84011a2620f3c008806506ba171c2ec86c700e2463442d83af015101c60e18019037a002c8c6810f052a02a2032c01110aa3014470855b11b90046073801100e2019406380a880e310d4411401181ce002c008807101461e1c0e181bd002a070408e815501320f4c0ba885d011a20a20aac1c3038213ac005801100e206f408e886b180e222a08ec0a303820e6411f8e1681cf002c008807110262c445ed8262818f070c0e083af073221ac275885681530054005918d01320aea051c0e7037e07042ee80a2814b02941c883a910b90296445839710b5028e05180e703b6080425b40a381ce0ac40518603092a0c1c24b82011065028e15880a301ce02940e181bf0382180c92f909b0516208c32a8745106606240c0838701524934410855b106d02a641481bd0382))))) (q (q (q (ReplayFast.packedGroup 6 0x7f234cc2fd01390f361e6809e8d0b06dc10d46718dee1be42f9836e8caf0a040504653802200740fe813f058a2142185c0ed0039076e18581da8c4b0bbc1798f488c4324bc49690248aef39c49178f42828305042bb461f9e823a5c1388ff68c370aac1578b34891f129c247460981e204a2301c7c30f9623c2247c48f16d90c2e17d830a8be31f942f846018bde00ac63545f19cd23fb2260c91b0a7e246200ac4c10029081640b808b040a3d0412d8fa88bd70a4c16745df892229a2022c5df092201122efcb47094e2d122edc54717f915ce2b981a88bb30bd417b8eee8287050c2dbc13f003916d629691f28a17142c1f345b386720d4c5b442b3856648a2225ce91200e112c80245b191de28144a744738d1615942fa8ba08893445c224901b088a40321eec3dd08e63b422d7c51d159914ee2a0855b141d14e6121814323820a3a24cc5f506f9085e0e28499042e086472a405980b201540bd452586ee05ea273c0330325139629284e51e2613f478244e589ca139c784452591d63c52267c08502f512667a49033043e38aa110c0d3044112368618a97138e0cec54d4001800212621f8c00107e11166000881a87f3000457e43f380021f721ecc0010c490836000820c87af000439443d380020f4a1d3c00117b90cfe000848c85a70004169430d80022e9a0a7c001029d0bf600084ce85bf000434e42c980021e6215dc001161d0ade0008b14822b000408a42b38002177a151c0010fdd0a4e000869e85030004912422180020aea079c00101e5079600082b283c300048e641d3800244220dcc001100906de0009162833300043fd419780020a020c9c00121c9063600090e0830b00043aa417b800206620a8c32d0c0208844b1412d93ca14e44f040e581ca04b45638543158904b62a7898e81cb26644cd8539133901e6000815b21c9009e00084990801006e9188458802f00c42c64001948a0002001c3a70e3100060138017135e009c001874d0de2000400d807901ca498c6e040e5804e000c3a686f10ea201e4342801b0b6603943388de10dce0cfc90f890a81cb009c001874d0de21d4403c86850b622f0203cc017006e16cc5da84b0804f005c00085b10b66310c6c08027004b14fc2ac89be8007182400140178c06005c0128c41148a0f9c6184017802e00963548024802f005c1fc8c410a22000a021c54d0a762d4a014cb4d0a822d22013c0010b6216cc5a283f316a500963a686f10049000e00d84210b6d0006096801707f2000c013800100860bd42f580290a2a05ec076811102ce3152021c003003618242108d608003000400180270c1216c42d98c43198e1024661402780060004096801707f2180c6178c1b18520bd460b851501da009c0148c12804b16c426f40038002000c6698d7d05ea04b46a38cab002e0fe401485db18f1000e012812d1a76000465f82fb192603b400b83f90052000c62e4025800204b400b83f905ee0be465b8c7d01da00a4623800382ce43e2000c12d002e0fe416f800103a631cc6a3400185be064c096801707f200046a3873f1852006c21285251a7d00063a3818d00020e1416f87a500062eac0c940038036000c2da8c408007064c00b83f90ea2065c2d8869b0bf627042de82cd00120a4c404835706b6450c39885d91255000600182df032616bc00d81850e7e17ec0e88001182618242128c608003064c39f81ff000209ac612400182a2006c00081b913fa010c1358d1f00f20f5c01281b70d363494072876921b2079418082b6830b16bc63c826b1a65000e1648d6d19260f64072861b0b5e31744fe8d6700f2064c1648c9305be35f439f8c2f004204b42f881c505fa1ea43d6869b0ea2065c2d88185003605440008043042606dc0f0800304fa1e540f28301061a0b3c00982790d0e345c1e880d70545186e16f8d7d0bf61a6c0c9801707f21d443a381970b6206341c289c10b7a0b34004829310120d5c1ad8d1722861cc42ecc68709a516be01d81930ea2065c86991410b8208ac14886b285bf06e417c82df0f4a358216fc19303720be44af8bab185d064e2f881931aba352c17b82f9037232ea16ec0130499064e2f8812d1a6e064c3a6815103ae0ca485985d90be204b469b869b0e9a064c0a881d706520ade167800903a904b615b82e105be0b740968cab0592334a096c01707f216bc0dc85eb005214540968c468c0710b400d42b7856e16c43a686f709bd0ade15b82e30036180c20a896d085a306a301cbab056e180c00d8609085a10846184609802e14941fc460380360b9c62084250f4a366a2dac4251b350ade15b85b48bfb00148ff45b58bfa16d40dc8cbe8bfb324c00b83f90a2a16bc014812d18b917c60a8832d0e9a064c0eb8329030a1bdc66845db8072059c5f545d98bb2176c64782e91925176e17782f51a95176665d8c7d05d632fa2eac033021d16d62da8d7d05ba351a2dbc4150b6216cc6c0842d188630c22dac2e505ee34ea2d6c5ef05ca1ada278c2e709e1160e48689070b06242222ac6150c2e28c21f2c6fd0be21f1c1f24017802e11544fa801708aa16c424bc547178d11864dd8b8f13b60d345974455802e16c42d780f708be11543a68aea88bf44a44f8854f177d11662298a670b06298222acbcb0a8627ec2c189f288a716142c98bd2889b15d45a14447835a) (q (ReplayFast.packedGroup 6 0x16d4527851f08690fd65848b5b0d02198c1df83f506f2061429486d30a4220321fac61115da2dc41fa81fa847b1594589876684430fcc25d82510c0a252c34983f30c9e159400b83bf002202c43d7917f01a6088432683750be60ad43b3823d0d021c240c287370a52147c2d143f38c0a466421482510c0a252c3498a0d0d2600c41ca83bf019e45fc1ba83f3027e03c48af864e885309442b280170851110e0b2815f02f50a9e31a8443054e15c431a9157054e1e141c143ad802e1aec1d644358546441c2d0439381621ebc2ca422181a6088215ac0b1077e025c09d921b05020ad402c823f0c110a9656182a522622e4a153c07f0c6a455c21a844284d3252c148426592e20e8c1d28a3284a3094413580171ce609942168de484cb005c128826b1ce628444d7899e84a318141289139002e28441c9862b077e3d8c13282691bfa0f5420c8f5b1eba124c1ac82910afe1c241f8805684d3005c50889af1eb6005c2108f6284cb005c35b8f6284a3005c5088f6304ca3d7420c840b04a237f2132c0171ec60e4c3028287050a284431583bf00221844340826507aa3d6c2fa83590932099e12e811884cb005c508842104a326bc7ad419d8e8a004401880cf00d20c141838382802f09a4132801704ce3ae43029073033a0944058829100ee0a9c388425184ca005c134907304a23f041338eb900fe12d434f8754896b41cc213906c833b099400b826920e609447e082671d7201fc30283bf050a0a1c0ce84b501a210b472044b5854e416c01e801120da104421590651c8201743088cf31612033c131877b21ad0a9e20e842520da034472042218072088403e8058833b09a41328251002e3f0483982671d721a7c82d840b084a4194720805d1071005e00b8565033908662f986850ca106760ce8265002e01fc10c8a790f1d007e82482fb1ded005e00f8605002e44e48bc84b30433005c8cc8604803f005c0ce862b04ce09943028eb7003e08645898eaf054e191c20c840b1bda4a0475642a786b2102c7564219802e007c13282670e8e3ada00fc26504ce3adc10c8605002e198c0ce862b077e004425a87150c8e46643428ebb0a0a07ac158825d05260b7c39b8ea11d6a007c1538eac803f4a048cf801f09de396a282c0170c8e1814331826704ca0efc00880751bda106475786810c22141408c82b08d0b191c22c872b0d0912d613282671d6e0994133819d0c561bfc1acc5f50ca1005e0ce862b0c0a12d4058859506b2159425a8265002e03443c744ef89de03ea00bc359033a0dd430284b50162099400b864f0e4a0bfc06e823b22be06bc02381dd03bd1c9603f8375077e00440678305044a0fcc078915e802f159400b857a8d9f109475645958b2a0a4225ac19d04ca18141ac85650e4a44e425a86cf0af51d361b781968e4b0d640ce83750c0a2fb437281e70c9e027c60a921b008e0b3a1acc19d0c56099c132835904ca099c3a6435980923ab20cec25104ca18145ad8359033a426c5848fbb0f4e15942058fb8833b1814392826504a20d642b28fb90c0a2d6c25a819d083a1e9a394c7af0c991c963d7859522fd1b1e18b85ea855b2be4156829b15c91a7e01e8b208c0b181434f8a110d8e1c94129826d1e661acc2e090eb16011c96302869f14223d9412b8f2b0d66170436383d50e511b1e302869f14221b1c129826d1e661acc2e488ff01123df436780d101ce3de451a84111ee51b1e302869f14223d9412b8f2b0d66172447f80891ec61b1c06880e71ec228d4380c4111eb91b1e302869f14223d9412b86cf1e551aee129826d1e651a7e35d86050e020a0c2b287610d3e1aec3028701050615941ea87608d771c0414186bb01a2067430285650ec21b1c129841d1e611b1e38082830d7603440ce86050aca1b1c3b047018c0a1c04302872504d60e4c13c800721ba267a392c605072609e4003872487270e4c129826b1cc91aee30286bb0ec60a0c2b287610eca0f5434fc2530d3d1d968788a788ec7181438087630eca094c1358e651bca09e4212800721ba39b23b2c6051cd637f412a84251e563d6c50e82788ec718143b2825304d61d8c73247658c0a39ac12a8f2b0ec743c413c46bb8c0a1aec1418565033a1d8420e8f6304a63cc23b0cf5b04a63cb235dc6050d761c0238ccf61085637f2380cf6304d639ca35dc6050d7609ac2138e6e8d77181435bc4271ec11816134825104ca1aec38086b701a218147e090731c821acc2e087188c0b0944132870105063efc2b28fb90d761adc06886048d6f1c0435d826904a2099435b8fc120e61acc03f85c121d61d5682d842514f2390235bc25104ca0a0c2b28fbf1f72102c2128fbb1c2e014c35b470184ca099c1348eb90e020d623a6c4211d6d1aee35d91310d762fb43a646bb8e9a09a413287550d76022414188ff0d6641b483980e70b9210ac2088e41146a419235dc74d04d2094413286bb1f811d563a6825104ca253434582830d751d4686b90a08e9b09941338eb7084e3aca3a3ceb3083a11cc7564729a1d63d6a392d0dd08423d6a38cc4250e2343ac82d470184f2001c75b90dd0dff108475646fd88463d6a367c0311641194e01880510ca51b361798f668ca71acc03f85c90ca6091a363c41d1ec51aee0ce856508363ee235bc83906b11a964bc86888d3f108c6fb469d836e) (ReplayFast.packedGroup 6 0x1b2a1eac5f325510f0e1649212832b434c11b41838306065406b43b7848e092400385c121a50e5606980cb02f50c2612a8184851b0efc146828f00aa0a120cec00d03390abe22f8bc2855b3d647a582e71d9d08f604b823c854f073c0e88005054d0a6e0ee90f884fb09f405183bf030a0a4412a860f03f50a160db81fa8243440c090426f89fe1392136c4e50a06421a0cec0050339046608c86db043509ae2e8824c825b04b45cb8b990a861a32096c12d0a9e14f45cf426980762c8212bc5b306822d8212ac6dd0db2086a129c27d01461bbc18683c484a318c40c24221938e26f42ad8b4c80f71bbc0c240778afe0a32036c62b0435005e00b807b21d201b4110801700f6425c1288257050a1acc2e0912480db004400b807b04a601b403b4253802e01ec184807780ee005c03d90970f1d01de00b807b0022094c12a806d806a202403b83b70522003c036425584a644e41368221002e01ec84b8269142a44942df807700ae0a42129c01700f60c24128c221002e01ec84b914104d1088600b91a500f701ec1f682531176022400b87a504de00d411890d304a217042fd807704960954135822105360e4c230429b802e09bc01a807b07da08c412988bb21a61704125825504a217ec03b82ad04d709b413583c31d921a1c1768ab905362b62137c25307da005c3d2828504d309b413583f484ab1354878425380f60fb400b87a50bee434c003803504f2094c12a84230729094e1f6807b002e17dc869800704f200d43d2825304d6379c2118e8280f701ec1f680170f4a09a42d082af006a08b486991390b7e28d42d1840b0b9a09bc83942af84d20fb403d80170f4a0a1628283d484d3005c2fb90d3006a01ec3d2878e80f709ac13683ed00f63b1c13480170f4a0a1411c9139006a434c2df8a3512f90a161f6807b04da09ac00b87a51d7e08b45db407b802e17dc869803504d209ac12983ed047201ec1428b5b1612303a142c7a50bee434c01a84290cc60f3c11c81e703d6001c1df80110c56190c10d870b030a0dbc592407b84d2005c2fb90d3006a08e40f5826b07da1e941e7807b055e0a1421483c312060ea449a426984d609b41f680170f4a08c413483f59d7e2edc7634269802e08ac1df85f721a6002413486632136439c315857f03121944155c2ab054509a600b85f721a60014118822b04d6094c1f683f52272188c607828904d10fd600b85f7045616e414643ed802e44f49448077092616d41f68687079e25321f6c017227a170424986b325121e9430283f507da095c20e80d109551816129826d1fa23f1c20e84250956034470c45b5802e44f42e084930d664a243d2823104ae094c1368aac8927005c89e807700761a4c04e8017227a01dc3d2846d045a1e3c00b803b002244f403b869308da07a400e822d04da005c89e85c100ee45fc1f7813f01621a4c1df928900761e940088a150ee608fc0bd80d3035e458424945a3a0ca09bc75745a1a0b609bc756405b80b616d2156c0170f4a22ec04482210559104620886ed0dd641d212acead04aa3ee21f9c7530d0d095e1f983ed1092109412b44098812416420a9050881310242109062880f2f94203906b0816417a2cac23f0cfd15c6008830507091486328870304351416424826f0d9e3ada277c36f0de512d620c905e8927435c237cb09081910a64bb8ea884af095c7df4411a0921b9c82243d787b20f5c32843f59f7e095c83943f39c82095c70b43ed9f72095c82d43d59c8209bc6f642ab8d8e457a142c2ab05090eb603f8851048d0e5670b82551bd90e4e2198686855f004400b85f7055e011c1be42af8312060462d8168854f16fc0fd42a5811a294a142c2af07da186a128c25104da09ac75542519d4a09bc823422191e609bc45f410183ae052c0bd811f057501ee2fb8728802f005c128807b075a01fc080828504da088453c8dfc8443005c128807b075a0884142826d0d3e1bf2142c251020201ec1d6807f002e2aec00b825100f60eb4110869f0cf108860808251002e181405880d104420a4403b90eb050a09b437e8dfc850b0944080860501620884148807721d6034403d8017160108f60fd8387023e05ea110c25102021814058807b075a01fc00b83bf047a03446fe80d300223d8c1ea84191eb63d7401e8220847b09440808605016201ec1d6807f002e0efc008826d01a2381c0698f7d1602106401e8f7304430284340805d07110406128807b075a01fc1108031020202720cec00f0729040630281012272088411e801701620a44502819d0e023d8a0cec01700f6040430280b1052201dc8bc866b04a20eb403f8be90442067438b91390e8a0a9c502823d04da0a947b9846f1ee90406128822100a220e41288221019e0884028807b075a18141428251006208f403f8017077e00441c9826d1ec610742088f5b02023d721c9c05100620efc7be841d08223dbc7b9810182022c24131877b08fd08f603d80171ec209b47bc422180f6005c110826d0e323d8a110ce071ef210ac7be407b84a2181403d913904422c5c2598428844345e41c9407b84a218141f982210062034453c8b2100f61a4c8a3894a82db06240c0816c8443094430282210cc61a4c1f98565002e0efc008823d013a2fb404f800500721d9c3088b0916b602f43158375043204ec1fa816502f6))) (q (q (ReplayFast.packedGroup 6 0x10d68f5823883b7075c0a581bf0869046608c818481fb03f40ed4429a31a0d8a20ec36f15d50e2633188f686e70dbc255872b030909f604a80970039095609e825484b304bc3608aeb0e861b44158873484ab062c0d4813b085106de0eb81f70307052c0db4145830609540a291a484ab10741c4818306e6191c322825500220514239868301a6032c12c917507de1584384800504f909662b280170506254400b855704b23e9c2128e148aaf3cec2128df888e709540c185650712165220ec255030615943c7838983061adc12a437384aa060c2b285cd06e610743768255030615940688031002e308423988ef00a60e2220ec25503060dcc2b2801712a2034420e437384aa03440c182830ca645e212ac183002e029436383730c8e0954321800721aa24aa12ac18306e6191c36380a50c56268c8988011028a0a8c1b782550aad0dce0c186c7014a18ac00b83728d8f060c05280170d8e26bc39489268d8f187c3638017030626bc7f880a51ffa1c945448729830618ac0a28b1312a51c960c181452332231413c4387802205bc0b88033070d1c663658a41074a29221cbc39714811c5e1c583a3147d04fe1c2813f0bd60e02389c3bd023e00740bd80f5065517b62f686f08e2310b471045a9955e0ce4552415182a249122cac017129d155e1b381450b521652207c9a91402103c2ab46db883610846dd43519f6e3aa412d8f54869715741a88343069627a21a8c351138d0d5636d861286a30d541a889b88e033a7c7a4825b1f611bfe1b382028dfb0eec0bd46b3802e3a4479d825b1f4d060e0c1868a8caf00441e287348c63047c1b344af8c660922246c633030910c600b89108307051400b81832282464434388ff12210f6e7ee8f3704e63fb20c1c30f0306051484b85cc8307060c0a2926502461a1a1b0c01718a234b413a8cb486232fec09942ab89be1df4584813283e326444ca83471341060e0a281f12282060a132cffd07b638720e8cffd1c3a084c7c4418383061aac2579257028a07c40e881cf0b7e00142008756847b0c4400b891522a907c600b8911061e060c0a28017086244c41b0836924ae44c4218807f03820fcc06580d3028a005c3188151055607c411e8265012e047c140423da4ae0a8c8c884ca83e301fc0e0814524ce0fbc38e81f303e206e411e826486c30d843188151091918c670d8fe108323faa311c01712b910c603f81c10196034c2578b130862092c00285c90801165692287aa8307051487480d1061d05162ca81452512060c3454595828a060c06c91eb0d1515861ba862b050601fc32886b1056a45e221ac1ef09c1060e0c1861b028910c603f92670b2a195a0c1c145095e060c0a287a507a7005c4934183a1ea26120a2c18307a615940a285cc88173b8417d900087b710947f843d3828a08dc0c18017122201fc427868683070514008801701b2060c18780a50d0618ac11b83d30ac224ac2fa835921ba1d3400381eb04f10f4e3418011002e07bc270837386b224aa155cffd1fe6106470e4145802e051406886b3145909062b285b0828b09040358069061e029422e862b028a0d6c11791790f9a022413c91bd002602141558689108e1d2c1c182cf0d361bc2155c011002e035434189af02f60aac0948c210ca21b4c1b985f3086a044c56b9159029a10c452f4145861e09040348011046a0f4c344919902b210cc2318bcd0be61a6c0a243d3846a0c3c00b84af135e2c241e983db1e8a3cf42058f3a87b7005c1388e9b1d22102c74943d39ffa2a247f84241802e0904318868b0aca0f4c11791790506254420e83db0db1107637e8ff687b710747d382591e750e2606480cf0fa20f6c679838922c10f4e31882410d161594064806b00d2004400b823503ae052c32986ff07a645841ed86228dff45d40eb814b108e1a72329d1990ca51bf620e8ff08ddb005c67b825919691bae00b8f3704b23e8a36cc0171e8209647d446318482004418787a3014a15844238631045e45e404491bd07b60e0c163863508e51b2e1ce83a907562972239c01708e6308451a88ee8c6309040528561002e08d40f3808907b618c230fc0170c3d15863678560814b005c36580a504e2097c79440a5802e0292367d13106c51b1e00b86c704e2109c7a246c7884e3a6a2b0d1310d8d090600880d101aa03341878683048208bc22e86cf09be04cc093817b060a158222ecc7f08b91b3e898836304811b2e00b879c8483034489882350482079c363cb250d77005c7ee8e8d04e23cda120c0d1061e08d42578b09135e1a0c03491310efa0902270c6450c8e0974184424183ae052c00b81fd0d3a16fc3078c210e121c1c1eb91bd18922b5c12084e0861f005c1878f391d1e09d47ff46b7802e0344359c5650cd51a7e1e281228cf3005c335c6890cc216c231ac647028918c62398623961223ba22ec01719ee1ecc6284445889611742228e948c371e942e641e38d36078a302c2bd12b5173600b892a8b6b109c8054257978610dc5c44241a53e095c12089da8b673f7c2108fea84af095c94d454f819e153a193c255064d168e91a899c8b430214126457f823e0d7a2a7c0c9031a0892282c3d90c9901f601c807c89ff10cc23644ab86de1bc21c4c09517b60e22249c53f13c1116604a838888530f6438943f589ce1daa1f6c5f308b2) (ReplayFast.packedGroup 6 0xb432d805301a2103a136c02d0cb6014c018858d04de1e94136426f80ea00b432d805301a223ba136c77d0dfe1eaa111c035041f1d6c4e3420d8b6a3b2a078c0f1041d07960c68112833309b4272850104dd041e4c9832f132900b600b802c820b1df41b2409386921f8a016c8c5005901ce128843a805b01d408284d5005a00cc515811300e6014c08280930df2145c4934093820a00b451585d5012601d406a803300e6197c0d18d111d1a3fac0e9815d1fd211a4233846b1fbe26bc7f64105812601d406a83d1005a28ac2ea809300ea033406a803300e6013c140811314260da41af86d51186079453b8a711d1605742e192810a3100b6082802d020e31c437c4107812601d406a844f020a4a042fc8625005904160cc822324ca04140838075041a1354193420d8332024c03a80d5089d06660168bf1077a088c082802d012608341088465033210f2106c09300ea041c01686d5044608349328105055d08361de80d5019a1ad409390ed00a611e4106855684072d342ac89bc833309ec23b82b6820b088c083802d00ea284c6378093090a197c082872b05c644c40cc84b122720d7c35c86370dee080c36883df06810b8e2f985510c9204bc39582b7018a12c2106c5730419088e01686f10446249a083c10705c64994187444f87a20d7a083ca2b005a024c03a80d50a46147c37c9273089e45f408385c300a6013c0e987ff0ad5113e18782e3805a01d417186c30d8231bc31b8093090a197c3168cd7120a189c3d784750ec6135410182b70683177c227853915aa0bbc93a42e3805a01d4049865f0df215a49398123019a12c424182230bc900b6406802d18e2024c32f8a2b005a115c416926500ea0d04493845508a20b8c108846888af197c0498075005a49941a088070af211a222ac56117aa115c80543418e1a05c40a6913106d2068c22a8fea81e720b434d803781ea03c437e82cc805b197c0169097006e16340798365006a080c4e3856113222a5c1a08fea81e700b433a877c805b03cc01640358bc63cdc76f82fb1fdd00b61b2851f0eb6440c4e380fd09f200d42ae858d005a26822b0c9c70c322a7a234c949157e185456040f3877a024c03a80d5019a148c28f80f308d215e42b0803522fa01cc2e1805303a61ad42b5c56b09b115e610884510ef911a6637856908d215865ea84e98ac21084274455d8aba0ccc55444f99dbe3fbc1738fd288d32b5438b844f0ec224e2232c4651d2215e4804446588d211942338e9c88d340b42348e98864f0c9c51e84f90b510c9e19385f08423084440842af89f20aba198c34906860cc44e54781a0461054808462d8d821922128c62d04a11dde55f84a7157907961de81e48e8f17b41b446258daa1bc22f1c6251d960bc477745b585f23d222b0c7471e8907962f181e506550d2e6218cf30cd2039a082c1050c9107c62d68fd283470d2c0f8856103462ada142c2b70509024e2da8093212e0c3a2dac9af0127024c20d41e5806607945f5441b883616d4803441b88361084811440b88163ce21d7c3af07462ce23b4c0ef0ba9024e049840e8ecf18cc317807a8ecb0adc1af4763a4e601ea3b0c2fb24c51d1e77582fb20651c3639883d48aa30ef436a83d8895b2d0449b84ad167d03f607e85508bcb141437844758b921ebc8d544579d3611a4818445188ea4a7451a4309877a0c22227ce671e76114479f443f971a157a108c21123a63a721cfcb8d073e432c2d24211889e084221ec5e5087e10f4386807a8263292c52a898114de04c451c421188ae3a42016c211201640cc775802d1fb1125e5ad9157055108461088f851f163b640168f9085630ac424b89f489f31d1c27c87288ca7048c23645a98b52194c5b1833d0d19177e5438aab157e265c0988aa283cb06bc0f244f394d6177c53d4327864e262210ec21d09ee13cc804445588aa29fc30c8a2e8eb728dc7f586e71fdd1d5615c82908a0b17cc282453d8b7e2e1a22fc2af08be2f1c29e89f485c73bac7a282e31fb11c5e807901d08a23a7a2c8c6ef07b20eca29ccfe31d1a11447ef450382fe05a224cc01109310df6008837c82630694098445b802e116a278c39d0e2d114e2c88452805b140c0164065802e019214bc50309e1082e00882968413082410540b5816a14e21e4c01707911d3632386450022086a0c1c1d7030515a6314856882631964098444b828a2fca222c445089640542288e9685eb0bd417b8ef88e8f3cec80682751d211ca600b8ecb1dda09d472c465f828a01d2274d00f1e760bec7714327a1fa197a191c327037e0c8a137c4e904de4212392c1a70f551c8e09984de8ddb43b426f43e193c627544f289a707c22772363c34d17391ade1a3834514151a7e20b904a87430e842ac8780841f03d40bd42098296083c1048c228417052c688820b185516a62d489988cbf276c19b89cc8ca70d3c19b89ce89df05443d544738eb61c8c3f943f393ca151c5cf439b930e151c539439387362c9a054c0a90f050dc611f85328187030c343865d0d3d09b6843826d21061392106c0f304190ac629f855913e1099e3238267056106e61b88a57037213bc23941b994ae0fcc0dc43718d120dc434541b9a4ae030c1c981b9078913be0eb814b0c8e191434284ee86e3197c00883708ac30d4c473455781aa03340bd4473846a)) (q (ReplayFast.packedGroup 6 0x106471e410d875213c41c88a4c82170434085801c859b0b3c1ee82cc879b18ac47191bc872f140c5c6849686a31b647fb42a5888a0a9474b42f98c5646f43e6835111c503d616782cd01ea456a17ac4f1072e2c9a179c09112010bc63cd808885130a243e642eb85c23cd2110c3cd04410ba62d189c6803f007c17482eb0d9a3b42175c2ed05d63b5a00fc01f05ea3d6417c8ece85df0bcc2cb42e985de0ba41788f02882310444e382d985b21dc22d2cfdd1fde0b847e942f385e63bbc175900085e70bb41798ee08b470d341a989a48b2f3f747f782f91dbd163607882ca8a73165c29c458b877a0c5c1ec447da446248216bd0d708fa19a420140e385ae407a010c02101c5162637683628af30ef493445738266131a2b5c9db0ab22e2a2b4c5fd24190fde00483f68ac30eec165455d88423a422aac4211afd154e5dd84211a5515360a7816889ef13dc5dd454b845e00b2105c20b1ab5151e2a3842315f5151e70f84172005150628c852509b1082e5ad820a81731dcc05c80bd07fd05d60ba83850e160b3a105c20b161216fc5ef400182c2000229ccbd90b12300a298c533098d14be065922c8a4b1dbc29144c586120d8a10bc2171efe131470442bb857608da288c2370e49141e58f82ba81df148c28c80ef2299140e5ad855f05510dee58f837b100503ae11b835b1ab503a605d81fc813743e404d80e901d60e52280c31b06c5082e5ad8b0904162b3c14544f9807e47c2277c1e7046d0cae641914d01d20caa1bec37d031206040b444e5834e039226ec23706b60aea1c9c5a503510dee085810d0c0906a67a1902b043e38920aac4c10226047c076832a817f0c5418b837b035205ea054c393017e0554054439b8736156429f8982872705541c980be87c30fec35a40ab886e02ac2ad83e0895b12b40c2405580aa12021aac3fb06a9133e5dd8423084230f2260c00724f112b60c1866e894b482c86386a324450dee0bd837b07b5128e08f832a86cf0d9c250d0ed098d124e2ba8b5c891b1d0c3a58118827f04fc166891707f104fe1c2813f0312245c1a844798e861d2c3a7811888ef1b6c5dd4037806e0b3a23ac3f104350abe25682af09450d3656c8af3069a269a235c1610d310cee0a282dd88d61a2a169c63306f20b741694335866a0cec1a3832f16dd0cd619d8b63066a2e72235c5d3096511a60068642854b11a421b82a488d325540468a628677271c598833b16390b6616c82f305b63bca16ccf0305b240ea233c25d0e6911963fa8d1088af020c267445594161a341a389bc883f3f947ef841f1c350a96152894484a30944888423384660092228ccad091a0fba227c23900490fce164872b07e21d321ccc3f3089e0e644f2444f869a0d145d6443d82e24a1c39d43fd8c1214921f9c9c716660d4c4e14399868e2882000c10b02b6000400e432787e61564249429f864e27ac1cc89d483471af4362821a818f031c34f8e3081272adc14f8a928087068c0494029938e010c01443cd938e15342aa89c2879345cc0f091568127024c93a438b8dd63f72194cb0906510d4607882ce869310b4721405b80b6120a19ec14509650cde8548349079a4002014c029138d0ca654183fd0cfe183419443338a3e148c29485a68663168c2ac854715950c9e1d2838b13b10b8e7148df904ea37a20a8c15113ed091602c827c820f18fc07b40938126041a0d1c331034626e419b89b683470d3c19e8b1a82a318f44fd40638b1625aa012c02506a20f3c0d140258df205441228025002e05440318333133a152c4cc851112550096012844f0ab2151c26e8aca804b1be403191ed087a089c0e383271386152c01282e313790c9e2ac85530a8e2d345a982e38a0e0c9a031c06305c647b427743518f561c9c0e3843c864f43b4866852f0a62183c58640c788462002031c45105c625e48a58351028a1bdc15b86d3087a018c0e380c711d2433471a84151c65018e8f684c101ca1b0c19380630b450d461718451087a0d440e384551562185c71a806711d2270c26a83c886a30b8c228845706a21bdc36086d301c90d4621e91ed064e10b4211904d21d60d44754925904ea413a193ce35084238c4875832688af17cc36186bf123a178431e904f085a38da228c2e302a211421e4c0170a9615644de89c513721b04253867b13921fe43df83c888ab11545ac89c30c7a154c5ae86c1169911562a58559137a1b0441d4151a3da0542228c2450666113e4ce853f09ba266a199c5590666113c5fb8aa6889f0d142ac8ab2887b10f421684231eaa425c826443d9bf638d484b84211c6110ee4e4855916b90f7e05887cc87bb03d41c2401f803e3d4a1e6c2f11e710b8e17191410df20f34393801706910f3637c82e303460f3437c84d503450f6e07882d08703005c1ed4349a1523f721a0c7a112ad0b8e1719097039e00fc37c876a85c70f3c17143279bf638bc1388dea85c71aec37c81a2855f1294250893c852b0e041c182430b6d02ae5ca8af3175202ac5bc4281852a0f7212ac25502d109be395830884db27842a089e8830f061c281402d802e00b210ac49b1361041624d8b58805b09bc082802d0cb6014c03a80d1028a00c492e81230b5e121c3c04105842a01d401680cf222a00b432d805302090856136826f0f4a0da401680310b1a08543d5426f80ea) (ReplayFast.packedGroup 6 0x29e405f87d90966120c6798aed066606c41b140bf828a005c4b380fd12762cec04880be84ab0d542f985f70bea191c19683d10502095400b848512ce2cc45a88b3b074a12b212ac3d1067a05142fa86470d0617cc28f801704aa0dee2e7883884ab17d42e185bf06f20ebc49382550a5233ca1bccff108423ff21aac33d028a170c1aa82cf87ee0b3a1aac33d0bee1a0c0a285c3077a0c5c87883f7030a29e41688379014902fe2ae8e9a806f02fc01b433d8bea1732195c23b00490bd619e84b0859b0efc0c282a304ba07ac58242cb805a009215ec629078d0aee01680d8855300b406e4079819601e41ca426b805a1732132c6910309044e125808e8033002c00c811284b7315c65c825b19f109160a2848b0d5e0ce4247814509160ce424888ec843f0514243407580ea00920fec033037507760c2831707f1062e05c82a882830b7c08c84d880ab356c02a81fc8243014c906411187f614d2069c42108462c1a04dc35504cd010612d8e14804f399c6f4821f1d35006e02080d90042009c00d804106b60514944829b035e056c88d853d0575010600d802118b60084013801b028a0044020809b035e25841ad853d07f9026e010801b18b6009c01085fd14ca006c0a2801100820d6c02390c7028a193c29e835b163e08dc8af81fd0c86141a020c0cb01a64a2404d815b031a091411b401b803601042ca410f8cb2111a00dc04101b20084013801b008204940d7835b0c7217842df90ea8083006c2f1801b035e008401c80cb00f202540c68011003a016411b81250b99006e013924f0042044454585b7075e1e3c00885fd022210bc020851321aa043c0a085bf0f92006c20183a8804f009c0108145024214f462d818b03660d5c166418b8042048462d81450c9e009c1b1818b035e13bc0a28b1f0d5608dc0b7852706361cbc249418b804229940908c5b06c613bc13c802701490486090802115921732090c1210366009c2cd41218022009c0108363024208ac0928b1f06f62994641832b02661d0c3a58515070611b41d782470bba0992090c027061d04160c2831b0d39009e0828021053602540d7807d002200e43ae818b0a4e042c8dc812121a616fc013840c824311bc11b41058022008401c80cb01a6026c03c817b012a08fc26f40a1989e287a044c80d106a137a01ec03d093a041201ecb3f094e2d02010c08901b2022401080a1035e186c0a282ff0c7246344f6859f0242137401e853d0861048600b82370b2e0882050c021035e022430d82370c7204842f08d5b0b7e0282090c089004206bc06e863905fe186c0a2864f012e0eb2050d0eb081900f642582830e690086044861b0ba600841ad924f2452077401e8237249e048417f8237028a07ac2338047059e0a048af82f5240216d201ec1dd24520bfc11b8011028a00f405082bd00fe456c165828106ee12646ad84630a3a09aa24cc03d03d61ac42ef8047093100862e980890c360082135c04504d5008611b82ff2262429c1b1915f05020bd401045e980fe47d22e9c61b011216540a2864f007a028403f84308603183c3ab4021860207fc00b8fd51c3a3b8480080211e7116d60a28401090e09aa166d10107f902262e680890c3605142fa8049008e16e431385b5242a0b322dac61b01120514024864f0f5e15942d3450789de44043a0917e896b0c4c01b43fd8a0e08da042c31501090e5e0998127010b02140bd4151828a289c0a28150811344c4044412195161a72075c5b5082a1c42044c4b501a6032c30d8237037e0ff41ad8a8b02461cd4044805d01d602e43498459075e028401e878e8113048c06980cb046e0514258852f01122d6c09083968113022421843fd8c3608dc85382810e4d04862e9858d024201641fe44b58c360c3a0ccc01703322b4425a45dd8bba051426945e3835e166a2f0c2ff0575177e3a28734836b19cc0da457987721cfc2bc43f187e2100a233c0110bfe119a10ac2150eed0eb60088431057a0eb41629266896b3fe47fd8ff10bd23fd21bbc3af05020dda1d4d061075241ba1bbd17705e909ae83584b51c750216042837704d60f6a29bc4790a6d140e05c85028ba70ddc2c643af8d960eba2dbcaeb0a2b1d0c8ec85150e69166e0a2859b01b1043608682f485432b845af82a1167116d67138417202512462488b6a8b37166c06b45af9ff640b41308faa8b5340947fb82611f51084600b821083b3250449881d9123d13365428f4486e3004c266837082431ad409045a7879a02920b2c09f02ca1a622c7c5f30b1d165e11585968b47079c89c4437966210dc5a643af875e1c622cbd0a701f914e660a85388ac315842f5446b813e00e4235447587b211d22c7c0470d91161e1c88b7c861b1b7418642139bd2084c73b40e981d2120a256cb4d16a2163c598449387b212b2226c44d092515d61e2836f061914e601c811289c3060c0fe44538cee180a226c44d0aea16045ab401b88a6006c5318a7d0b0e29d2244c3bd09c10ace322848883170acc2e74079831601e2229c4530a7111760a2864c86c300443aa43558cd20d52185c45d06c10a2631782888383070c185406d838201b210cc1bf04310ad604a82b4891306fc3424101837e040203cc17d00f11066040848884b3004412c43dd8c6a1a2a00fc01f218e40da12fc0171fee3a5c12f8fa88753)))) (q (q (q (ReplayFast.packedGroup 6 0x1334373870080df01bc0498145013e167c944856502d501be03786830cc2005c120406f828a027c2cf86470c8a004420e856500de148c09a826f085101be2b28645028a0044323841d013e46342cf85cf010200e40858103177201bc2e58153065603dc1b1826f0a8104d60a2809f0b3e173c60a86470c8a004429187d30a36068c0a080110e0e054c0c183b1089d049e17d83e4820700440d1825a81ef00bc0b082fd024e0d8a031c59300c50206134809f02ce1e9494385390a3200e404e8081005e11ac94491cb0b86450407b8a8b0df21cf41188c91002e14ac2a340f78f4a4a1c28c873b2396170c07b8127099214ac1498191020604d420441939faa400416d8fdc826b0eac2c34103826a040a0c8c73b089a005c2d7413587560e445c089d90ab62e1207bc73b01ee08042a0810307562ca41c889d9170a15245bf40ab82ce1cea054c5a505aa0bb4128407181ee064c055402f80e2024c19981910e9e0efc1dc802f12ca14cc93784d2805f0ccc698802f035613da017c1ab005e0e346568d1519ee098462d8d2c805f0ccc698808b03560724687807102ce06ac5dd802f038a0eec1dc81351a2a34043c587e90b5a1c540544071811606ac0e48bbb06660764038838d005e005c6988d0f1a4e13f4680878b0fd216b438f8d1480e3022c0d581c901260ccc1df83b9195a08244a687490e6e0eec1df8d311a1e349c67b8d150e3e0db41308b8112862e0c0388ae2841332b404581ab0392024c19983bd0772082413f832d19b909fe3a48737077609fc6988d0f19ee3454170871f251509fe5dd827f1a8634d421285bb0462309a13fcbbb0e921cdc14e827f0e3e1c8462d8dde853b35cc6a484250b7608c4616427f877e0ee413f8d0b05c20a8213fc14b07760efc13f836d15c508260d58bbb01260ccc69383bd077237342128c39005a03441188db71aa20a7422941d983fe04d42dd802d041104d60ff802d026906ae0ec8cef03550766199926e83570ccc14e8ac903221d3c286853309bd024e199875307721a1c04981310296075c62d823481271d4c3438333233a36940d5814502960ef43a783bf07721bc46aa81d90126119219ec3bd0e9e0ee466243338fda133c3f68bbb08ee15540688120827b005c2bb8e9904ea40b2028c83900a204f20b4c3ef0b4205a218ac325096d0a4e09d84a506fd078600d8368806f0a4c01b41438022050c0f043058d1e12f20a3c3bf0c8a191c0088683059a123405c8b5b2272140c0c5849703d6051c1e44301802e154a17cc64509550ba61f5851884b7096439b865084b3189c29042558be6192c482807b07a9094600b8fda844708c400d420d88161764106421d85d20d341a38345136506ee22a81bb0d6e1b1a0ddc9c706a62cc20c9c5810a76480c949416f8bbe1a1a0a6c7090e71017e1b1805f06d103fe5a780ff165504f611a802c81df093412385c90c5e0efc0cb40d58e961d4c3fe8505179d01f60888a8b02221c1c03e873b01aa137a03ec1110e0e1cbc3e9851900fa03bc3b4832a822312ec25986610213004439a864502220464084411187720eec00b810d1a29042612c84de81ab12ec259866100221d0c3a4825d0e0a1cbc08883fb031e120c128855f0882001c869808e80fb12cc008873b0a46149428c87f70e6e1bc412e86a100fa15041f0836280b7063c02d407d8b92316c008802107a212ac2ea817f0a2218441804021844606ec2fb864f021204f406880d5019a00b41e8822f004202942f981310b860e5c0a6865306c50086010813d01aa03342f9810900fa06ec32783d1026200b4117872f0bea17dc2e185bf19e605bc0a68189a2720bd20a6c14d05f105be06a80cd005a01ac0c9857107b60ddc204413d821217cc898813c829b02141e6413d8262006c3a34109804217dc2f9832b01aa0334016823503ae052c084407d80fa135409e807d249e00b419e413d80fa17cc2fa8021077206cc09e835704d504f61b2801b019a0fd203ec5f3027a01f4098c3bd24de0d8a03ec07d027a06ec2f9801b06d20d7c36a85e480fb04f401081bb0bea17cc2e385c3090a18dc06880d5019a00b403e84e7045e148c00b821d02620d8c2b983db062a0c142ab413182460d6c148814d026104f601085f70be60cac06880d5019a01f4084c4e70339008601082230b8e0ccc0108109044606bc0b7407d8bee17cc1de926f18fe2c941b1825a804304248c68223037617dc2f985c70c9e034404b80950656008403e87f70de204f43a48736827b034400d8631072900862fb822301a20cac0dd864f021246342fa85f30b8e170c291816b0042062409e81370fee135c37883668313025404b857f0729042611181bb0bea17dc2f985c70b7e193c2cf81890116059c0af80d1012e02540848395065608fc00d88c109c9062611185f70b82062405887cd014906260dd864f0b3a088c2cf8189100617cc2e1850904aa06bc0a780d684ab1d3c0c8926f0a61062611181af0b8e062412a80d686672c7c12ac1390059088e25d81bb8bee02fc19582230066051401681bb0469088e2fb80bf0be6067600b81338df2088a05fc33d0b7e197c1178355017e04cc679856f0ef902fe19e81450d0617dc05f920d001a173c0ce81b184f2029205fc355067a17cc2fb85f50d06191c0a285c70b7e09540bf818121e2) (ReplayFast.packedGroup 6 0x8b47f2821f16b6040c2f8401d814607bc06b804b002e007409d80e103ce006c0788b0901f63f9470d84131fc103ee1e082451c46105c80840f182d211fc3bd841e81c3006c058828b04560302025c0a303de035c09d801d016207fc034806b019e0454078913908da005c18f8be90dd2087c183836b044a3e348138fd720223b9c07082e705861e4c02540f1819e0624058801d00d604542a5822d032a0894078816901f6080a0cac693086620320c4c0b103ce11b4374874b03c905a60f889cf065e26f209dc13b0036152c0c4413b8df22032063c1e709fe06ea05cc6f90669007600e81af016200cc05c846d0516199c0b440b9835e02c4019801d04ba079c0f482ab0276050c4ad801b037e46e416c80b9137a07c40634143835e04e406882a0827707ac31c920123ee28d4203401d835e097405881450276090c0f581e9016a06c40198471231e007432780f1055a1c3c0ca81430e86086c1f482c90c7208b42ff42c981a2006c37a8410855b213c3af4243835e02c41e0846d05161d2c12182ad00d201ac0f282470e820ad637984c6855b006c11c425d855a097415a42ad87822b4415680b503620ad61ce83a516a106c60d780b10362486c4ad80f104490ab61d1839d14850976058846d0516040c2ef41f1868a0ce458e40c1816211b4060828a83cb01a4035871281af2bfc2ac89aa80670794019803901ad07be8988b990ab21a320e5c4e1046d055e0f781ed04ba0412085c1eb042503ee156815705ca159a011ce1b1e6e3fbc01185ef01f6072c7f3878b22061fa40f8402b8056042a0dec02b0379079601581e4822b00ac08a41e180560782111c02b044501e60158078803700ac00d41dd80560772159c02b07e102160158084806f00ac01b410580560412155c02b0b190a960158474854300ac2a640018056000209fc02b027d0a7e0158442835700ac0d5429d80560f6a078c02b01e106fe01581be852b00ac3b34073805601ca142c02b0509099e0158266852700ac2c842898056155a143c02b07d90466015811884ff00ac1b9427580560f0a137c02b072901ee015807a84cb00ac15942198056086202cc02b00b1098e01583d684c300ac1ec425b80560e9a12ac02b067d053e015814e84a300ac16441d38056074a127c02b166d065e0158196848f00ac131418d805606320c2c02b030905ee015817a81ff2b6c07f893a84272bd41b04207805614120f1c2b922fd044608884868183051433680c10469074631581cf804219420e6cb5b05e9000e2c98002834f00ac12a41938d1642820b2c1ff005a005c0d381ff02ca064c8a08e9a832705940ff81a703264694818416582ca07fc0d39097084a45220b2c1cd02ca38a20e6c1a703fe46920b2ce27034e059401d8213032709dc0e8416583fe073c0d3414b83c6093a049c0171dc1016e015803102ca024c02d82f4826b00ac09a40a98152064a02bc057002e032406587a5129d03ae02b803b03aa03248a0802b044608e202bc14b07be172400b80c90166015c075414b8192188c06580150856116a0a0c02b05120992098c24708a20a1c38e412b8cc60732017c141097500ae00b802b04b604c4688402b84b63444015825118460c041dd83bd0e9e0ee468a802f0a2e3214671812b15d60a7a017c02b178a0c02015ccb5005634c418085f91a5610b461189af21d634b413a8c50805734ac65a802f190a0bec2f7802b0296081c3e7878b03ae1fa4691928f19b2343a017c02f0615096e196833c84a308c42bc4131877204c20dec1bd0d9228ec03d4241887e455a115c03b248508260958e1c83b3167c2ce80f883af1e2c3f4878d00560bec34784e306090726017854e836306bc0d841c5805e11aa004c00906e1016e3a5805a82ab0d6c0164103828a040a000c0390001006600c8154837f06bc22c41b1837e0ad20d5c74505a506560088294832317cc13741418cc20bd209ac457049504460a2861c8217006c1af4103820626bc07b8109802e106a081c0f70b7217d42ca40f7804216e2074c0b106c1026e1f18238812700c45dc407d98421c6c328806d0c52082c5ad80e880df01f43d2864701264354003806f028a06c40a384b281271e94940823704764354002868923321984231835b06260aaa03ec6450c8e026c04980f700fa191c2cf872f0e620514088409b80fa167c39787310c8e051404d835d022203da04dc32d00fa16642cf857d00de051404d86830cc2005c4da861d0549026e03e859f0e5e1cc4323810880fb04d403786470c8a0514008814102c21a24259814702d601f413c91dd020605c485885cb18b629c4085823724a2014c40c842880fb04d403e83b9077a1d24882836280fb05040b08689028a12cc03e8011013501f60b08689028a191c0c883f300f906460a081610c8e1914008819106de137a0c8c6470c8a184c081416b800e43c40ca41618d06198400b85b0828304d411781410d0616520a0c1d7029604d403786470c8a1a2410c816102821d320b0c22b030607ac38491bd014904d603786470c8a004409a868302c21d0c38482cd237a0294323816123961f4a0b0c645002205840b581a3030610d20b5c16118b6148a0b0c1350d06191c3228011046a075c0c1814b0e9a068c0a0c2df05d104d63228647012603de371866a812700441b792548103)) (q (ReplayFast.packedGroup 6 0xac3fb9144805f00743fb873b003200048c686f5164a12ec00b8fe51fba0abc8548c5b05dd00760179199005e00fc23f859f0b3a000438a81492142007401d80490a7a011c62d85f706f9012600b8ff7204a09dc74b403b807630549448269023a177c147401d802e3fdc7a0861f04e64a0c60a9025003a011c26b403f8b3a130c5ad81a0805f00ac00084bb05ea051c0b7401f830230cc1484019809200fc0178001003212ec24f861e803300fc00c81710e5e00bc00f8011231a191c322805b0d120f748cc8363014a169c163854480b7004434184c480b304ec4d6403f807e012639d8a95005e007c00c918d06c6088414081d9094100fe0248001007e00bc00c8715029216742cf8c15008e135c25d849f002e0072024c001007e00bc00c802b03fe1fdc8bd8261227e005c1068049135a12ec1578815204e3b9c80381271e81015e7eb90271dce0a5c803403f803200fc021c16f005601bc8c58001182a46343fb87fd22f610642d582a3033100fe0b7802b00de462c00085cf0c8a191c01780110b3a1cbc88881610d12098c08c830900b612cc0c581ca80671a0c335402f805e00cc015816f000201bc06384b28067000425d802f8f4a00ac1188594803f00ac00084a9003e1e9411885f7002e00bc25d894e805f004417c401f802e12a400c832d00024634378812f0da21b4c3a6802f0afa16742cf84d1003e083415780a501ee187a017c7f70de1006601780ab00560064118830e803300bc254802f080a2a54015918d00660d8c0f384ef007e0062019c001005e05bc24f802f152a4634000873b02de25340ae80ab006600fc1874033898247c43ba84bb0b5100be62d802b005e08dc0158b3d0002483409092a700de12ec207402f805600bc1178c5b0002463485383630c0e0c641e681c5014900be015802f06b61bc43fb86d30b3e058c0ae92a704b500be59e8c5b0002063c01581c5006619e401784b3028e02ec9068237020a1cbc85640338002127c25d818f038a316c30f402b859646343a34029836e183c0fd84690519008e00b838a803f462c1069029044210dc07d82ae803b3d0477380e3204d000602b80af0196025406881af231a00740118cc90d82007c0ad818d002209f4000805900be08ca00fc01d00461af4360801f0052015c05780cb012a025c0d7918d092a0a74015836306d200cc0bd81370022476413e81ed094500ce8c6801d00461b04015836906c602bc664805701a2221a015c057015e008c06880251992034411d4023803e00a439d401f803a136c0148057015e05148c6871502064a2429e80470066159417a8b5b0a46032c04a809701a206bc0ad80790022040408f802b003e08ec11380170086008a019c057015e032c0d7814525120074014809501a2463415e86c10d8a004406a91db02a609f487580330002017c1954033835e476c0a2820700661b7c1604033828a0af410380470a7a1b8428d85290a5d00760148057015e032c068808b035e05148c6803317620264944918b008e0a7400e82070b1e1bbc19540998052026439d401d802e051407e89ad003a2cec5a78b3102ee2caa04cc0af199200a40d78bb100ae032c04a91d9026210c2014c057015e032c04a80970b3e0a7c008823f098e463402b80af01a2059c2cf809700220254065829f047e047c0d7815f005203343968cc90d7e1ae406d835f00f608dc15c809881b7332419540cd8056101415a4029819603440a281030e5e1cc4944847d0a7a011c07a802b050200a4219917f020208ec00b8227008627fc54c40af835e166c05780110b3e015c01680cd028502be057895b00ae02cc17a40af805a01a40d78386815b0edc116913880af015c3d18803035e015c06d80ad01620aec06c806b0f46074c0ac81150382486c12a825e80af0374057811b028a015c20086110a7a03aa02bc0dd019210342b2805681bb06bc15480dd00d2046c04a80970022091c1ff8139039227b42cf83e9081d046e0d7811a822b06bc08a821f023702cc15480dd00d202cc04a8097035e00440e48139048e27b416b859d2222046c2e48cf282770764814411581b602cc10f40fb822a03ec3524115822a04ec37782610be6004435c829904fd04ee09d811481f7045407d868300f61cac09dc5f30dde098432840fb827600b408a844f04ca04ec8ce86830be605142e786510c4e03ea09dd289028a173c08a88390d0608dc11d82190c4e01ea08ac1450b9e15945768a8b056620e405c40fb84760a1422740f1a41a08ea070c72b02e60612069c0391771031e06386450c8e19840c2801102320dbc26340c78c8e1cbc94491cb02e103064998b410c822d7a05cc0d30172105c20a8e4681730d2483d40a3850e12aa025c6470c8a09fa00ec01d00962b1c2ac899880cf071c2eb404b828a012c504855917dd012e0f7806700960d0c1a789bc80cf06b40d28a06809707bc00b83cb0f761fc40258a07094e27bc33d404b83de005c1e587b90f2e019c30b85590452071c5a6401d83de035c00e801700960f9c495404b809602c42a58069063e49f4493404ba4fa16cc05180b90096258205cc32d02d2079c66480c081470cb40b48be1101d012e19686ad02d1007606b81ef078204ec00e801700960cb406380b8809702c402591390516087c0818fe504461882025c0d90a96) (ReplayFast.packedGroup 6 0x5542c4402f80e22f0401a88e512f500ae34d801922620074015808307be0a541b18317028100ae04280f2803b10c489e823c803303a405884b48013070c06280b3006d001e00882988003463400880070012006400f802d004a0d7c1b486ef0d821afc35c802b000206140cb8705003a2a340f98212803b03940b28431061e07cc9334001803a4634004802d004a0da4003801f000200440618314805700748c68009005a00941b48007003e000400880c30e120c5403d401da31a0024016802506d2007c88980070d721b041af801d24360b1407c81df21da0594072401d801200048c6802d004a0da400f801101861b9400c801d004700bc7fb401da31a0024016802506d2007c00080070dde006400e81850046480425784308047004406190a0803b4634004802d004a0da4003801f00020044192801c803f001c3958731001200448c6801f02e242c4011835f06d20adc2a886c104a60f14953804703f229dc928402380120b2a00fc009005a009400480070be646341af83690aa203ec3264019801247b40034009800e00243988019250e016a00cc007001217cc39587310002004400c8171014a18ac00f869b216601b40c8860b061a05ac265401f801218ac003872b0022486c1e6824d003e061418184c0803f18ac2f9874b0d2a042c0364019802e001c00485f30002004400c801f00722ee401585cf182a071404e818f025200c4296874b08f2120c32284b7004500ae003801f0012000401c81c5013a00c418e802a8063081c03784c080570c8411a4023a1420d4200fc019002e001c00485f30e6200040b6801f11f60af425d875106a1007e00c80170012463407d806f2316007c0048645000e00440198190803f0d8c59280228033001c00485f30e5600448c6828306ea18ac2ba921b0d3601b40f5830d14b50026003918d003e1b0400c8017001208045e08035073a041c7ff40098062001c01d830f0862007c3608011231a00240158381164a1ad43ac832a8057007c01d801100124684018800708620c3c36086bd005646341b190ed0d6a143c3ac816d007e486c0ef8236807f01fc93381e70e3900ee01591d8806b1f8413685430ab62e8a018c007005600c200cc0190d0d007e0158007003e00c6664843c803f007c0158031086201fc0b84031886200c400f802b0032001c0008011231a09342e485c10e0a47bc14a8197056e08ec3698051027a17c439484f502d204b2018c02b0299007e0158019000e463494384c1006200d48f78431049a092c00f8bb0806b001c00886bf0dde053407784308063001c9438001254e03c2017c01723c900ae0158019000e1cb40c282510b3e00bc2fd87a5130a434c36480050dde0adc369823909c200fc108845e805f0c3c015c019000e1cb40c28001231a33240158031164210c2015c23b046e01ec2804019800e004400c86690cda19940d1802b005e4a1c2608112805f001c0088019005e1a6c06285fb00560c3a017c0070056061c00880190cd20c94336874b231a486c2a2802f011e26148698005006a093c5fa40358056006433686690e9608e40c3824e805f17ec047402b8032001c664866d11fe10c200cc0070056332401580190002220a00cc0190057000400e80070022012409584b7061e08f42fd83b70296486a00ec4850325006619680170e96001c000918d179e15f42ce859f250a338460a80730872006447f8cc908610066331812b2142401c80f84491dce13b412b4007802e007401780070b3e006419b84f9015100760038019003a316c01a401d805e001c0b3801d0076010c02b85d100560924052402b8ba2001c076802f02c6007400c802b23ba0b1c09a89470475015e0b3859f14e20c3c023d1dd098209e2021c5a7061d00ee01d802f000e058c0b3859f003a00640158043008e486c11d814f031e09540524047a1da431a021c03b005e001c2cf801d0ba21c0c36b86a700864774260824a808743b4905403b805e001c0b3859d003a14240ec85d10b86486c12491cb0149001e017859f0b3a15f400e801900024634003894d0076011c17782af0086015c0ec84d7079a305425d825e80af469c8144043969e035c59d893b169a0244053403b800e000400c801d231a25341778035880a1bd4107400780020b74017859f005600d45e280190372167400e80110e5e17dc322928923d247ac0c38005000e08e42708be706120c8c043868300b20bbc2228b3a806b00640ce402f805e00d40218170806b01dc0178019000200748c6894d006a1cec01d91bd00ae159415784bb0409015e03b802f0032000400e918d129a00d439d803b135a015c74587c50b8a2d2c56880fe80af00bc000801d231a253403b8019006a1c540a482af0976015a03bc73b005e016e2fb913d02e100ee8ee828302e100be39d87fd003a00ec01780190056000402d807900ee003405b864d241a302203cc48108f6034c85640778022316c11a823b1ab61a0402e83b521d9017e029823880b7000401784ba8077000400e802f0076477462d82830972428430f403b803a46f4000918d005e253425b90a118b60d42017c019005600043fe868718b608d40fe823a803b00743fe801d007600bc02d8a8f0e65016e00e8019007600bc02d802b03720044037807703d6099c263405b8e121cda01dc01d0032))) (q (q (ReplayFast.packedGroup 6 0x5400d85ec80070ac41938013073612140a2863b00060282006c009226200540f0800d0a161bb2006c6cf00131e94003c015065500161938473002500060078001001200142f385f5002e19ac007800103a2001600780010e36308400480190bea001c00882590042007c00689af046e001408240198012003c0008c210e36008400b80050032008c2748145241a24aa011c023138e003c000871b184200640108017001202040a2837b1255008e010800901f6011a010c00d0462186a00fc02100120514259801e80432d6c315800f0002073c00fd1990011004e01b85590bb500160098005001a47a411b805d003e4374207401f85ea00340048013000a47a411b81e903da003c0008c210cc201f405f805480270024029804f001e0004610871b0032004c33e84eb0ead004e0e7862900250066008921305260afa009c68300560bd2007c0090022004c3238645001a01bc8d386790d06038400784ab06c6012c263400f801e004e0068009028a004c341801906ba0d5c13a801f004600842b480888047004c006801906ae007c004868306ba09d462d8088804300240068237002600641ab868300520bd200fc0090d0600342fa87a5135e08dc03e82f48033005c010801f001200343d28359135e43743138237000a138400c83628043003401087a506b226bc130831b046d008600b801f875e0de2009c0090cf217d400486510cba1a22004c009002e010425d8009801a004c2f98103003e0bd45ad91310ac6193c10388fb00121bbc1b181570e45007e00680390036007c2b29131020600cc17f81a722b604342bd401f802a0362009c00d002a006a007c00d06ba003c037880c801f44c424f84bb0075003600680130976012401d400d8092005c0118021001e00341b2400fa34a00b4010804d0026005c18d831304c2073c132801f0002085c013800f005d01360b280218092005c026801100420144322827f0f550146010865104c21dfc198404d8d06008a024c11100261a5c24f4013809a00b48d28103002610b4024404d8aca09aa023c04908421aca017c02f1616011a025d0ed0d6a14a424482a307c23a2c188400d801a0d7a007c00f2155012600b84cc808f023449b40438976008a019c1450065010624f8022807f048c3328669076500f68a08cc9044500ee00b80228057014c01540238076008c8138c710835008e01d803f20461b9c01680231dce00f47a082fb138e17bc27d81ff06b618043c581d70fd2407c93d856c807f00f401186a9026500f63d2841a8047008c092841a8047106c59e80228077408c2168e22805f0bcc0174015802a135400b8039002a00ec01e802d00d640c41a084210df205e4806403d807a18fc2b5403d828a2a4201dc017002a00e401d803d1fd6109c01d8039007a005c00a8fe501a217c43d28a3d074100f600b802d028a0e642308b250f12126c31f902520620bd430a85a3138e08741ce810e807700ec00b80150072051401e8fdd1ffe05441a280c0807b00ec00b80150072051401e8fdd036a2fc43bc403d805a00e417a80d1061e08f44c280ad0b7e170438486568077005c016803900d605141ce83a5074600ec1d784f1148e00bc01e87090c7e409439a81d50ed900ee000843a802b005c01d854b175600e40a28015007e000406f9031084e409201fc02d00d600fc08880b32272109c22d85e9100d005601d854b175600e40218017005a01a4020862100ca005406481bf05e20d2c3c04041828a0102021c02d00d6051401f8041894e126c2ac89f6807f18849218014807703445d5830f007326bc08191eb021203440524037942e14fc51140358eca0da2019c0010c9d00663318035002246443448671017e0064255803318420eca01ac6630d1200d48c84033a322198c3448033006b18ac0e64033802200643448671017e028a014c02100f9006602580c2801b0f3c0ff81650022003437780190be60984014825104fe308410d40298be61d141c488f704a6241200cc3d102ca06cc8c68018801b05941e881b3231a003400cc1ff054e027c187400d83fe059400686f102462a2c014400f85ee0baa006c3d102fa07fc0b2801903ee07d42e4800d001e092c0ba401983fe059415383d1036605f48c6802d002e02d401981fb001e05d44278561171a457c00c8392806707fc0b282a707a206cc0c0918d005a005c368860b0306441c14781ab0e1200641cf81a8803307fc016898d0032018470e8df904e22ffa018c23b0f4a02e2017ca630ab225fa009c0171bf2004c6f481030081007e0a2801f013d00ae0268482803b051402f809a8033160c031896f0b0a25d2009c01705c5002600486bf0d8a2032004c01900121a6c38485bd01d20b4400991c70039002600c8739005600bc00c8009019e0c3a015c02b01b233842ca402f805630fc66480d8805700240bf817d22621a6c0e1826f051200ac1b18317030a0314225402b805600bc004817d02fe0a2434d86c1052a2f140de80b8805f00240be817f04de0064187402b803a0066004817f02fa066c8988001028a0cb434d81c30c6e1cc4395810301ea078c1c283170b163a2c08b81dd054a14dc32a80c50032121413780a5234a0d6c043802e803344c401880cf006500260a2869b003200ac3958103001204fc2c5845c806715942ca403181b2) (ReplayFast.packedGroup 3 0x46b408840118006005406c84bf0011003e001803a8013005c004400d802a0032005c33b001626bc00783d28017003c00080310015003e0a2800100ea000400883290cc2004c54186df0032076c00740138d02004a00cc001002243ec1944011828a004400986110d022c246ad820b0cc202f43158267039e2e4431580010e36194412082cf1811004e000801c801f09840e7400d81b2000e00a80030b99002e00080248013005449540059ffe024c104815080070bd4004832d22620034007925d0a1617e41f390d5001600fc03d86fb0d821aa417a80b3002a166c4ad86ab075e066c1c780030009003e00680092262)) (q (ReplayFast.packedGroup 2 0x6003913100020da2001d25d0011000600180150eba001c898835f033e005c006801100020a6c007801d075e001200ec0070002000c00e803501ce2dcc383827b0831007619285de801f003414d8007007a003c0a284f30916019c0224011828a085400740078022001a00cc49f0085004e0018015001e) (ReplayFast.packedGroup 0 0x2e002c00c8001035e004a000c007002a000400d80030019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25872 : (runProg 6 (evenMask 217) (s25872,get4 s25872 0) p25872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h94 h100 h102 h108 h112 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25872 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R (R Z7521 u88 88) u94 94),(R u1 Z5 1)⟩,⟨Z971,(R Z5033 u76 76),Z971,Z971⟩,⟨(R Z1814 u100 100),(R Z5864 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2594,Z6755,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),(R Z4354 u112 112),Z7752,(R u65 Z227 65)⟩,⟨Z1141,Z5191,Z1141,Z1141⟩,⟨Z2028,Z6108,Z2028,Z2028⟩,⟨Z2885,(R Z6935 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z472,(R Z4754 u90 90),Z472,Z472⟩,⟨Z1341,Z5491,Z1341,Z1341⟩,⟨Z2155,Z6314,Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R Z7126 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4914 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1495 u94 94),(R Z5704 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2350,Z6536,Z2350,Z2350⟩,⟨Z3454,Z7292,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3974 u76 76),(R Z7548 u88 88),(R u1 Z37 1)⟩,⟨Z987,(R (R Z5052 u76 76) u112 112),Z987,Z987⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5970,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2707 49),(R Z6797 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4478 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1191,Z5236,Z1191,Z1191⟩,⟨Z2044,Z6148,Z2044,Z2044⟩,⟨(R u113 Z2955 113),(R Z6960 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4783,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1387,(R Z5516 u90 90),Z1387,Z1387⟩,⟨Z2187,(R Z6376 u88 88),Z2187,Z2187⟩,⟨Z3197,Z7178,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z762 15),(R Z4935 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1513,Z5740,Z1513,Z1513⟩,⟨(R (R Z2395 u102 102) u112 112),Z6580,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3545,(R Z7395 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4070 u76 76),(R Z7633 u94 94),(R u65 Z70 65)⟩,⟨Z1038,(R Z5104 u90 90),Z1038,Z1038⟩,⟨(R Z1922 u102 102),Z6028,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u22 Z2773 22),(R Z6837 u94 94),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z365,(R Z4609 u102 102),Z365,Z365⟩,⟨Z1259,(R Z5283 u102 102),Z1259,Z1259⟩,⟨Z2095,Z6194,Z2095,Z2095⟩,⟨Z3003,Z7007,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z657 79),Z4836,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1404,(R (R Z5556 u90 90) u102 102),Z1404,Z1404⟩,⟨(R u44 Z2248 44),Z6416,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3247 63),(R Z7208 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4974 u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1606,(R Z5797 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z6652,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3620,(R Z7442 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z4158,(R Z7701 u94 94),Z158⟩,⟨(R u22 Z1085 22),(R Z5160 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1939,Z6064,Z1939,Z1939⟩,⟨(R u127 Z2840 127),Z6899,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z4730,Z406,Z406⟩,⟨Z1295,(R Z5430 u90 90),Z1295,Z1295⟩,⟨(R u44 Z2139 44),(R Z6250 u94 94),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3068,(R (R Z7084 u88 88) u94 94),Z3068,Z3068⟩⟩,⟨⟨Z708,Z4882,Z708,Z708⟩,⟨(R Z1442 u90 90),(R Z5599 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2300,(R Z6496 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3272 63),(R Z7241 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z939,(R Z5006 u76 76),Z939,Z939⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5824 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6712,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3762,(R Z7503 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7527 u88 88),(R u65 Z21 65)⟩,⟨Z975,(R Z5039 u76 76),Z975,Z975⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5869 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2632 113),Z6763,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4366,(R Z7779 u116 116),(R u65 Z239 65)⟩,⟨Z1171,Z5214,Z1171,Z1171⟩,⟨Z2032,Z6118,Z2032,Z2032⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z6943 u116 116),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z484,(R Z4764 u112 112),Z484,Z484⟩,⟨Z1362,Z5497,Z1362,Z1362⟩,⟨Z2169,Z6344,Z2169,Z2169⟩,⟨(R u127 Z3154 127),Z7136,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4918 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1501,(R Z5718 u102 102),Z1501,Z1501⟩,⟨Z2357,Z6546,Z2357,Z2357⟩,⟨Z3488,(R (R Z7309 u88 88) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R Z7556 u88 88),(R u1 Z42 1)⟩,⟨Z996,(R Z5056 u76 76),Z996,Z996⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5980,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2732 113),(R Z6804 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4502,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1195 22),Z5245,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u36 Z2048 36),Z6166,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2965,(R Z6979 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z4805,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1392,(R (R Z5523 u90 90) u102 102),Z1392,Z1392⟩,⟨Z2229,(R Z6388 u88 88),Z2229,Z2229⟩,⟨Z3203,(R Z7188 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4957 u76 76) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u22 Z1517 22),Z5745,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6596,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3563,(R Z7404 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4100 u76 76),(R Z7642 u94 94),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),(R Z5114 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1927,Z6038,Z1927,Z1927⟩,⟨(R Z2800 u102 102),Z6846,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z380,Z4630,Z380,Z380⟩,⟨Z1277,Z5295,Z1277,Z1277⟩,⟨Z2110,Z6210,Z2110,Z2110⟩,⟨(R Z3015 u90 90),Z7036,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z671,Z4853,Z671,Z671⟩,⟨Z1408,(R Z5566 u90 90),Z1408,Z1408⟩,⟨(R u44 Z2252 44),(R Z6450 u94 94),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3256 127),(R Z7214 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z879,(R (R Z4978 u76 76) u90 90),Z879,Z879⟩,⟨Z1630,(R Z5805 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2530 113),Z6668,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3672,Z7454,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z173,Z4202,(R Z7710 u94 94),Z173⟩,⟨(R u22 Z1089 22),(R Z5168 u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1943,Z6076,Z1943,Z1943⟩,⟨(R u127 Z2849 127),Z6905,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4737 u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,Z5457,Z1299,Z1299⟩,⟨Z2143,Z6264,Z2143,Z2143⟩,⟨Z3086,(R Z7091 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z718 u94 94),Z4892,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5623 u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2326,(R Z6506 u94 94),Z2326,Z2326⟩,⟨Z3319,Z7248,Z3319,Z3319⟩⟩,⟨⟨Z949,(R Z5010 u76 76),Z949,Z949⟩,⟨(R (R Z1760 u100 100) u102 102),Z5835,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2547 49),(R Z6717 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3769,(R Z7508 u88 88),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R Z7532 u88 88),(R u65 Z26 65)⟩,⟨Z979,(R (R Z5043 u76 76) u112 112),Z979,Z979⟩,⟨(R u36 Z1824 36),Z5954,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2636 113),(R Z6768 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4418 u90 90),Z7796,(R u22 Z263 22)⟩,⟨(R Z1180 u88 88),Z5219,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2036 36),(R Z6126 u94 94),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),(R Z6949 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4770 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1367,(R Z5503 u112 112),Z1367,Z1367⟩,⟨Z2179,(R Z6354 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3166 127),Z7159,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4923 u76 76) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u22 Z1505 22),(R Z5728 u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2363,(R Z6558 u116 116),Z2363,Z2363⟩,⟨Z3498,(R Z7319 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4034 u112 112),(R (R Z7564 u88 88) u116 116),(R u65 Z62 65)⟩,⟨Z1010,Z5071,Z1010,Z1010⟩,⟨Z1873,Z5992,Z1873,Z1873⟩,⟨(R u113 Z2743 113),Z6819,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4522,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1201,Z5263,Z1201,Z1201⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6174,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2984,(R Z6984 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z621 15),Z4811,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1396,(R Z5535 u90 90),Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R Z6398 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3220,(R Z7199 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z787 79),(R Z4963 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5750,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6616,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3589,(R Z7410 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4114 u76 76),(R Z7688 u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1077 22),Z5137,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1931,(R Z6046 u88 88),Z1931,Z1931⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6866 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z392,(R Z4680 u112 112),Z392,Z392⟩,⟨(R Z1286 u90 90),Z5310,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2130,Z6230,Z2130,Z2130⟩,⟨(R u127 Z3049 127),(R Z7042 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z691,Z4858,Z691,Z691⟩,⟨Z1412,(R Z5571 u90 90),Z1412,Z1412⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6478,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3260 127),Z7226,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4988 u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5809 u102 102),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2534 113),Z6696,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3697,(R Z7486 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4314 u90 90),(R Z7728 u94 94),(R Z190 u100 100)⟩,⟨(R u22 Z1093 22),Z5178,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2001,(R Z6092 u116 116),Z2001,Z2001⟩,⟨Z2871,Z6913,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),(R Z4744 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1303,Z5461,Z1303,Z1303⟩,⟨(R u44 Z2147 44),Z6286,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7095,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4898 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1465,(R Z5647 u112 112),Z1465,Z1465⟩,⟨Z2339,(R Z6520 u94 94),Z2339,Z2339⟩,⟨Z3393,Z7258,Z3393,Z3393⟩⟩,⟨⟨Z960,(R (R Z5023 u76 76) u102 102),Z960,Z960⟩,⟨Z1765,(R Z5848 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6729,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3823,(R (R Z7512 u88 88) u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R (R Z7543 u88 88) u116 116),(R u65 Z31 65)⟩,⟨Z983,(R (R Z5047 u76 76) u112 112),Z983,Z983⟩,⟨(R u36 Z1828 36),Z5962,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2667 36),Z6791,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z294 u86 86),Z4458,(R Z7852 u116 116),(R Z294 u86 86)⟩,⟨(R u22 Z1185 22),(R Z5223 u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2040,Z6136,Z2040,Z2040⟩,⟨(R u113 Z2946 113),(R Z6955 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4778,Z512,Z512⟩,⟨Z1375,Z5508,Z1375,Z1375⟩,⟨(R Z2183 u108 108),(R Z6362 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3190,Z7173,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z757 79),(R Z4930 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u22 Z1509 22),(R Z5734 u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2380,Z6566,Z2380,Z2380⟩,⟨Z3527,(R Z7346 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R Z7586 u94 94),(R u65 Z66 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5095,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1913,Z6014,Z1913,Z1913⟩,⟨(R u22 Z2762 22),(R Z6829 u94 94),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z343 79),Z4542,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1236,Z5267,Z1236,Z1236⟩,⟨(R (R Z2081 u100 100) u112 112),Z6186,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2992,(R Z6990 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),(R Z4818 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1400,(R Z5541 u90 90),Z1400,Z1400⟩,⟨(R u44 Z2243 44),(R Z6406 u94 94),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3227 u94 94) u128 128),(R (R Z7204 u88 88) u94 94),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4968 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5792 u102 102) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z6640,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3616,(R Z7434 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R (R Z7694 u94 94) u116 116),(R u65 Z128 65)⟩,⟨(R u22 Z1081 22),(R Z5144 u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1935,Z6056,Z1935,Z1935⟩,⟨(R u63 Z2815 63),(R Z6887 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4710 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1291,(R Z5420 u90 90),Z1291,Z1291⟩,⟨Z2135,Z6242,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7054 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z697,(R Z4874 u102 102),Z697,Z697⟩,⟨Z1427,(R (R Z5581 u90 90) u112 112),Z1427,Z1427⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6488,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3267 63),Z7237,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z922,(R Z5001 u76 76),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5813 u102 102) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6704 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3758,(R (R Z7498 u88 88) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4334 u102 102),Z7734,(R u1 Z201 1)⟩,⟨(R u22 Z1100 22),Z5186,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2009,Z6100,Z2009,Z2009⟩,⟨Z2880,(R Z6921 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z452 65),(R Z4749 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1307,(R Z5478 u102 102),Z1307,Z1307⟩,⟨(R u44 Z2151 44),Z6302,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7117,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4902,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1491,Z5661,Z1491,Z1491⟩,⟨Z2345,(R Z6528 u94 94),Z2345,Z2345⟩,⟨Z3417,Z7276,Z3417,Z3417⟩⟩,⟨⟨Z966,(R (R Z5027 u76 76) u102 102),Z966,Z966⟩,⟨Z1783,(R Z5857 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2575 113),(R Z6750 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3832,(R (R Z7516 u88 88) u94 94),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7522 u88 88),(R u1 Z18 1)⟩,⟨Z972,(R Z5034 u76 76),Z972,Z972⟩,⟨(R Z1815 u100 100),(R Z5865 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),Z6757,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4356 u112 112),Z7755,(R u65 Z232 65)⟩,⟨Z1153,(R Z5208 u90 90),Z1153,Z1153⟩,⟨Z2029,Z6110,Z2029,Z2029⟩,⟨Z2888,Z6936,Z2888,Z2888⟩⟩,⟨⟨Z475,Z4757,Z475,Z475⟩,⟨Z1343,Z5492,Z1343,Z1343⟩,⟨Z2156,Z6316,Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R Z7127 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4915 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1496 u94 94),Z5706,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2351,Z6538,Z2351,Z2351⟩,⟨Z3456,(R Z7296 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3982,(R (R Z7549 u88 88) u116 116),(R u1 Z38 1)⟩,⟨Z988,(R (R Z5053 u76 76) u112 112),Z988,Z988⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5974 u88 88),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2719 49),(R Z6799 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4482,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1192,(R Z5238 u102 102),Z1192,Z1192⟩,⟨Z2045,Z6156,Z2045,Z2045⟩,⟨(R u113 Z2956 113),Z6969,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4799 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1388,(R Z5518 u90 90),Z1388,Z1388⟩,⟨(R Z2188 u108 108),(R Z6378 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3199,Z7181,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z763 15),(R Z4936 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u22 Z1514 22),Z5741,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6588,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3553,(R Z7399 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4074 u76 76),(R Z7636 u94 94),(R u65 Z71 65)⟩,⟨Z1063,(R Z5108 u90 90),Z1063,Z1063⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨Z2774,Z6839,Z2774,Z2774⟩⟩,⟨⟨Z375,(R Z4611 u102 102),Z375,Z375⟩,⟨Z1260,Z5289,Z1260,Z1260⟩,⟨Z2096,Z6196,Z2096,Z2096⟩,⟨Z3005,(R Z7019 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z658 79),Z4848,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1405,(R (R Z5558 u90 90) u102 102),Z1405,Z1405⟩,⟨(R u44 Z2249 44),(R Z6438 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3253 127),(R Z7211 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1617,(R (R Z5798 u102 102) u112 112),Z1617,Z1617⟩,⟨(R u113 Z2527 113),Z6660,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3632,(R Z7443 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4186,(R (R Z7702 u94 94) u116 116),(R u36 Z159 36)⟩,⟨(R u22 Z1086 22),(R (R Z5161 u102 102) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1940,Z6066,Z1940,Z1940⟩,⟨(R u127 Z2841 127),Z6901,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4733 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,Z5453,Z1296,Z1296⟩,⟨(R u44 Z2140 44),Z6254,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,(R Z7085 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z710,Z4886,Z710,Z710⟩,⟨(R (R Z1443 u76 76) u90 90),Z5601,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2303,(R Z6500 u94 94),Z2303,Z2303⟩,⟨(R u63 Z3273 63),(R (R Z7245 u94 94) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z940,(R Z5007 u76 76),Z940,Z940⟩,⟨(R u36 Z1723 36),Z5826,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2544 49),Z6713,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3763,(R Z7504 u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R Z7528 u88 88) u116 116),(R u65 Z22 65)⟩,⟨Z976,(R Z5040 u76 76),Z976,Z976⟩,⟨(R u36 Z1821 36),(R Z5870 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2633 113),(R Z6765 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,(R Z4374 u90 90),Z7780,Z247⟩,⟨(R Z1176 u88 88),Z5215,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2033,Z6120,Z2033,Z2033⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z6944,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z492,Z4766,Z492,Z492⟩,⟨Z1363,(R Z5499 u112 112),Z1363,Z1363⟩,⟨Z2170,Z6346,Z2170,Z2170⟩,⟨(R u127 Z3163 127),Z7143,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4919 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u22 Z1502 22),(R (R Z5721 u102 102) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2358,Z6548,Z2358,Z2358⟩,⟨Z3493,(R Z7310 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R (R Z7561 u88 88) u116 116),(R u1 Z43 1)⟩,⟨Z998,Z5058,Z998,Z998⟩,⟨(R u36 Z1837 36),Z5982,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2733 113),(R Z6805 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4506,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1196 22),(R Z5259 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u36 Z2049 36),Z6168,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2972,Z6980,Z2972,Z2972⟩⟩,⟨⟨(R u44 Z580 44),Z4807,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1393,(R Z5525 u90 90),Z1393,Z1393⟩,⟨Z2230,(R (R Z6390 u88 88) u116 116),Z2230,Z2230⟩,⟨Z3208,(R Z7191 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z767 15),(R Z4959 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u22 Z1518 22),(R Z5747 u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3566,(R Z7407 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4108 u76 76) u112 112),Z7643,(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),Z5120,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1928,Z6040,Z1928,Z1928⟩,⟨(R Z2801 u86 86),Z6849,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z383,(R Z4634 u112 112),Z383,Z383⟩,⟨(R Z1282 u90 90),(R Z5299 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2112,(R Z6222 u116 116),Z2112,Z2112⟩,⟨(R Z3016 u90 90),(R Z7039 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z688,(R Z4855 u112 112),Z688,Z688⟩,⟨Z1409,(R Z5567 u90 90),Z1409,Z1409⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6452 u94 94),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3257 127),Z7215,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z888,(R Z4980 u76 76),Z888,Z888⟩,⟨Z1631,(R Z5806 u102 102),Z1631,Z1631⟩,⟨(R u113 Z2531 113),Z6672,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3680,Z7459,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z179,Z4206,(R (R Z7715 u94 94) u116 116),Z179⟩,⟨(R u22 Z1090 22),Z5169,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1944,Z6078,Z1944,Z1944⟩,⟨(R u127 Z2850 127),(R Z6906 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4740 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1300,Z5458,Z1300,Z1300⟩,⟨Z2144,Z6272,Z2144,Z2144⟩,⟨(R u44 Z3087 44),(R (R Z7092 u88 88) u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z719,(R Z4894 u112 112),Z719,Z719⟩,⟨Z1447,(R Z5628 u112 112),Z1447,Z1447⟩,⟨Z2328,(R Z6510 u94 94),Z2328,Z2328⟩,⟨Z3320,Z7250,Z3320,Z3320⟩⟩,⟨⟨Z950,(R Z5011 u76 76),Z950,Z950⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5839 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2548 49),Z6719,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3773,(R (R Z7509 u88 88) u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R (R Z7536 u88 88) u116 116),(R u65 Z28 65)⟩,⟨Z980,(R Z5044 u76 76),Z980,Z980⟩,⟨(R u36 Z1825 36),Z5956,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2645 u116 116),(R Z6776 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u22 Z267 22),Z4426,Z7801,(R u22 Z267 22)⟩,⟨Z1181,Z5220,Z1181,Z1181⟩,⟨(R u36 Z2037 36),(R Z6128 u94 94),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2932 49),(R Z6950 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4773,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1369,(R Z5504 u112 112),Z1369,Z1369⟩,⟨Z2180,(R Z6356 u88 88),Z2180,Z2180⟩,⟨Z3175,Z7162,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z753 79),(R Z4924 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1506,Z5729,Z1506,Z1506⟩,⟨Z2364,(R Z6560 u116 116),Z2364,Z2364⟩,⟨Z3500,(R Z7332 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R (R Z7565 u88 88) u116 116),(R u65 Z63 65)⟩,⟨(R Z1017 u88 88),Z5072,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1879,Z5994,Z1879,Z1879⟩,⟨(R u113 Z2744 113),Z6820,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4534,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1202,(R Z5264 u112 112),Z1202,Z1202⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6176,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2986,(R Z6985 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z622 15),Z4812,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1397,(R (R Z5538 u90 90) u112 112),Z1397,Z1397⟩,⟨(R Z2238 u108 108),(R Z6400 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3224 u128 128),Z7200,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4964 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5751,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3591,(R Z7412 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4116 u76 76),(R Z7689 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1078 22),(R Z5139 u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1932,(R Z6048 u88 88),Z1932,Z1932⟩,⟨(R (R Z2805 u86 86) u102 102),Z6867,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z394,Z4682,Z394,Z394⟩,⟨Z1287,Z5311,Z1287,Z1287⟩,⟨Z2131,Z6232,Z2131,Z2131⟩,⟨(R u127 Z3050 127),Z7046,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z692,(R Z4868 u102 102),Z692,Z692⟩,⟨Z1413,(R (R Z5573 u90 90) u112 112),Z1413,Z1413⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6480,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3261 127),(R Z7227 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4989 u76 76),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5810 u102 102),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2535 113),Z6700,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3704,(R Z7489 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4318,(R (R Z7730 u94 94) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1094 22),(R Z5179 u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2002,Z6094,Z2002,Z2002⟩,⟨Z2872,(R Z6914 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z447 65),(R Z4746 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,Z5462,Z1304,Z1304⟩,⟨(R u44 Z2148 44),Z6290,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7096 u94 94),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4899 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1469,Z5650,Z1469,Z1469⟩,⟨Z2340,(R (R Z6522 u94 94) u116 116),Z2340,Z2340⟩,⟨Z3395,Z7263,Z3395,Z3395⟩⟩,⟨⟨Z961,(R (R Z5024 u76 76) u102 102),Z961,Z961⟩,⟨(R u36 Z1770 36),(R Z5849 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2572 113),Z6731,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3829,(R (R Z7513 u88 88) u94 94),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7544 u88 88),(R u65 Z32 65)⟩,⟨Z984,(R Z5049 u76 76),Z984,Z984⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5964,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2669,(R Z6794 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R Z295 u102 102),Z4462,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1186 22),(R Z5224 u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u36 Z2041 36),Z6140,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2947 113),(R (R Z6956 u88 88) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4780 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1376,(R Z5510 u90 90),Z1376,Z1376⟩,⟨(R Z2184 u108 108),(R Z6364 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3194,(R Z7174 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z758,(R Z4931 u76 76),Z758,Z758⟩,⟨Z1510,Z5735,Z1510,Z1510⟩,⟨Z2381,Z6568,Z2381,Z2381⟩,⟨Z3531,(R Z7351 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R Z7587 u94 94),(R u65 Z67 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5098 u112 112),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z1918 u102 102),Z6016,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2767,(R Z6832 u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z4544,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1238,(R Z5277 u102 102),Z1238,Z1238⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6188,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2994,(R Z6991 u94 94),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z647 79),(R Z4819 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1401,(R (R Z5552 u90 90) u102 102),Z1401,Z1401⟩,⟨(R u44 Z2245 44),(R Z6408 u94 94),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3229 u94 94) u128 128),(R Z7205 u88 88),(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5793 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6642 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3617,(R Z7435 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4134 u90 90),(R Z7695 u94 94),(R u65 Z129 65)⟩,⟨(R u22 Z1082 22),Z5145,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1936,(R Z6058 u94 94),Z1936,Z1936⟩,⟨(R u63 Z2826 63),(R Z6890 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4716 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1292,(R Z5424 u90 90),Z1292,Z1292⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R Z7057 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z702,(R Z4879 u112 112),Z702,Z702⟩,⟨Z1429,(R (R Z5582 u90 90) u112 112),Z1429,Z1429⟩,⟨(R u44 Z2261 44),Z6490,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3268 63),(R Z7238 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z925,(R (R Z5003 u76 76) u102 102),Z925,Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5814 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6706 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3759,(R Z7500 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4338,(R Z7738 u116 116),(R u65 Z221 65)⟩,⟨(R u22 Z1101 22),(R Z5187 u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2024,Z6102,Z2024,Z2024⟩,⟨Z2882,(R Z6929 u116 116),Z2882,Z2882⟩⟩,⟨⟨Z455,(R Z4750 u76 76),Z455,Z455⟩,⟨Z1308,(R Z5479 u102 102),Z1308,Z1308⟩,⟨(R u44 Z2152 44),(R Z6306 u94 94),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3124,(R Z7118 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),Z4903,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1492,Z5662,Z1492,Z1492⟩,⟨Z2347,(R Z6530 u94 94),Z2347,Z2347⟩,⟨Z3418,Z7288,Z3418,Z3418⟩⟩,⟨⟨Z967,(R (R Z5028 u76 76) u102 102),Z967,Z967⟩,⟨Z1808,(R Z5858 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2576 113),Z6752,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3842,(R (R Z7518 u88 88) u94 94),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7523 u88 88),(R u65 Z19 65)⟩,⟨Z973,(R Z5035 u76 76),Z973,Z973⟩,⟨Z1817,Z5867,Z1817,Z1817⟩,⟨(R u49 Z2598 49),(R Z6761 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4362,Z7758,(R u65 Z237 65)⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨Z2030,(R Z6114 u88 88),Z2030,Z2030⟩,⟨(R (R Z2906 u116 116) u128 128),Z6937,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z478,Z4760,Z478,Z478⟩,⟨Z1355,(R Z5495 u112 112),Z1355,Z1355⟩,⟨Z2167,Z6320,Z2167,Z2167⟩,⟨(R u127 Z3152 127),Z7131,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4916 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1497 u94 94),Z5707,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2352,Z6540,Z2352,Z2352⟩,⟨Z3458,(R Z7307 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3994 u90 90),(R Z7550 u88 88),(R u1 Z40 1)⟩,⟨Z989,(R Z5054 u76 76),Z989,Z989⟩,⟨(R u36 Z1834 36),(R Z5976 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2727 113),(R Z6802 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z300,Z4494,Z300,Z300⟩,⟨(R u22 Z1193 22),Z5240,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2046,(R Z6160 u116 116),Z2046,Z2046⟩,⟨(R u113 Z2958 113),(R Z6971 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4802,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,(R Z5519 u90 90),Z1389,Z1389⟩,⟨Z2189,(R Z6380 u88 88),Z2189,Z2189⟩,⟨Z3200,(R Z7185 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4952 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u22 Z1515 22),(R Z5743 u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6590 u116 116),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3555,(R (R Z7400 u88 88) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,(R Z4078 u76 76),(R (R Z7640 u94 94) u116 116),Z88⟩,⟨Z1064,(R Z5110 u90 90),Z1064,Z1064⟩,⟨Z1925,Z6032,Z1925,Z1925⟩,⟨Z2781,Z6841,Z2781,Z2781⟩⟩,⟨⟨Z377,(R Z4617 u102 102),Z377,Z377⟩,⟨Z1273,Z5292,Z1273,Z1273⟩,⟨Z2107,Z6198,Z2107,Z2107⟩,⟨Z3008,Z7020,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z659 79),(R Z4850 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1406,(R (R Z5562 u90 90) u112 112),Z1406,Z1406⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6440 u116 116),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3254 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z864,(R (R Z4976 u76 76) u90 90),Z864,Z864⟩,⟨Z1627,(R Z5802 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2528 113),(R Z6662 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3639,Z7446,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4194,(R Z7703 u94 94),(R u36 Z160 36)⟩,⟨(R u22 Z1087 22),(R Z5163 u102 102),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1941,Z6068,Z1941,Z1941⟩,⟨(R u127 Z2846 127),Z6902,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4734 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1297,(R Z5455 u102 102),Z1297,Z1297⟩,⟨Z2141,Z6256,Z2141,Z2141⟩,⟨Z3075,(R Z7087 u88 88),Z3075,Z3075⟩⟩,⟨⟨Z712,Z4887,Z712,Z712⟩,⟨(R (R Z1444 u76 76) u90 90),Z5605,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2304,(R Z6502 u94 94),Z2304,Z2304⟩,⟨(R u63 Z3274 63),(R Z7246 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z941,(R (R Z5008 u76 76) u112 112),Z941,Z941⟩,⟨Z1737,(R Z5832 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2545 49),Z6714,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3765,(R Z7505 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7529 u88 88),(R u65 Z24 65)⟩,⟨Z977,(R Z5041 u76 76),Z977,Z977⟩,⟨(R u36 Z1822 36),(R Z5871 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2634 113),Z6766,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4378 u90 90),Z7785,(R u22 Z261 22)⟩,⟨(R Z1177 u88 88),Z5217,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2034,Z6122,Z2034,Z2034⟩,⟨Z2912,(R Z6947 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z503,Z4767,Z503,Z503⟩,⟨Z1364,Z5500,Z1364,Z1364⟩,⟨Z2171,Z6348,Z2171,Z2171⟩,⟨(R u127 Z3164 127),(R Z7155 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4920 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1503,(R Z5722 u102 102),Z1503,Z1503⟩,⟨Z2361,Z6554,Z2361,Z2361⟩,⟨Z3495,(R Z7313 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R Z7562 u88 88),(R u1 Z44 1)⟩,⟨Z999,Z5062,Z999,Z999⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5986 u94 94),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2738 113),Z6811,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4510,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1197 22),Z5260,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2050,Z6170,Z2050,Z2050⟩,⟨Z2977,(R Z6982 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u44 Z581 44),(R Z4809 u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1394,(R Z5531 u90 90),Z1394,Z1394⟩,⟨Z2235,(R Z6394 u88 88),Z2235,Z2235⟩,⟨Z3209,Z7192,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z768 15),(R Z4960 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1519,(R Z5748 u112 112),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6604,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3572,(R (R Z7408 u88 88) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4110 u76 76),(R Z7649 u116 116),(R u65 Z115 65)⟩,⟨(R Z1074 u86 86),Z5127,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1929,Z6042,Z1929,Z1929⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6853 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z386,Z4638,Z386,Z386⟩,⟨(R Z1283 u90 90),(R Z5307 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2113,(R Z6224 u116 116),Z2113,Z2113⟩,⟨(R u63 Z3037 63),Z7040,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z689,Z4856,Z689,Z689⟩,⟨Z1410,(R (R Z5568 u90 90) u112 112),Z1410,Z1410⟩,⟨(R u44 Z2254 44),Z6454,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3258 127),(R Z7216 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z906,(R (R Z4982 u76 76) u102 102),Z906,Z906⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5807 u102 102) u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2532 113),(R Z6690 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3682,(R Z7471 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4242,(R Z7716 u94 94),(R Z188 u76 76)⟩,⟨(R u22 Z1091 22),Z5173,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z1948,Z6080,Z1948,Z1948⟩,⟨(R u127 Z2852 127),Z6907,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4742 u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1301,Z5459,Z1301,Z1301⟩,⟨Z2145,Z6280,Z2145,Z2145⟩,⟨(R u44 Z3091 44),(R Z7093 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z720 u94 94),Z4895,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1452,Z5629,Z1452,Z1452⟩,⟨Z2329,(R Z6512 u94 94),Z2329,Z2329⟩,⟨Z3325,(R Z7254 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z951,(R (R Z5021 u76 76) u102 102),Z951,Z951⟩,⟨(R Z1762 u100 100),Z5841,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2549 49),(R Z6720 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3794,(R Z7510 u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R Z7539 u88 88),(R u65 Z29 65)⟩,⟨Z981,(R Z5045 u76 76),Z981,Z981⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5958,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u36 Z2664 36),(R Z6779 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z275,Z4438,(R Z7830 u116 116),Z275⟩,⟨(R u22 Z1183 22),Z5221,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2038,Z6130,Z2038,Z2038⟩,⟨(R u113 Z2940 113),(R Z6951 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4775 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1370,(R Z5505 u112 112),Z1370,Z1370⟩,⟨Z2181,(R (R Z6358 u88 88) u94 94),Z2181,Z2181⟩,⟨Z3177,Z7169,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z754 79),(R Z4926 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1507,Z5730,Z1507,Z1507⟩,⟨Z2365,Z6562,Z2365,Z2365⟩,⟨Z3505,(R Z7340 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R Z7567 u94 94),(R u65 Z64 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5088 u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1880,Z5996,Z1880,Z1880⟩,⟨(R u113 Z2745 113),(R Z6826 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4538 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1207,Z5265,Z1207,Z1207⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6178 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2989,(R Z6986 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z634 15),(R Z4815 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1398,(R Z5539 u90 90),Z1398,Z1398⟩,⟨(R Z2240 u108 108),Z6402,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z7202 u88 88),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5752,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,Z6624,Z2478,Z2478⟩,⟨Z3613,(R Z7423 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4118 u76 76),(R Z7690 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1079 22),Z5141,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1933,Z6052,Z1933,Z1933⟩,⟨Z2806,(R Z6882 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z397,Z4698,Z397,Z397⟩,⟨Z1289,(R Z5418 u90 90),Z1289,Z1289⟩,⟨Z2133,Z6234,Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R Z7050 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z695,(R (R Z4872 u102 102) u112 112),Z695,Z695⟩,⟨Z1414,(R (R Z5577 u90 90) u112 112),Z1414,Z1414⟩,⟨(R u44 Z2258 44),(R Z6482 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7235 u116 116),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4991 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5811 u102 102) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6701 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3735,(R (R Z7490 u88 88) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4322,(R (R Z7731 u94 94) u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1095 22),(R Z5183 u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2004,Z6096,Z2004,Z2004⟩,⟨Z2875,Z6915,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4747 u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1305,Z5463,Z1305,Z1305⟩,⟨(R u44 Z2149 44),Z6292,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7106,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4900 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1471,Z5656,Z1471,Z1471⟩,⟨Z2342,(R (R Z6524 u94 94) u116 116),Z2342,Z2342⟩,⟨Z3397,Z7270,Z3397,Z3397⟩⟩,⟨⟨Z964,(R (R (R Z5025 u76 76) u102 102) u112 112),Z964,Z964⟩,⟨(R u36 Z1771 36),(R Z5853 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2573 113),Z6748,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3830,(R (R Z7514 u88 88) u94 94),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7545 u88 88),(R u65 Z34 65)⟩,⟨Z985,(R Z5050 u76 76),Z985,Z985⟩,⟨(R u36 Z1830 36),Z5966,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2700,(R (R Z6795 u88 88) u94 94),Z2700,Z2700⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4466,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1187,(R (R Z5231 u90 90) u112 112),Z1187,Z1187⟩,⟨(R u36 Z2042 36),Z6142,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2952 113),(R Z6957 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4781,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1377,(R Z5514 u90 90),Z1377,Z1377⟩,⟨(R Z2185 u108 108),(R Z6368 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3195,Z7176,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4933 u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u22 Z1511 22),Z5736,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2384,Z6572,Z2384,Z2384⟩,⟨Z3536,(R Z7359 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4062 u76 76),Z7603,(R u65 Z68 65)⟩,⟨Z1023,Z5100,Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z6018 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u22 Z2768 22),(R Z6835 u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z346 79),Z4550,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1239,(R (R Z5281 u102 102) u112 112),Z1239,Z1239⟩,⟨Z2083,(R Z6190 u94 94),Z2083,Z2083⟩,⟨Z2997,Z6994,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4822 u90 90) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1402,(R (R Z5554 u90 90) u102 102),Z1402,Z1402⟩,⟨(R u44 Z2246 44),Z6410,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3234 63),(R Z7206 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4972 u76 76) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5794 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6644 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R Z7437 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R Z7696 u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z1083 22),Z5147,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1937,(R Z6060 u94 94),Z1937,Z1937⟩,⟨(R u127 Z2834 127),Z6894,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4718 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1293,(R (R Z5427 u90 90) u112 112),Z1293,Z1293⟩,⟨(R u44 Z2137 44),Z6246,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),(R Z7082 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z704,Z4880,Z704,Z704⟩,⟨Z1438,(R (R Z5583 u90 90) u112 112),Z1438,Z1438⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6492,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3270 63),(R Z7239 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z926,(R Z5004 u76 76),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5815 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6708 u116 116),Z2541,Z2541⟩,⟨Z3760,(R (R Z7501 u88 88) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4346,Z7739,(R u65 Z225 65)⟩,⟨Z1129,(R Z5189 u112 112),Z1129,Z1129⟩,⟨Z2025,Z6104,Z2025,Z2025⟩,⟨Z2883,Z6930,Z2883,Z2883⟩⟩,⟨⟨Z459,Z4751,Z459,Z459⟩,⟨Z1310,Z5486,Z1310,Z1310⟩,⟨Z2153,Z6310,Z2153,Z2153⟩,⟨(R u63 Z3127 63),(R Z7120 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4910 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1493,(R Z5679 u102 102),Z1493,Z1493⟩,⟨Z2348,(R Z6532 u94 94),Z2348,Z2348⟩,⟨Z3451,(R Z7290 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z969,(R Z5030 u76 76),Z969,Z969⟩,⟨(R Z1812 u100 100),(R Z5859 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2577 113),(R Z6753 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3847,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7524 u88 88),(R u65 Z20 65)⟩,⟨Z974,(R (R Z5038 u76 76) u112 112),Z974,Z974⟩,⟨(R u36 Z1819 36),Z5868,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2610 49),Z6762,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4364,Z7765,(R u65 Z238 65)⟩,⟨Z1168,(R Z5213 u102 102),Z1168,Z1168⟩,⟨(R u36 Z2031 36),(R Z6116 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6939,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z483,Z4763,Z483,Z483⟩,⟨Z1356,Z5496,Z1356,Z1356⟩,⟨Z2168,(R Z6340 u116 116),Z2168,Z2168⟩,⟨(R u127 Z3153 127),Z7133,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4917 u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1499,(R Z5717 u102 102),Z1499,Z1499⟩,⟨Z2356,Z6544,Z2356,Z2356⟩,⟨Z3465,(R Z7308 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R Z7551 u88 88),(R u1 Z41 1)⟩,⟨Z990,(R Z5055 u76 76),Z990,Z990⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5978,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2731 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4498 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1194 22),(R Z5243 u112 112),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u36 Z2047 36),Z6164,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2961,Z6972,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),(R Z4804 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,(R Z5521 u90 90),Z1390,Z1390⟩,⟨(R u44 Z2191 44),(R Z6386 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3201,Z7186,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z765 15),(R Z4955 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1516,Z5744,Z1516,Z1516⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6592 u116 116),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3560,(R Z7401 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4098 u76 76),(R Z7641 u94 94),(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),(R Z5112 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1926,Z6036,Z1926,Z1926⟩,⟨Z2790,(R Z6845 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z378,(R Z4620 u102 102),Z378,Z378⟩,⟨Z1274,(R Z5294 u112 112),Z1274,Z1274⟩,⟨Z2108,Z6200,Z2108,Z2108⟩,⟨(R Z3013 u90 90),(R Z7034 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4851,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1407,(R Z5563 u90 90),Z1407,Z1407⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6448,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3255 127),(R Z7213 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4977 u76 76) u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1629,(R (R Z5803 u102 102) u112 112),Z1629,Z1629⟩,⟨(R u113 Z2529 113),(R Z6664 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3641,Z7451,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4198 u90 90),(R Z7708 u94 94),(R u36 Z161 36)⟩,⟨(R u22 Z1088 22),(R Z5164 u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1942,Z6072,Z1942,Z1942⟩,⟨(R u127 Z2847 127),(R Z6903 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4736 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1298,Z5456,Z1298,Z1298⟩,⟨Z2142,Z6260,Z2142,Z2142⟩,⟨(R u44 Z3085 44),(R Z7088 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z715,Z4891,Z715,Z715⟩,⟨(R Z1445 u76 76),Z5606,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2319,(R Z6504 u94 94),Z2319,Z2319⟩,⟨Z3317,(R Z7247 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z948,(R Z5009 u76 76),Z948,Z948⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5833 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2546 49),Z6716,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3767,(R Z7506 u88 88),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7530 u88 88),(R u65 Z25 65)⟩,⟨Z978,(R Z5042 u76 76),Z978,Z978⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5872,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2635 113),Z6767,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,(R Z4410 u90 90),(R Z7794 u116 116),Z262⟩,⟨(R Z1179 u88 88),(R Z5218 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2035 36),Z6124,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2920 49),(R (R Z6948 u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4769,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1366,Z5502,Z1366,Z1366⟩,⟨Z2172,(R Z6350 u88 88),Z2172,Z2172⟩,⟨(R u127 Z3165 127),Z7156,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4922 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1504,(R Z5723 u102 102),Z1504,Z1504⟩,⟨Z2362,Z6556,Z2362,Z2362⟩,⟨Z3496,(R (R Z7317 u88 88) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R Z7563 u88 88),(R u1 Z45 1)⟩,⟨Z1004,Z5070,Z1004,Z1004⟩,⟨Z1871,(R Z5988 u94 94),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z6818 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4518 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1198 22),Z5261,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2066,Z6172,Z2066,Z2066⟩,⟨Z2978,(R Z6983 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z618,Z4810,Z618,Z618⟩,⟨Z1395,(R (R Z5533 u90 90) u102 102),Z1395,Z1395⟩,⟨(R Z2236 u108 108),(R Z6396 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,Z7195,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4962 u76 76) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u22 Z1520 22),(R Z5749 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6608,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3575,(R Z7409 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u76 76),(R Z7685 u116 116),(R u65 Z116 65)⟩,⟨Z1075,(R Z5134 u112 112),Z1075,Z1075⟩,⟨Z1930,Z6044,Z1930,Z1930⟩,⟨(R (R Z2803 u86 86) u102 102),Z6854,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z390,Z4646,Z390,Z390⟩,⟨(R Z1285 u90 90),(R Z5308 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2115,Z6228,Z2115,Z2115⟩,⟨(R u127 Z3045 127),Z7041,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z690,Z4857,Z690,Z690⟩,⟨Z1411,(R Z5569 u90 90),Z1411,Z1411⟩,⟨(R u44 Z2255 44),Z6460,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3259 127),Z7220,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4984 u76 76),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5808 u102 102),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2533 113),(R Z6692 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3686,Z7472,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4250,(R (R Z7727 u94 94) u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1092 22),Z5175,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z1978,(R Z6090 u116 116),Z1978,Z1978⟩,⟨Z2855,Z6910,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),(R Z4743 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1302,(R Z5460 u112 112),Z1302,Z1302⟩,⟨Z2146,(R Z6282 u116 116),Z2146,Z2146⟩,⟨Z3101,(R Z7094 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z721 u94 94),Z4897,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1464,Z5636,Z1464,Z1464⟩,⟨Z2338,(R Z6518 u94 94),Z2338,Z2338⟩,⟨Z3392,Z7255,Z3392,Z3392⟩⟩,⟨⟨Z952,(R (R Z5022 u76 76) u102 102),Z952,Z952⟩,⟨(R Z1763 u102 102),(R Z5847 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2550 49),Z6724,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3813,(R Z7511 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R Z7542 u88 88),(R u65 Z30 65)⟩,⟨Z982,(R Z5046 u76 76),Z982,Z982⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5960,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2666 36),(R Z6782 u94 94),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z284,(R Z4454 u112 112),Z7839,Z284⟩,⟨(R u22 Z1184 22),(R Z5222 u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2039,Z6132,Z2039,Z2039⟩,⟨(R u113 Z2943 113),(R Z6952 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4776,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1371,Z5506,Z1371,Z1371⟩,⟨Z2182,(R (R Z6360 u88 88) u94 94),Z2182,Z2182⟩,⟨Z3184,(R Z7170 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4928 u76 76) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u22 Z1508 22),Z5732,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2368,Z6564,Z2368,Z2368⟩,⟨Z3510,(R Z7343 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,Z7577,(R u65 Z65 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5091,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨Z2753,Z6827,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),(R Z4540 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R (R Z2080 u102 102) u112 112),Z6184,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2990,(R (R Z6989 u94 94) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4817 u90 90) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1399,(R Z5540 u90 90),Z1399,Z1399⟩,⟨Z2241,Z6404,Z2241,Z2241⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z7203 u88 88),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4966 u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6638,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3615,(R Z7431 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R Z7693 u94 94),(R u65 Z127 65)⟩,⟨(R u22 Z1080 22),Z5143,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1934,Z6054,Z1934,Z1934⟩,⟨(R u63 Z2814 63),Z6884,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4706,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1290,(R Z5419 u90 90),Z1290,Z1290⟩,⟨Z2134,(R Z6238 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z7052,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z696,(R Z4873 u102 102),Z696,Z696⟩,⟨Z1425,(R Z5580 u90 90),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6484 u116 116),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3265 63),Z7236,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z917,(R Z5000 u76 76),Z917,Z917⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5812 u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6703 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3756,(R Z7494 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4326,(R Z7732 u94 94),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1096 22),Z5185,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2006,Z6098,Z2006,Z2006⟩,⟨Z2878,(R Z6918 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z450 65),(R Z4748 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1306,(R (R Z5477 u102 102) u112 112),Z1306,Z1306⟩,⟨(R u44 Z2150 44),(R Z6294 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z7107 u94 94),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4901,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1490,(R Z5659 u112 112),Z1490,Z1490⟩,⟨Z2344,(R Z6526 u94 94),Z2344,Z2344⟩,⟨Z3399,(R Z7275 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z965,(R (R Z5026 u76 76) u102 102),Z965,Z965⟩,⟨(R u36 Z1772 36),Z5855,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2574 113),Z6749,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3831,(R (R Z7515 u88 88) u94 94),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3915,(R Z7546 u88 88),(R u1 Z36 1)⟩,⟨Z986,(R (R Z5051 u76 76) u112 112),Z986,Z986⟩,⟨(R u36 Z1831 36),Z5968,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2706 49),(R Z6796 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4470,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1190,(R Z5232 u90 90),Z1190,Z1190⟩,⟨(R u36 Z2043 36),Z6146,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2953 113),(R Z6958 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4782,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1381,(R Z5515 u90 90),Z1381,Z1381⟩,⟨(R Z2186 u108 108),(R Z6372 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3196,(R Z7177 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z761 15),(R Z4934 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1512,(R Z5739 u112 112),Z1512,Z1512⟩,⟨Z2393,Z6576,Z2393,Z2393⟩,⟨Z3538,(R Z7380 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4066 u76 76) u90 90),Z7616,(R u65 Z69 65)⟩,⟨(R u22 Z1025 22),(R Z5103 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1920 u102 102),(R Z6020 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u22 Z2769 22),(R (R Z6836 u94 94) u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z353,(R Z4593 u102 102),Z353,Z353⟩,⟨Z1248,(R Z5282 u102 102),Z1248,Z1248⟩,⟨Z2084,(R Z6192 u94 94),Z2084,Z2084⟩,⟨Z3002,Z6999,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),(R Z4823 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1403,(R (R (R Z5555 u90 90) u102 102) u112 112),Z1403,Z1403⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6412,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3237 63),(R Z7207 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4973 u76 76) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5796 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6648,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3619,(R (R Z7441 u94 94) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z4146,(R Z7698 u94 94),Z139⟩,⟨(R u22 Z1084 22),(R Z5158 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1938,Z6062,Z1938,Z1938⟩,⟨(R u127 Z2837 127),(R Z6898 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4722,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1294,(R Z5428 u90 90),Z1294,Z1294⟩,⟨(R u44 Z2138 44),Z6248,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),(R Z7083 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z706,Z4881,Z706,Z706⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5585 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2295,(R Z6494 u94 94),Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R Z7240 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z935,(R Z5005 u76 76),Z935,Z935⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5816 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6710,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3761,(R Z7502 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4350,(R Z7751 u116 116),(R u65 Z226 65)⟩,⟨Z1130,Z5190,Z1130,Z1130⟩,⟨Z2027,Z6106,Z2027,Z2027⟩,⟨Z2884,(R Z6932 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z471,Z4753,Z471,Z471⟩,⟨Z1314,(R Z5490 u112 112),Z1314,Z1314⟩,⟨Z2154,Z6312,Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R Z7124 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4912 u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1494 u94 94),Z5697,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2349,Z6534,Z2349,Z2349⟩,⟨Z3452,(R Z7291 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z970,(R (R Z5032 u76 76) u112 112),Z970,Z970⟩,⟨(R Z1813 u100 100),Z5860,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2593 u116 116),Z6754,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3848,(R (R Z7520 u88 88) u94 94),Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25872 ok25872)
