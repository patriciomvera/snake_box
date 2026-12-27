import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 945863679390810148) (lf 90117)) (node (lf 4362346521) (lf 1080977173353726030) (lf 4362346521) (lf 4362346521)) (node (lf 14698504331) (lf 16107536496) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 13289119814) (lf 15906726091) (lf 15906726091))) (node (node (lf 756683911430455428) (lf 3514795) (lf 114361155321906) (lf 756683911430455428)) (node (lf 10994736874783047434250) (lf 864776894657298456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043744303020015894674) (lf 8265096210403906191418) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085498367919587536) (lf 1044950569250971730) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570453523) (lf 963859940119330832) (lf 882808885621522488) (lf 5570453523)) (node (lf 65424633258007) (lf 774711505353768988) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 105012487356424) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 882780301540491272) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107127827) (lf 878301994572759086) (lf 6107127827) (lf 6107127827)) (node (lf 532543) (lf 9297942731852075089960) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 882810540257738772) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 909808493555646484) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3211591) (lf 114355383959588) (lf 1597575)) (node (lf 417827) (lf 1135039058432458864) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 6863008546213539004462) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 15571083368) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 909820593553129611) (lf 3309933) (lf 111063291478076) (lf 909820593553129611)) (node (lf 8633913991695749628042) (lf 105564659515416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076821) (lf 8265096213702441074752) (lf 51133264076821) (lf 51133264076821)) (node (lf 1126035163082014898) (lf 882780298318807048) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10182981044251920580612) (lf 117660831105048) (lf 7674728343549600366652) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 7084333436405832597532) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555817045) (lf 891787499385962504) (lf 53332555817045) (lf 53332555817045)) (node (lf 140754468831420) (lf 3758391308) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 51129237069845) (lf 927841589735833654) (lf 51129237069845) (lf 51129237069845)) (node (lf 140750441922720) (lf 8855301938875533361192) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258149) (lf 122605479559188) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 118757188632596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 107763280150566) (lf 4630683653)) (node (lf 127005338443943) (lf 864785696119324688) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192783) (lf 123156980039726) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211051) (lf 14966227000) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745239183) (lf 3449251) (lf 114362497499206) (lf 11745239183)) (node (lf 131403384971407) (lf 12214255640) (lf 131403384971407) (lf 131403384971407)) (node (lf 118761551593620) (lf 138552693194836) (lf 118761551593620) (lf 118761551593620)) (node (lf 2023639) (lf 747672307484622856) (lf 2023639) (lf 2023639))) (node (node (lf 3691175955) (lf 981874339434151964) (lf 945866978596896842) (lf 3691175955)) (node (lf 138001394393259) (lf 7822284264148849655836) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 122604674252808) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 13959299084) (lf 2023615) (lf 2023615))) (node (node (lf 846764701413228692) (lf 12885426211) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369674949) (lf 9298167911833444024360) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 115454224359460) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 8560199058696801173524) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 103365502009386) (lf 13355835527)) (node (lf 57728185999399) (lf 116557896908816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 138550679928886) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 936859785985917002) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512712200) (lf 131954482479139) (lf 129756331606096) (lf 10035389081661512712200)) (node (lf 133603213598867) (lf 14362001432) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 9298122896727891165262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615731) (lf 97865662087176) (lf 8389615731) (lf 8389615731))) (node (node (lf 48929945329673) (lf 1008898686447255592) (lf 1044950570056351826) (lf 48929945329673)) (node (lf 12685107373) (lf 8265123215508996046876) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976446263456) (lf 122609640030220) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2105569) (lf 111056849027084) (lf 2105569) (lf 2105569))) (node (node (lf 1826977) (lf 14362894422) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 1080963977670688822) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1621357445551800360) (lf 122606687518758) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3359023) (lf 13288128548) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 107759924707364) (lf 155655)) (node (lf 6510092321) (lf 1135023667417153620) (lf 6510092321) (lf 6510092321)) (node (lf 14027415749) (lf 1135020367338766414) (lf 14027415749) (lf 14027415749)) (node (lf 16846250187) (lf 14966931530) (lf 16846250187) (lf 16846250187))) (node (node (lf 92368641532038) (lf 3228003) (lf 13153894456) (lf 92368641532038)) (node (lf 96218878664843) (lf 1008892084880637976) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 9298239979323086733370) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 118753631895640) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 1008913528579162128) (lf 107758314094648) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 92369446043676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 1004384089891045384) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 936823495458422792) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 11677491246) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 7822239234749645635624) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 909808494965243924) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 1044916484390027284) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1044950569250865188) (lf 1335443)) (node (lf 1315073083908046852) (lf 864770297587499024) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912858300615) (lf 8264961095818015064110) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726061) (lf 950335) (lf 15906726061) (lf 15906726061))) (node (node (lf 1206973497100812292) (lf 3441009) (lf 127555966140476) (lf 1206973497100812292)) (node (lf 15839109290) (lf 117659287601176) (lf 15839109290) (lf 15839109290)) (node (lf 64327672045637) (lf 9298167925027583557696) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675407238955417684) (lf 945830694041518088) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 117108525670547) (lf 94568940011548) (lf 945863680062013508) (lf 117108525670547)) (node (lf 1405158271937216536) (lf 9297942725255005323292) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 51133398294557) (lf 1004413776705437704) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 115454224138252) (lf 974959) (lf 974959))) (node (node (lf 33537050976269) (lf 1080963977066709046) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 117659019165736) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1826852) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 9933062164) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 118758396592166) (lf 13221666949)) (node (lf 127005875364007) (lf 1080958478233501712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890756686) (lf 8855446057362144362542) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449927727) (lf 945863680263340100) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 3391869) (lf 129755660517446) (lf 11745222791)) (node (lf 1071961176664260750) (lf 1080963973643681816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 138552827412566) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 891787497707962376) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 1080953531236483100) (lf 1062960569982353482) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 9298023790048298139676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 93464864047116) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 15570108428) (lf 2105473) (lf 2105473))) (node (node (lf 103364831715476) (lf 927847087293972544) (lf 103364831715476) (lf 103364831715476)) (node (lf 1630279) (lf 864786797510000686) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 6376095780) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 7969939277134040809492) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 11409260586) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 131951059927056) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 8855419040162426601526) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 972888576562495562) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 936836693155233928) (lf 94568939913232) (lf 127557442535506) (lf 936836693155233928)) (node (lf 12617924756) (lf 16912449560) (lf 12617924756) (lf 12617924756)) (node (lf 9076798001593970114710) (lf 8265123246295321624660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 111059801817096) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846089) (lf 107214598930486) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021037) (lf 9298167905236374257692) (lf 139100906021037) (lf 139100906021037)) (node (lf 843877) (lf 127550328922124) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 114355383959564) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826971) (lf 16107044899) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 954865387127341114) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 891817740988891178) (lf 15638257833) (lf 15638257833)) (node (lf 3522863) (lf 14496235556) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 108859436351524) (lf 1106053)) (node (lf 12953329809) (lf 1008926176385433690) (lf 12953329809) (lf 12953329809)) (node (lf 129756332376260) (lf 1080980470345105492) (lf 129756332376260) (lf 129756332376260)) (node (lf 1941613) (lf 14966980688) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3178857) (lf 14093533240) (lf 5033271307)) (node (lf 129204227498123) (lf 837761893560287256) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995625029) (lf 119859653066816) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 127550328922204) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 1135014318145765392) (lf 972891874627551288) (lf 12013756563)) (node (lf 135801968320663) (lf 8264898035527627112476) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 12818907144) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 9932275724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 1080959575597105187) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 102265856147496) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 945837291984273428) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 747678909788897300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3260747) (lf 7785381924) (lf 872488965)) (node (lf 1315106069256880132) (lf 7084252365015470014480) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 105564793733166) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091565) (lf 945860937054306354) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3539313) (lf 111063828348996) (lf 1171471)) (node (lf 25841409253391) (lf 138550008840216) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307530437) (lf 119860592590926) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 74774575415304) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 864780749122306076) (lf 1044942872669552708) (lf 14295474325)) (node (lf 94905178124558541550665770) (lf 8855256896282189807644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 972852292678778888) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 7784923148) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 13087752250) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 138549740404776) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 107764957872164) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 81370034929684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 11141021734) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 100065222246416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027448465) (lf 7822284278442500816950) (lf 14027448465) (lf 14027448465)) (node (lf 16175194319) (lf 122608700784708) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3359103) (lf 13556744266) (lf 1187857)) (node (lf 11289920813158002606098) (lf 1080966172666970136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103366625961301253300994070) (lf 131956428636256) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248887001) (lf 74772964999176) (lf 17248887001) (lf 17248887001))) (node (node (lf 13745439023113) (lf 94569274826792) (lf 945870278742392912) (lf 13745439023113)) (node (lf 1548349) (lf 119857237147676) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 103360468844556) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657969249) (lf 115454224302092) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 1008911880586788928) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 981880387821846574) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 12818743332) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 11140382756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271621) (lf 3293533) (lf 7305793452179133595690) (lf 13745036271621)) (node (lf 15570641062) (lf 8855391997673941401616) (lf 15570641062) (lf 15570641062)) (node (lf 133605092925651) (lf 7822284280641524072506) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132188991568) (lf 1044946171204460618) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 114359947894920) (lf 837759150552727568) (lf 129756868477016) (lf 114359947894920)) (node (lf 1499191) (lf 1135023662652096536) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 8265123247394833252438) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 9127559176) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252196339615170568) (lf 1597612) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980123837) (lf 837764099965665320) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 14966226956) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 115456506216460) (lf 3227907) (lf 3227907))) (node (node (lf 1826959) (lf 16913031292) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 1008911881190768704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080992019110461608) (lf 12819251250) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 950308) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1044946171204288548) (lf 1597573)) (node (lf 1335331) (lf 1080987066810892384) (lf 1335331) (lf 1335331)) (node (lf 15839346884) (lf 1008926174841929818) (lf 15839346884) (lf 15839346884)) (node (lf 1639371844329750628) (lf 1564764) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624270987) (lf 3178861) (lf 15838576696) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 1008898681950502936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 8043708263219759530048) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 74769206706184) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496403) (lf 105564055535640) (lf 115456506216504) (lf 15944596496403)) (node (lf 1107989974220062870) (lf 981879287236476956) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999919527894007962) (lf 1004400582565707784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606910140) (lf 972858889278226444) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 878304194132918326) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 105564391079976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 81370236551188) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 108861583835156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 765703202292449318) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 92368640737296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297806) (lf 113261375242286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676909) (lf 122609103093816) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301739535) (lf 3277173) (lf 13154091076) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 927837185984806936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118761551708356) (lf 117661971955796) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986798647) (lf 7453151213295266594824) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910035) (lf 13087506460) (lf 7748542346939895201862) (lf 1677910035)) (node (lf 103916399648939) (lf 8264979100320919928860) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441861148) (lf 1044909887320743944) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 12616957964) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 1008913531397734458) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1459212463387459588) (lf 8265105207707556298792) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274567) (lf 108858027065380) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 882786896999645204) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 936839988132839462) (lf 10134560903)) (node (lf 31338833174565) (lf 105562780467216) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101206673) (lf 116560447045686) (lf 15101206673) (lf 15101206673)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 115462680232016) (lf 10035172900632860393480)) (node (lf 12550824083) (lf 1080969471201902616) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415315) (lf 8855392031758801862734) (lf 135804250415315) (lf 135804250415315)) (node (lf 16510681304) (lf 91268592222216) (lf 16510681304) (lf 16510681304))) (node (node (lf 48929945346057) (lf 11275624488) (lf 972892974407680082) (lf 48929945346057)) (node (lf 68723839311901) (lf 8043708243428550230044) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095471648) (lf 111057050353676) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050865) (lf 7785086988) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 13826023502) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 12215222326) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621357445551800420) (lf 1004411579695415334) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162411) (lf 11945787428) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 93466273742890) (lf 9740061023700435124228)) (node (lf 15570641032) (lf 94568469200920) (lf 15570641032) (lf 15570641032)) (node (lf 133604958691475) (lf 116560715481146) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507057856721) (lf 114362027835472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 13087408144) (lf 950364) (lf 3422724115)) (node (lf 65424767508519) (lf 1135026961187029016) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384981) (lf 9298167939321234718810) (lf 14564384981) (lf 14564384981)) (node (lf 16846250171) (lf 936823494652919816) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 123156846370912) (lf 1946378259) (lf 1946378259)) (node (lf 16980091053) (lf 1080958479844114472) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 127551134302220) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 981897981551394894) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 14228488276) (lf 14698537163) (lf 14698537163)) (node (lf 7315742763) (lf 13153894463) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 129749620293668) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 107758314094628) (lf 155653)) (node (lf 6509830169) (lf 1135020366734786638) (lf 6509830169) (lf 6509830169)) (node (lf 15772246155) (lf 16912842876) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 13288333382) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174032212100) (lf 3539297) (lf 115460666966066) (lf 79174032212100)) (node (lf 10994736881380117200906) (lf 10469212184) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929188018558074372242) (lf 9298113878533520130106) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837136) (lf 1062972121699680338) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 82814444134824463330082835) (lf 981874338628845584) (lf 103360267518008) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 6715371533333206204444) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 122604673400840) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 891787499184635912) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959644171) (lf 878304193596047406) (lf 3959644171) (lf 3959644171)) (node (lf 516155) (lf 6863008542915004121128) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 882786897200971796) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 936830091722522644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3227975) (lf 1044949469739221028) (lf 1204363)) (node (lf 1368227) (lf 1135039060579942512) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 7084369475098456277038) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177963) (lf 15838576703) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944059559947) (lf 3342701) (lf 114361826410556) (lf 15944059559947)) (node (lf 130304812884139) (lf 1409048) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610181) (lf 9298113881832055013440) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 891787497707765768) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981046450943836164) (lf 123156241842200) (lf 882808887232200764) (lf 10182981046450943836164)) (node (lf 35737953443865) (lf 95667980976156) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057755) (lf 1004411577682149384) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 107756703219724) (lf 1056887) (lf 1056887))) (node (node (lf 33537051025421) (lf 927848737836482614) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 9298023796645367906344) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 516132) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 9932865556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 108862791794726) (lf 4630814725)) (node (lf 100616656707719) (lf 11543904272) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 131953073193006) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211047) (lf 891820484734795844) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 3187075) (lf 115462009143366) (lf 13892722831)) (node (lf 131403384938639) (lf 927841584031383576) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 2023607) (lf 9127100424) (lf 2023607) (lf 2023607))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 8560235117180634153034) (lf 5838921751)) (node (lf 102816351084699) (lf 8043645193033766928412) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 81370235961356) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 14093533196) (lf 1958111) (lf 1958111))) (node (node (lf 87971467575444) (lf 12886237248) (lf 87971467575444) (lf 87971467575444)) (node (lf 14295801989) (lf 9298239969427482083368) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 115461539381284) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 7969930269934786052116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 107763548586026) (lf 11208417415)) (node (lf 57727112241161) (lf 117657408552976) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 8265069186607118663734) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856913489) (lf 1004417079669555274) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697059465) (lf 734172510832263184) (lf 13959594064) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 14630469656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 8265123242996786741326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 9127264264) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846101) (lf 95669054717987) (lf 118755041181784) (lf 48932092846101)) (node (lf 12685107357) (lf 8855419025868775440412) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564909216) (lf 118753631862796) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105537) (lf 111058459639820) (lf 2105537) (lf 2105537))) (node (node (lf 1269911) (lf 14631329882) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 1135007173199233078) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621357445551783976) (lf 12819185706) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3440943) (lf 13556596772) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 909835981346619428) (lf 155659)) (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 15906513099) (lf 963886880033259604) (lf 15906513099) (lf 15906513099)) (node (lf 16846250155) (lf 13959299135) (lf 16846250155) (lf 16846250155))) (node (node (lf 92368641532036) (lf 3260771) (lf 13288128568) (lf 92368641532036)) (node (lf 129204361732267) (lf 1080949679992307736) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133264076883) (lf 113262583201856) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986913395) (lf 1044953867785855064) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 1080953530431176720) (lf 107759924707384) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 7822176177757792567324) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 105012487553032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 8560226073697495678984) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 13087653934) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 8264961092519480180776) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 91269397528596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3162443) (lf 115456506216484) (lf 1597587)) (node (lf 1315106069458231330) (lf 9663873040) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967755) (lf 9297978763947629002798) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 1564788) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206980094371930122) (lf 3457393) (lf 129754989428796) (lf 1206980094371930122)) (node (lf 129754989961386) (lf 119858310889496) (lf 129754989961386) (lf 129754989961386)) (node (lf 51132995510293) (lf 9298239982621621616704) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675403390463279188) (lf 972852292208394248) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14295408787) (lf 878297595318222876) (lf 945863681672626244) (lf 14295408787)) (node (lf 1531963) (lf 100066027552796) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1004417075240370184) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 6174310412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 1080971125167358006) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 119858042454056) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 105015306240036) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 882786895388934164) (lf 3490073) (lf 3490073)))) (node (node (node (lf 107762072748165) (lf 3195219) (lf 11140825126) (lf 107762072748165)) (node (lf 127005875298439) (lf 1135001673762045968) (lf 127005875298439) (lf 127005875298439)) (node (lf 1513262256791076880) (lf 102266795671606) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7449731119) (lf 1004418178778546244) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 3416479) (lf 13288505414) (lf 13892706439)) (node (lf 1071961176664227982) (lf 1135007169977434136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 123159932829786) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 909801896485879816) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 1134996726765027356) (lf 111058459787338) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 113260167282716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 1564684) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 15838576652) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 954868679756480547) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 11678351406) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 127550328922148) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 945837291782946836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3178845) (lf 11409457194) (lf 1122313)) (node (lf 57728185999369) (lf 138548129792016) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 8855446061760190873654) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992464) (lf 1004421477716131914) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114358941237384) (lf 878297594512916496) (lf 129756465823826) (lf 114358941237384)) (node (lf 1458324) (lf 1080977167783411736) (lf 1458324) (lf 1458324)) (node (lf 1777753) (lf 9298140914424935563348) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 114358336749576) (lf 16980599027) (lf 16980599027))) (node (node (lf 84626873552489231146975240) (lf 102266125443130) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 9298239962830412316700) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 129755190755340) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 114356994572300) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 16107462768) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 1135009372222488634) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145189) (lf 936853737262678058) (lf 16175145189) (lf 16175145189)) (node (lf 3162419) (lf 753700) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 936859778536783908) (lf 1138821)) (node (lf 15100813457) (lf 1080983768276009050) (lf 15100813457) (lf 15100813457)) (node (lf 13960298692) (lf 1135023665873649748) (lf 13960298692) (lf 13960298692)) (node (lf 68727060930667) (lf 14094426194) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885902347) (lf 3211625) (lf 14496235576) (lf 2885902347)) (node (lf 102816082649227) (lf 864783491727163416) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 123158187999296) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 1062977062656868447) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 11544059928) (lf 114355383959608) (lf 14161240211)) (node (lf 855784546461073558) (lf 9297915703657241051164) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003407855771) (lf 9127583752) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 81367618715660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111123) (lf 1080959575597277230) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 8043618178033072422952) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 1004418175557320724) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 9932570644) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1062977062656868388) (lf 1409359877)) (node (lf 1368103) (lf 85771570872336) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 8265006131814288850990) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177901) (lf 972882534818578482) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140973579) (lf 3178869) (lf 114362363281476) (lf 1140973579)) (node (lf 11142112669538808283150) (lf 837765192095219736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311307530389) (lf 123159127523406) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896983) (lf 666607514057605128) (lf 7986896983) (lf 7986896983))) (node (node (lf 14295408773) (lf 10469269532) (lf 107759924904004) (lf 14295408773)) (node (lf 94905178124558541550665754) (lf 7084387479601361141788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 74772965220360) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 11140382732) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 927848738104918074) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 8265069178910537269288) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 107758515421220) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 81371645542420) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 1062940778772758566) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 7822239221555506102288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085573265) (lf 8265006136212335362102) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194287) (lf 909835982755938374) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 3383707) (lf 127556905664586) (lf 9346855575561)) (node (lf 12550856883) (lf 1135009369000722456) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 138553498501216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999036632) (lf 1044909887320260616) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 31337759301653) (lf 878297596123529256) (lf 972891874896052304) (lf 31337759301653)) (node (lf 35738222026781) (lf 123155772080156) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537232) (lf 122608700391436) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969217) (lf 118753161838604) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 1080969474624847936) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 1008901985586118702) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 14966226980) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 936839987327189028) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541129293829) (lf 3342685) (lf 7748524317148222898218) (lf 22541129293829)) (node (lf 127554691580040) (lf 9298113855443775946768) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211795902611) (lf 8265006138411358617658) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 122609103437898) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 878304191582781456) (lf 14496464984) (lf 1204243)) (node (lf 31339772796967) (lf 1135024762163740696) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332377) (lf 8855419057754612645974) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846315739) (lf 127552476479496) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 113261241720910) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557073053) (lf 864785697729937448) (lf 106115557073053) (lf 106115557073053)) (node (lf 942183) (lf 105013292859412) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 127550328897548) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 954876383787122766) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 1080969475228827712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 1564728) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 103358120001572) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 111058459639844) (lf 1138823)) (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 15839396036) (lf 1135026964408533082) (lf 15839396036) (lf 15839396036)) (node (lf 1639378441600868458) (lf 778332) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476885643) (lf 3195245) (lf 950328) (lf 11476885643)) (node (lf 8633913991695816810658) (lf 1134999473395925016) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158293) (lf 8265069192104676802624) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 9126903816) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496389) (lf 1597464) (lf 118753430536248) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 1008900885000749084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 882810539452432392) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140754468946108) (lf 81370034634764) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 8043618171440365453450) (lf 864791194952532022) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115624304800) (lf 7600923341861002149928) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315726437) (lf 1044916484390510612) (lf 7315726437) (lf 7315726437)) (node (lf 3391763) (lf 111060607123476) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 97867675353126) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8264898028930557345808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092566125265038) (lf 116559910174766) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 122609505796152) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301985295) (lf 3309941) (lf 127556503011396) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 1008901980485435416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 118761551708308) (lf 119860995244116) (lf 118761551708308) (lf 118761551708308)) (node (lf 7986667575) (lf 7674512142180183867400) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910023) (lf 927831143905607708) (lf 936857580318883910) (lf 1677910023)) (node (lf 103916399648923) (lf 8855274910680699322396) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788973043740) (lf 1062954524547579912) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056415) (lf 13153894412) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 1080966176089964602) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221259480481796) (lf 9298122875837170237480) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 122608834625572) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 8560172037099036901396) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 8560226090190170095654) (lf 11208302727)) (node (lf 22542605918217) (lf 7822284257551779889168) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948497) (lf 117659958689846) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 108858027245638) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389073414974177288) (lf 92369916026920) (lf 118761215164496) (lf 10035389073414974177288)) (node (lf 16308986035) (lf 1135012667535654936) (lf 16308986035) (lf 16308986035)) (node (lf 119311441748119) (lf 9298113889528636407886) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753999036632) (lf 7674593206973476683784) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 48932092846103) (lf 11274838056) (lf 972892976018292818) (lf 48932092846103)) (node (lf 12953559227) (lf 8043735265026314502172) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471083827036192) (lf 122609505796108) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050849) (lf 107758314094604) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 14227767331) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 927841590339813430) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040680) (lf 909818390569893926) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 458788) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061028098481635332) (lf 3440993) (lf 11945836594) (lf 9740061028098481635332)) (node (lf 1400875) (lf 783712100156669976) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 123157785346106) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419314385) (lf 972892974609006674) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 129757942218856) (lf 5570207763)) (node (lf 65424767508503) (lf 1080987063388209176) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 9298239996915272777818) (lf 15101272279) (lf 15101272279)) (node (lf 16846119099) (lf 74772965163016) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 123158389948512) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 1135001675372658728) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1004396185324437524) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 765693303332306964) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 1008919577168183374) (lf 4362346525) (lf 4362346525)) (node (lf 15772278987) (lf 14362706006) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 13154902084) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 936852081955274788) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 1044942872669356068) (lf 286725)) (node (lf 4362346513) (lf 1135020368882270286) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 1008919577772163150) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 13557555274) (lf 16040943819) (lf 16040943819))) (node (node (lf 756683911430455428) (lf 3162467) (lf 11946328114) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 954848888546885656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8929206032956583854226) (lf 8855419042361449857082) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731804368) (lf 115461539659858) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10134659219) (lf 981891930814890000) (lf 103361878130744) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 6862945485923151052828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978123) (lf 860268901815189512) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558109) (lf 909801897694150664) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107127819) (lf 11677319203) (lf 6107127819) (lf 6107127819)) (node (lf 516151) (lf 7084369471799921393704) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1004410478975811604) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 945837291111481364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3260743) (lf 1062963868517138468) (lf 1335435)) (node (lf 1400995) (lf 702640708586242064) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 100067235512366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484331) (lf 15839256684) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559941) (lf 3285391) (lf 115461338054716) (lf 15944059559941)) (node (lf 12617883818) (lf 113261241024536) (lf 12617883818) (lf 12617883818)) (node (lf 48933972254741) (lf 9298140903429819285568) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798484) (lf 909801896485683208) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187332) (lf 131952334995480) (lf 936852082760745020) (lf 10182981046451145187332)) (node (lf 1405158271937331240) (lf 7600842270470639566876) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 53332555816989) (lf 909832137216704520) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 111055640756236) (lf 1056879) (lf 1056879))) (node (node (lf 51129237069837) (lf 963870386754863158) (lf 51129237069837) (lf 51129237069837)) (node (lf 565315) (lf 113260972589096) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1564708) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 127553281785876) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3260753) (lf 114360350015526) (lf 10000343173)) (node (lf 127005875314855) (lf 927836090902626320) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434513) (lf 138550143057966) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 1004411581708681284) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3219847) (lf 118760544075846) (lf 11745222795)) (node (lf 855780147877691534) (lf 954863182198259736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 801715503818375176) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 945866980207509578) (lf 12282159251)) (node (lf 138001260109995) (lf 8265006121918684200988) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 122605478772748) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 14496235532) (lf 1958079) (lf 1958079))) (node (node (lf 103364831715482) (lf 12885450816) (lf 103364831715482) (lf 103364831715482)) (node (lf 15369543813) (lf 819750801236213806) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 122609640030244) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 936830092528189460) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 111062083518506) (lf 13355901063)) (node (lf 31338833158153) (lf 119856431841296) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834460741651) (lf 8265096208204882935862) (lf 47834460741651) (lf 47834460741651)) (node (lf 62129722695761) (lf 945866978798223434) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 878287698908119056) (lf 118761349382226) (lf 114909770817673)) (node (lf 12685041813) (lf 15033171992) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061571222) (lf 8043744303011894837332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 103363220307976) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188937) (lf 95669054890030) (lf 1062977062656868444) (lf 31338296188937)) (node (lf 16980091067) (lf 9298140883638609985564) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564843680) (lf 12818546700) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17248952545) (lf 945870276460675084) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 15033720928) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 864793394579767354) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 122606955462698) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 13959299108) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 945864778902454308) (lf 286739)) (node (lf 12953329821) (lf 1008923977362178134) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 981901278542774356) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 13960208464) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3309923) (lf 13556596792) (lf 1138699)) (node (lf 102815948431499) (lf 1134992876326060056) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933972369477) (lf 116561118134336) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255348851) (lf 1062972122102333528) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 111056849027128) (lf 12013723795)) (node (lf 100617327796375) (lf 7895963154052764991516) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 860280996443275272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 945830696323792904) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 927848737299611694) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 9297978760649094119464) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 936853735786283028) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 7231871355800711905300) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 127550328897572) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 954842291477086224) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967751) (lf 7084387489496965791790) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177957) (lf 950367) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 12617416764) (lf 1206980094170578948)) (node (lf 15839232173) (lf 123156845821976) (lf 15839232173) (lf 15839232173)) (node (lf 64327672045589) (lf 116562057658446) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 74772964802568) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 972885277826285636) (lf 10537312389)) (node (lf 33539064422427) (lf 7822239228152575868956) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057749) (lf 945860934235734024) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 127550328438796) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 1135014320695902262) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 123156577386536) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 122607492284452) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 936830091722686484) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3227987) (lf 127554489745446) (lf 1105927)) (node (lf 6715398561535624495238) (lf 95667175669776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15101206735) (lf 8855274924974350483510) (lf 15101206735) (lf 15101206735)) (node (lf 16175194347) (lf 972885278027612228) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3506557) (lf 114362765934666) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 864793387331960856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 131956025983066) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 936823494652755976) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 94569274605603) (lf 1044946172009840714) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 116558702215196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 778252) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 950284) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 954868685058244672) (lf 270359) (lf 270359)) (node (lf 56630687883271) (lf 927837192293302318) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 129755190755364) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 8560235087493820203028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3244381) (lf 801734198334734378) (lf 13745036271623)) (node (lf 128104447402121) (lf 7822347307946563190800) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 105565599039546) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242064) (lf 111063492952138) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 114359947894926) (lf 819744752043212816) (lf 14093811794) (lf 114359947894926)) (node (lf 12617924756) (lf 981901273039798296) (lf 12617924756) (lf 12617924756)) (node (lf 53332287348821) (lf 8855446078252865290324) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599019) (lf 115457848393736) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054144109948558278664) (lf 105564660326464) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953559213) (lf 783720904437121064) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 129757338238988) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 115454895603724) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 16107044931) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 12886310976) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241449) (lf 1004421475568648234) (lf 15638241449) (lf 15638241449)) (node (lf 3277107) (lf 15570108452) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 945866977925742628) (lf 1204357)) (node (lf 15101075617) (lf 1135026963804553306) (lf 15101075617) (lf 15101075617)) (node (lf 129756332376260) (lf 1008923975818674262) (lf 129756332376260) (lf 129756332376260)) (node (lf 68727060930661) (lf 14093639762) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3309929) (lf 753720) (lf 5033517067)) (node (lf 129204361715851) (lf 11274616856) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995624981) (lf 131954281152576) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 129757338304620) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 13087637528) (lf 1062963868517138488) (lf 14161436819)) (node (lf 1107989974220161190) (lf 11544002588) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003407790235) (lf 14966390792) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653501) (lf 909808493555515404) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 1080971124630487086) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 8264979106917989695528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 972858889748545556) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 103364025614356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 127551134302244) (lf 2483101701)) (node (lf 30239724216359) (lf 7822122127965194256400) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297862) (lf 8855301942174068244526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 122607492825138) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973575) (lf 3195253) (lf 115461874925636) (lf 1140973575)) (node (lf 11142328850567594852390) (lf 864786790262095896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 117112149942421) (lf 131955220676686) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 81372987424776) (lf 7986896951) (lf 7986896951))) (node (node (lf 954848892909928580) (lf 10940022812) (lf 8707908145663846449220) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 102265050841116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 105012488011784) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105535) (lf 93466273333260) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 981886984287633466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 8265096200508301541416) (lf 1613893) (lf 1613893)) (node (lf 129757943210180) (lf 122608700391460) (lf 129757943210180) (lf 129757943210180)) (node (lf 3522845) (lf 7748515297854340235284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 7748515307749944885286) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 102264245534736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132505178595473) (lf 9298023804341949300790) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943823) (lf 936857586962661446) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 3473791) (lf 129755928952906) (lf 44531361898509)) (node (lf 12282388627) (lf 12885426200) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 138554572243056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17181884648) (lf 1062924286098178056) (lf 17181884648) (lf 17181884648))) (node (node (lf 48929945346069) (lf 864783498371137576) (lf 1044949469739319376) (lf 48929945346069)) (node (lf 68723839311931) (lf 131951865233436) (lf 68723839311931) (lf 68723839311931)) (node (lf 106389051217826615441096736) (lf 108864469516300) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657838145) (lf 6174474252) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 1135012670153392192) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 1135002775152721966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243881) (lf 12819152934) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309863) (lf 1062940778772611108) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 891806192492920874) (lf 22541666230281)) (node (lf 127554691580040) (lf 9298122862643030704144) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361361107) (lf 8855301948771138011194) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192074449) (lf 945870283775557712) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 864780748316999696) (lf 15570108508) (lf 1543675923)) (node (lf 31339772796951) (lf 1008926169741606936) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549291054346977364) (lf 9298167937122211463254) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846315707) (lf 129751499767816) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 117659288232022) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139101174472877) (lf 11544100904) (lf 139101174472877) (lf 139101174472877)) (node (lf 942187) (lf 81370236092436) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 129749620588556) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 963883580894396494) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 1135012670757371968) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255283307) (lf 1826872) (lf 8255283307) (lf 8255283307)) (node (lf 3211577) (lf 114354578456612) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 945870276460675108) (lf 1204359)) (node (lf 319523) (lf 1135030262339436640) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1080987067414872160) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517284) (lf 1826908) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624369291) (lf 3244397) (lf 107764756545596) (lf 13624369291)) (node (lf 8633859947400709554314) (lf 95669054717976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133264076869) (lf 8855365002464456196160) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315699) (lf 801715503818178568) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 113260637044760) (lf 129749620588600) (lf 46731190542357)) (node (lf 35737953558569) (lf 1135001674567352348) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126021967331803290) (lf 882780300131205128) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606910140) (lf 1044916484389896204) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1286173) (lf 12215148598) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 7822284270745919422504) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 1062972117538930708) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 114359142055956) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 11140530214) (lf 4630618117)) (node (lf 100617059377319) (lf 783720902826508304) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 117659421818926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 122609640030264) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956875) (lf 3342709) (lf 129755526299716) (lf 9731956875)) (node (lf 96218744414351) (lf 1080959575597105176) (lf 96218744414351) (lf 96218744414351)) (node (lf 972894631594852500) (lf 123159530176596) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023667) (lf 7748299118475156291592) (lf 2023667) (lf 2023667))) (node (node (lf 3691192343) (lf 927848736091652124) (lf 7969930299621600002122) (lf 3691192343)) (node (lf 138001394393267) (lf 105563585773596) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 1062972116733624328) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 13288128524) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 1080971125435793466) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910645915652) (lf 8265123222106065813544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798631) (lf 111063492804644) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 7453376399873705295892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3227993) (lf 945847188998209574) (lf 13355786375)) (node (lf 57727112241189) (lf 8265006115321614434320) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353681) (lf 123157516910646) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040714415) (lf 1044943972181205062) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728588) (lf 11544059971) (lf 13959397456) (lf 10035389081661512728588)) (node (lf 16308920467) (lf 13825064984) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 8043744299713359953998) (lf 119311441649815) (lf 119311441649815)) (node (lf 17181769944) (lf 8707610875103090622472) (lf 17181769944) (lf 17181769944))) (node (node (lf 31338296188949) (lf 13087604776) (lf 1044950569250947154) (lf 31338296188949)) (node (lf 106115557187757) (lf 8265096193911231774748) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709622460577) (lf 115461539381260) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249050817) (lf 1044942872669356044) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 14227767363) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 954863188104085558) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282160193960349040680) (lf 1004418176765280294) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309867) (lf 12616957988) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 103366038880306) (lf 92918464454791)) (node (lf 32438747488267) (lf 819740897712504856) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092909203) (lf 131953878499386) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445818464107210014928) (lf 1004421478253002834) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3422773267) (lf 927848735286345744) (lf 15570206824) (lf 3422773267)) (node (lf 30239992635415) (lf 1135030259721961496) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 9298240000213807661152) (lf 15101272277) (lf 15101272277)) (node (lf 9298289549712696230074) (lf 1062924286098341896) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 131952939393136) (lf 6107144219) (lf 6107144219)) (node (lf 139100905906333) (lf 95668786282536) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925349) (lf 12819005460) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 9932406804) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 1008919579315667022) (lf 6509830173) (lf 6509830173)) (node (lf 13893197963) (lf 14631141466) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 13154115652) (lf 16040960235) (lf 16040960235)) (node (lf 3473723) (lf 103360267517988) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 1062957271447273508) (lf 90119)) (node (lf 6509830161) (lf 963886881576763476) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 1080977171810222158) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 13556768842) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368171745412) (lf 3195235) (lf 12616958008) (lf 92368171745412)) (node (lf 102816082665643) (lf 981870486713761816) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 9298167921729048674362) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011597586640) (lf 122609640308818) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10403094675) (lf 1008895936393117712) (lf 945863679390810168) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 7084306414808068325404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 666607518017028104) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 7969930263337716285448) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 11678277678) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 100066832859176) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1004411578487455764) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 81370034765844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3293511) (lf 115454895603748) (lf 1597579)) (node (lf 1466531) (lf 94567663861776) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 7600878309163263246382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 15838576735) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887580933094851559428) (lf 3375473) (lf 12617220156) (lf 9887580933094851559428)) (node (lf 129754989961386) (lf 116559775957016) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610133) (lf 8855446067257749012544) (lf 64327403610133) (lf 64327403610133)) (node (lf 1675407238955417700) (lf 936823494652559368) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537312403) (lf 138549404860440) (lf 7969939303522319876164) (lf 10537312403)) (node (lf 1405154423445192728) (lf 8855220867485170778140) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 68725718605909) (lf 909801897895477256) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 114354578292748) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 1008913531129298998) (lf 18143888187405) (lf 18143888187405)) (node (lf 581699) (lf 116559507521576) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 778276) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 129752305074196) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 115459861659686) (lf 13221568645)) (node (lf 100617059360903) (lf 1008900884195442704) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 8265123225404600696878) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 909834883244310596) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3375485) (lf 13288308806) (lf 13892706443)) (node (lf 1071961176664260774) (lf 1008906378532012056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587159) (lf 131955757547606) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 882780298319003656) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 1044946171204436042) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 8855301932278463594524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 105014769303564) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 753676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103364630364308) (lf 13087801408) (lf 103364630364308) (lf 103364630364308)) (node (lf 1026937276495052932) (lf 837765199745728558) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 12818546724) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 8560226080294565445652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 114360618450986) (lf 13356032135)) (node (lf 57728185999397) (lf 123154966773776) (lf 57728185999397) (lf 57728185999397)) (node (lf 63227757748243) (lf 9298113876334496874550) (lf 63227757748243) (lf 63227757748243)) (node (lf 111225898279995991999184976) (lf 1004418179181199434) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 87970662170760) (lf 756694357259911184) (lf 14093615186) (lf 87970662170760)) (node (lf 1540274) (lf 16107044888) (lf 1540274) (lf 1540274)) (node (lf 9076798002144061472918) (lf 9298122900026426048596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255332443) (lf 107761266884616) (lf 8255332443) (lf 8255332443))) (node (node (lf 48932092911641) (lf 100067102187574) (lf 127551134302300) (lf 48932092911641)) (node (lf 103916399599773) (lf 8855446047466539712540) (lf 103916399599773) (lf 103916399599773)) (node (lf 9445746397715736690848) (lf 6376095756) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17248952513) (lf 972891874627551244) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 15033983072) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 12483657786) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 882798991828877354) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506479) (lf 14093533220) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 108857825738788) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 1008926174237950042) (lf 15100813469) (lf 15100813469)) (node (lf 15906513093) (lf 1008922876307046484) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023324234301610) (lf 13959422032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3342691) (lf 13959299128) (lf 2885787659)) (node (lf 129205167038635) (lf 94569274605592) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327403610195) (lf 117660629778496) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679251) (lf 122610042962008) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 1062960569982206008) (lf 14161207443)) (node (lf 135801968418983) (lf 8043537106642709839900) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 1004396184519131144) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 81366276538380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 981891932828155950) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 7084387486198430908456) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1004417076045676564) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 7748380189865518874644) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3244363) (lf 129749620588580) (lf 1089541)) (node (lf 10773348921001831055364) (lf 1008885487810838544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858267791) (lf 102266258800686) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517101) (lf 122607492333618) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206980094371930116) (lf 3506545) (lf 108864805060676) (lf 1206980094371930116)) (node (lf 1433647) (lf 131952938975256) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 117661569302606) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407238955302996) (lf 1044909887320064008) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 117108525670533) (lf 837759151358033948) (lf 972885279436898372) (lf 117108525670533)) (node (lf 32439015923739) (lf 8264961085922410414108) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 1004418174752014344) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 129749620129804) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 864793393975787578) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 131952670539816) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 12818251812) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 945837291111645204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 129753513033766) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 8855220860888101011472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16174948559) (lf 105565330604086) (lf 16174948559) (lf 16174948559)) (node (lf 16175194343) (lf 107758515617860) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 118760812511306) (lf 7600842263877932630150)) (node (lf 1466419) (lf 12482723864) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 138553095848026) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577798361) (lf 945830694041714696) (lf 16577798361) (lf 16577798361))) (node (node (lf 963870385950048390) (lf 94569275613224) (lf 945870277131780176) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 117658213859356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 14965735436) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 114354578456588) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 981890282822516800) (lf 270351) (lf 270351)) (node (lf 12027736550504854511682) (lf 963865989312331822) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 129757338239012) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 1044916484390486036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541129293831) (lf 3277149) (lf 93464662835242) (lf 22541129293831)) (node (lf 11342758024) (lf 8265096187314162008080) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 7600923351756606799930) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323209296) (lf 111057050501194) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 936836693155233928) (lf 878301992559493136) (lf 14496268376) (lf 936836693155233928)) (node (lf 1540244) (lf 1008922871206674456) (lf 1540244) (lf 1540244)) (node (lf 48934106603545) (lf 9298167936022699835476) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599003) (lf 118756383326216) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210772) (lf 1409187) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559197) (lf 819749701456150568) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 12818743308) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 1044950569250865164) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 16107724912) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 954868685662224448) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175145129) (lf 122606955954218) (lf 16175145129) (lf 16175145129)) (node (lf 3326259) (lf 15838576676) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 111056849027108) (lf 1335429)) (node (lf 1008911880453062800) (lf 1135026965952036954) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15839396042) (lf 1135024765385277526) (lf 15839396042) (lf 15839396042)) (node (lf 13429788193594314408036) (lf 14496292952) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3342697) (lf 15570108472) (lf 11476787339)) (node (lf 129205167022219) (lf 954855485616750616) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158341) (lf 138551351017536) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 666607512983797768) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 100066497314840) (lf 115454895603768) (lf 1220629)) (node (lf 1107989974220161174) (lf 954857689472204828) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1126021967331868874) (lf 860285394489851912) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140754468946156) (lf 945837291111350284) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14698111115) (lf 1135014320159031342) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 9297996775047603634216) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1004421474092253204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 107762072190996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 93469628776486) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8264843985735028801552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8191291231262545068174) (lf 9298023799943902789678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 122608834625592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154255887) (lf 3228021) (lf 118760409858116) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 11677319192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307415701) (lf 138552290541646) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 7231790284410349322248) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 10469531676) (lf 1044942873474957380) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 7822257242551085383708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12839366271999406669852) (lf 74773166784520) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056439) (lf 458764) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 1008908582051905594) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221260487139394) (lf 9298113868637915480104) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892455) (lf 108864469516324) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 7969876226739257507860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 882796794214907942) (lf 9597689991)) (node (lf 1384489) (lf 7822257235954015617040) (lf 1384489) (lf 1384489)) (node (lf 16175079633) (lf 113261912113206) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 945864779774967878) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 3506559) (lf 13556940874) (lf 44531361882121)) (node (lf 16308953267) (lf 1008911876090232856) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 8265096221399022469198) (lf 119311441748167) (lf 119311441748167)) (node (lf 17181884632) (lf 74774575611912) (lf 17181884632) (lf 17181884632))) (node (node (lf 31337759301641) (lf 11274616867) (lf 114356994670672) (lf 31337759301641)) (node (lf 68723570860061) (lf 138548935098396) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 111063492804620) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105597) (lf 129749620293644) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614215221262) (lf 13825761358) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 864791195556511798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 14966636582) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326247) (lf 11408850980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 1044928579018391594) (lf 79790579942186610048679940)) (node (lf 127554691580040) (lf 756690501989793816) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410819158163) (lf 113262180548666) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303419347177) (lf 1004418179583852624) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1812111379) (lf 10939924496) (lf 15838576732) (lf 1812111379)) (node (lf 65424767508531) (lf 1080983764853276696) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709622509781) (lf 8855446081551400173658) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846250203) (lf 9127755784) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 119858311487578) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1008900885806055464) (lf 12684992669) (lf 12684992669)) (node (lf 942115) (lf 122605478903828) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 7785381900) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 963883583041880142) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 13825835086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 12819333180) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 6174474276) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 972891874627551268) (lf 1335431)) (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 1135030262943416416) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441600868452) (lf 15570821224) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624500363) (lf 3260781) (lf 108864268189756) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 100067101294616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672078421) (lf 9298086860234290741312) (lf 64327672078421) (lf 64327672078421)) (node (lf 16309182643) (lf 74770548883464) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187346) (lf 117658683621400) (lf 7785381944) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 6715398554930970476572) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 1004410478170505224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000063164) (lf 294924) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 15944730714125) (lf 13087719478) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151776) (lf 8265006128515753967656) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258181) (lf 105013293514772) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 115458653700116) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 103365233573926) (lf 2483200005)) (node (lf 96218610196615) (lf 819749699845537808) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 119858445107246) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 129757338239032) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3252619) (lf 13154287684) (lf 9731956871)) (node (lf 131403384971431) (lf 1135002771930857496) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112082825364) (lf 131955623329876) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023655) (lf 666607519426314248) (lf 2023655) (lf 2023655))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 936859779342139466) (lf 5838675991)) (node (lf 103916399583387) (lf 7600923335263932383260) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 105012488208392) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 13556596748) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638229) (lf 1135009371618508858) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940565910645915652) (lf 9298140890235679752232) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 111057050353700) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 8560181044298291658772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3277145) (lf 11408965674) (lf 11208351879)) (node (lf 31338833174537) (lf 113259361976336) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080987069898670224) (lf 131953610063926) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 122608835002438) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512728584) (lf 1597475) (lf 127557308317776) (lf 10035389081661512728584)) (node (lf 133602945163411) (lf 14227767320) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 8265105228598277226574) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 93467615510536) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 927848736896958504) (lf 115456506298450) (lf 31337759285257)) (node (lf 139101174472891) (lf 9298113862040845713436) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564909264) (lf 115455096930316) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2105585) (lf 945866977925742604) (lf 2105585) (lf 2105585))) (node (node (lf 1564833) (lf 14228676692) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442498) (lf 1008906383632629814) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1621353597059760168) (lf 1004421475300212774) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3326251) (lf 13153894436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 107764085456946) (lf 92918464454789)) (node (lf 58827831894059) (lf 837755296490422296) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361344659) (lf 138550948364346) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837160) (lf 115455097012306) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570256915) (lf 954852740864573456) (lf 15838642284) (lf 5570256915)) (node (lf 65424633258023) (lf 1135039055815114776) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159866687700) (lf 1564767) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 7748515291257270468616) (lf 2072701) (lf 2072701))) (node (node (lf 3959644179) (lf 138550009159804) (lf 3959644179) (lf 3959644179)) (node (lf 9298023808194401632412) (lf 8264925063722461151272) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990885) (lf 1004400583371014164) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 891794094777729044) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 1080977171206242382) (lf 2214797329) (lf 2214797329)) (node (lf 15772377291) (lf 15033794656) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 14966882372) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 891820483057057828) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p34169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c27044e38a96138a1cec38907390e6e1c4839aa2fb19448be451f8a92147a28dc5490a3514662a485188a3b152428e45618a8e15822afc5470abd15962a38564a473089491c51bf8a9646fa8e4c38d23914a0e3298684a50305bc93fc87b0f4f23043d3527d9fe21c1c7f547b98f72075a93dd22107791fce46087f2a4f3194c33f527780ea3b8a93ac6ab24e70ef47c8c81b11753e367c68f90a4e31e8445d526f80be49a4128526d8b9e171c36a526b844e1bc437582e2a4d30324062802c877b0e941de52678b12008412852658a7e1d542ab52479f46429c0d48f469f6f3edc24784a709463ed27e4c35324c93ede7e4849b092e3eda7e4cfc9095e449a7c7cf8f248e2a5418f8b86a48f0c8c9234a7d86460c7453e50558dde1c6a7c7cad5189e0c845cc44838766120a7c6cf8d1f1e12bc82a4f8d8936125c7c652658a5e4952931c38f0182187a930c17b0369497e0cb80bd03e549760fe8883036a1ed640887b4a4ab082492a525b830e1ba4231850aa4b31bc41a4455b8a7e156a1e3c047078d193e327864d0b2d417629f81fd0a5e155a82bc72f0e6e1c5a241c69f09053e467c8905d0932415a92bd0bf1f5212648764483822a120a92ac53f0eaa155c8f58396911f0ec4306859686970e2c1a547df8bf2023c2bc8281111e200c3ef525382161212928c05b04a5493e2e785cb0e8d0b4611082d0a49b0ecc0858482a4971bc41a552498766120a923cac1063a2b52922c5b900a6177c03d88950f0721d43c15243808a021a920c3190292021a91fc3af0b8a0f8a8d4c2230b8e093a3f0d1a90fc11df605b82b885ff16f434982ff0af208e43be888e869b0e2c1a6523d87161bc41a6523b831a071291cc60d013e0a7a91bc20b01d90b2e1c782caa46b0e24106839aa467167c2ef4f53858e196e32d86570b2d0ee61d283b89e33087c04782829e273c640b481611e253c667a9815f1e310e863b483a0a463101c215841aa45f1f643c3522d9f263b8c0b09092a4571cdc39686daa4531d2c3875227807a0efe2d283be903721d440d522581f600fc24d91c1237204823d0c8750f41488e45986aaa44320743d1c8030f4545fe2c285870df91f6e2e8917e8fa316bc2e391fe8f2b1d7438e4141888e081c3a8853f0c8e0e1c05b832b10ee21f446988ad0f6e1f8446887951156487415c80dd01be19b4337827b0b76014404780310bf2166c14187dd0fb621d445f877711121f4400785790472050435a81d70e5605dc36f834ca43f1da410a839ea43b191c1c380b7056d486e06080eca4331d741cf52178e9e0e5290ac53f0ea2111c2ac51d7811e475a8d0c5a32341484e2d385f9043e023c8e782810fb21f02908d1ff0eae1d1a3f5c095050103c646187ea81d703c40ee80eaa41f04542434307870a0c1a3bfc77f1029479e1c091e6a41b00dc1dd42df805a461416f8316a3d30e043a891e923e6482e402920991a61f82903c1df03de03a2902c53f0ab206cc901c8790f63232c3d85201a35220da8ffc6ed0dd6165a8fecfe5208a096c77551fb8c0a197a128c22304a145fe111917ea3f30e243b183a0a3ef0e241d051f58c8e19ba8f9c647046a0ae221cc54d019a10e28f8c6f308ea146a8f7c0c101d547b629f820923ce15648f5c80d10ff220443f51e9870a0c748f3c2090731479637481870665158e2a38562839308541d041c7838e07640e451d38af2474c30e51e3895e03e4091422f8b4208ba8f0c5bf00aa0f528efc22d00f247763e1877f918a1dfa36ec6530d051b6636e872f0db1476e44e87c48c2f185c2ba86aca3b31c1c30e51d78062035c05451d58eda204a8e9c899118622128e8c0d10105473e10d803b046147362fb8618a3970eec30e8817113b22fc44e47758eea22e435651c98d9a053418b482b9056230c40951c79056230c3e051c58b52010425783be8cef19dc3398746a387126c07d8122a38316ac11851bf8d9a053427251bd83fa075c2ab87b711a621da8ddc12323731f1c3cfc8a50f3d46de05691b59056230c3c351b3835602ba8d8c44f0d0f1944341461f8ca60b2a045c6ef0a35022604580110111159e2a385668c371b3c36887468ad7187c2b5861a8d031a043988686a35f17dc30e51ad8ae217728d2c107020a07ca3e6c5df234a1f3221cc65d08710b261c782c88e43153432e843c8e3f1c7c39687208faf153421c477d8efa1f5a413c875104d46ae395866f11a246a646988a6903f230c415476d8eda207a8d3c81f234b230c44847d991861f628d1c82110594686384861c909f1dd4427519f8b720f4a449c5df0edf1dbc44947ed8eea1fb2410c76f104146763bc87dca33718748ccc82b11862262419c74b0cdd1f3e46287ce858b0e3c16247798ef220ca8cbc4b72325465646187cca3270eb41e35191917e1f6a8c7c0e1231b21f48c5c8ad0f29462610581c2a30f051c0a5802ca30b05240a2802c873f0e241cf5183816e037a8c0c6830b5e1a128bfc06704a545f62a4844f07f210e21cbc381072d45ee03e807f005945e60ed81e3038945de11180210b1209528bac1dd03ca0712116c21b045945ce39a872d031a0d2a8b8d0ab0cca42a28b7c05f00c607ca7e5c48d093a3f2a8b6c3a5094a0ee28b5d16b22da00c401a8f0ea2db45ac759803b1d2d45ae0198039007e3a628b4c2090729) (ReplayFast.packedGroup 6 0xfe406580c70a3211dc0164789815a177c3b787888ce302c40e98670a6471bbc990c18f25b54aa6954866ca63f156c93f8172a63b04bc0e1531b87d2109297ac75325e94c663ad92aca62f0b141658657053d4c562d6931380860edc11693118f962072987d18d0ab54c369048792a61701fc0755309a30a0c62983c0bb084d4c1637d851e8d7318cc34046498dca05ec1c185310e9a07f429f887710f21fe43d888a5066a0ccc0da81b70e221c3c8d9808f0bf21a4407c861911321f6407887bd05020b4435c8649110d4c0e22392b6a6031d9495652b38c8a4aca97fc0b725fb0e5c96280dca5f7191c97a52f981824bde14382c8a5eb4b24957866c8f6b1ed446746e9830e1ba419a52f384b60362978c2a105514bbe13d82a8a5db016c12852eb87f214628ead1d507a54ba614e834ea5234a442ac52e78b8e0942972c13f02e54b8e1078564a5c3063c28e52df83ca03a296ec17d0a561b8c28652db87f2147296cc5a725124b5e8ed861ca5ab4afc21252d387fa0282968c3f908714b3e457866ea59b0fe4965c1990df614723d6c11d03691c960b687ad10d119c619a827b059119ae33887250cd54b260fd92c78ea60e5a962c79710194b0e06082c8a5831d541cb52bf87d2106295ec6350e2d4aee0d58fa4a573030494f52b78eaa0e5c95ad1eb0ab14ace05c8424a56322ac3374f919f220eda957c80f11614ab610984590ac94aae1918392a5534a8c2ad47ab8f562032953c4630a154a962ac92a390fe22ba950c8370f254a7e32982c8a53b1974164529b8c960ae27dbcfb724ad4a667778ee709463bda94bd2170cdd4a56371850aa527155c948c711251f229443c528da42a4a2e8c680dea4df098c7f643a187120e8292fc81b0f75496e09f816e841b08348fb524180ae01640f9518f888e463c90a523183ae2222912c0dd0cda485e3cc88b0a41b194421d52058b5249d28f6c0b901bd478e7ef85a91fe147663a685310aad472e24b8f96a383194c16348019002220a8dec27b066946ce38785a30e2105061c581408fbf087c3ef519f876248c216fc38d05bd460e29f91bca2db0e948e55169871a490217fc21d05fd3d4e1c78f5291b307f490248d7844649ba46ac0392365234e2d191d891a30e048f648cb8a92497a464c54124b51df61c3877c8fa3088c3e848c58702485a461c21b24490efe1d283be91830e9490647eb8bf61faa0e4c765039122fe1d3919e917300fc8e0422f843608ba456c04123c522063ab871a8453086c114439987020e6215bc387056d0a0e10f8282850b087c1424281843e0a021fbc3a907ed21d610291828ab314fc2ac43cf874e0f3a1eac3a707a90c261c283088473087411c4237843a08da11dc21d04750ae61c382b885670e1c15943f387520fca185c38506150c161c2830486630e0c19842bb870e0aea15ac387056908ae10d822a8463086c1184867870245a21cac38107290e4e1c0839287770e941dd4811808245b21dbc3a5076d11ae1d5846a87a30e9c1e843d3874e0f4a1ebc3a707ad11a61d584688a1b150428644258a8a1092284c5410a111e6e408879a901f20444074801902220023f4c8110fd11eb640887ac8f3320443cc41d79102075a3d9c8810f6520ee440883a90072204433479791021e5a3d5c8810f55003e401800e8f97200c3e5479190061e423c2c8030f091fbe40187ee8eef21d43bb487190ea21c23c7c8750f1d214643a8850915722b44554839915a20e23f2c8ad0fc9215646088548207232c08148a591962322431c8cb10c51fee46587fa910f234c443477b91a61dea430c8d310c120de46988368ff3234c3fc47f191a61fc2446c8a5117121be452886e90bf229442f47f7914a1fda436c8bf10d9210e45f8842905f22fc417478b917e1e2a42dc8c510b5210646288408feb23143fa47bd91861ef23b5c8c30ed5212646188488e572354395488b91b21caa444c8d70e55221e468872a8af3222c2bc4885911215e23dfc8870af11ef644285788f7722342bc41d78f7a075a3dbc7bb03ad1e6e3df81d68ef71edc0eb41038f36040a007c77b001d1dde3bb800e8ee71dcc00747718ee2003a3b5c76b001d0cde1c1833686670e0c199433587060cd2285c5410a15134e2a184d289a3150c26844d58a861352213c545084d0fc61d483f087eb0ea41fa43ef87520fba236c3ab08d9155e29f85568aa714fc2a945558a7e15527e5c4a51f9549961049264a4b30e2c92c43c7875a0f1a045c54901150e8610a83a0a4a3088c928488f844a223a925c38b2495494e1d99252a42b081c90a51e78eaa479a907c69f241d47161d291c4a513169c8e75287841e158a8f2c38323c947861d391e0a3e315248f8461f871e187a942c5b1232d0b1e1c782c6859b0e3c166443d8a9a10f214cc22505310a76112829c8537089414d45178a92145a203c3b1080d10de2a68436886b153421a443b8a9a10ea18ac38d06290c661c6831886370e3418d434f87160d3a1a4c38b06910d1e1c5834684a7088c129424f8446093a12ac22304a90a7e112829e890f0ecc243448187661202126c22304990f961d783e489d3152c27444e78a96139a272c54b09c90c4e1c68312862f0e3418b42e3844e0b8a150c22505410f9e1d783e687c70ebc1f143df875e0f7a1f0c3af07c112161d9848489c3)) (q (ReplayFast.packedGroup 6 0x1cd43a086d6947f0c7c51f54bf808600dc68554bd8b1a0a82742d4691d0952ee1c6838f235209b412b94891b6e342c6b9803702be52943c0879f1b5604842558dc69b5703e407d8dab28d2370a3bfc77f077952e634786aa80f300dc1de877f00f152de15682a5296b180c150546fa8de08b2a59c38b071a0e3ca41c29b29060a62a58c783294952be08482e2a95b50d43f0877ca957095402d8278a953206434894a7911a1aaaa50c043294208b2a52c05300f5528e01f815f04ca5072a50c7c30ede5132a4fc053293b057c03d549b811e02a2a4cc58504a9525e40e87cb045d5256306809f054138ce01a822e9c631a443478e33096238c23dfc7bf0bbd524e9a585dca92317ec1f94e79806a00cc6b94e75883e39e42818e749b1b39e40d58d8ca91f035c706548d909e20929a6c5a1269a08baa45c5450176075aa44c38d071e521e2e8806704a952160af941ea907161400d8254a903169c11891db235d4f5e04893d7015951c62d6804328e151fe9af81b4a8fb0244a355333a66608c21e7c5b9079d51ee3328618a8f3135ca3bc05d07c951d604a85fb07e951ce04880aca8e308c4a37c7c928db206c1dd546b8f921e3c05646a78f8e2234353546987160e34a33c1150d3e0b8aa32c0492509518e1149461a8aa02a2a2fc38b071e4caa911c69101f2517c16880f12445517e190945d824249c4355545b88b603b2a2cd3570159515e04780aca8ab1e2c3e254538b62464aa28d1ad0c31513e2dc805307a946e601f8121237208b2a26c5b92465512e26b924ca893135ca23c5c507c9511634a810108d5510e11894418d5650fe44687c6a87b01248c9543b8d221aaaa1cc5b1078d50de1c6838f00b60932a1ac6470cd9483622a920ca8670e0c37288868fe31fc440254318ea64bf610292fc94bf50c452f8cb3088a299a52fc4470882297aa18ca69196a110c668542f844a088c163542d88fa13a29a8c69d26a150ae3728710a8530b74175538b805a49a49c55427807e08a2a12c2c905960a2c120859688bb084c22e87650acd4d4e05d9352a8471cbc39e867ea843082c0e2541f806a09942d5941d80f647768ee822ca837066437d851aa8331d5c36b528f8e9a4a3aa0bc7610dad505605e80bf0059504e3b09286a8231d6c2b252c5a58a0e62a07c4f9270150360bd86e506654e3610a938ca8171d342918558a8131d842b15339840e110c99c54078d76050c18454058a6206daa01c21107352ede2988bb6a80309947f653ffa7f64ff67f7826721f54fee771909704d23f6a9fcd185005a0b5418b53f78a5614a467753f588822d529f9c21123f14fc60d58b08963b2c6460d852516392c66291853116314fbe0a684e8a63f080c98f53ed8a462a329f5c6e325214fa61b79234a7cf06240e053e58226043c0f953e3808e021a9f0c46f09c14f7e0e2923b03160a7a9eec21123ed4f6e009801b010d4f66108876723ed48661b89218a7af14ac1fa53d5831e0ffc28e53d38786106a9e8c72d0dea1be48c08596a79f14b42799254a79b4c749d7802ca79708f416653c98cba033421d52d3818e4b4a183c143060d4f1e0df91a4a78b0cd43fdc7fb100d4dce9b983baa787180c14e53c1a4160ada91ec36b24794b0610492c0a77f48244028398a6b3221c9ac518da31a03729dec0c9048e0b2a3dbc7b701b94eee23784e4a773014411c53a18cba4e829dbc60b053d4ed63718710a71f4e3c0da53b3808a020a41cc83910f94ec61b3923aa75f062409481c2a75b04fc0eb53ab829a139a947c557251e1c3a9d4c487097d4e9e11f9316a5231d3494853a5a4d20b2a9cfd39f08de1cdc28d53a387660ec428c53a1819a0b2a183c6bb060d4e7e237851909ca10048c3539d887248e494e539b8802065c28e539787f24e5a9ccc06b01bd4a8695080dea72f1cb439893958a3a4e4e0f287d6a7231ed40db538f8f661ffa9c6c7690ac94c6e322931aa7170a24164538982fa142a9c3c1e50a391efe3b787bea70708f416382c50e7a4e0a9a3c427084a16e49a383f4a70b08f4165938383d60c629c0c46f237d4dfe2e8806707c91dce1ae8772a6fb0a1c94ec0cd25394dee05493798f2220729bbc28300a24dd63bb87dca6e7177c9b8c76f10294dbe022924100594db69478556a6d70fe420953698b9a0f9296dc6ef25b54d9e90482b4a56f082495b4f0b817a03b2268c4f1027e156c268885510f53b6e7858ecd04ba3b6a0d9c11d03654d964318878a6c701d406f5361872e06dc9afc7b310194ce605c80dca6674c441de47ed8eb64b8a3b9d339050e0e7c0ec81dd266504ee0c4818b22f504e609d813905a21fb43b9532d82f64cb29aec189031600b2996c3572659486610892188f6f462c3db535b84660c629acc8a70cd948f60c6923ca6af1e4445153558d8a1d1a9a9c64b08494d4634c8746a69f192c15b534d8bbe4d2e3b787c2a693203443f855aa66b063499a53478ef21eea9a2c05d01054d0e30582a0a68311bc28d873709c9489605b864724494cfe1ac874f072d4cf60fc933b0c930d5c324533b8a621d342ac5339850e1cb4398834d03ca4bda99bc87d1156462c43b9209016e191c8fa877d04c6037a99ac28726674bdc998c73906994cbe0bd932d8dca0cd2995c60305354ca63b292e2a64f1d3c992c3970e222294403517da2fa) (q (ReplayFast.packedGroup 6 0x1b4aa97c451018654b610880ecaa571914a69552782fa549aa94c1fd0369549e0fe81b6aa4b220c40791e69ce700fca794def9ce639d46f755238d220b42a90c5470a92332c5a88531199d363607d8d8ca967016c04151bb997213c465e4cd9807e46ec1164b5b96b62d72538ccd919da110c5384d358a0652cc69a551f883e140c658551d898a140c661551ba3b6546641387c8a93f00cca4f551789361aaaa8ac2c904a9544ea1f822ca4eb010c93a55118e661cfc2e986d4aa1f099c1164e3384d238caa37c04328dd463e103918e99f733ec5b5550d8e0e1a92a85c4930d59542640e8791293533ee67d852519f953d620f94f4aa0f1a3c3de5505903e47a2a81c603053d54061048755073247ac93254a78cc2117a987d4a710311eee00a91928ef3110c05c8207261e037a006c503075234d44188779109e1eec006846ca9ff0124a7ec5b3232553ee301863ca39f16848e754f984ce08ba6f5c5031bd553de6628441198d53d602a85bf07a553ce34793ed23852d662a4854d083e140c5ac47718ee220bc8f454f18d221ab2a77c57d053d53b68db83f4a9d71dd440c54e9815a1e343cf8124a99712d4a6554e789620f1aa72c58d090d39d62a4854d099f027c3068406899b1e7c40c83b88847010473a91c48843133c2668423084248c2a71c5470a9613faa70c54b0a92483a9f6d2710d592bf618b831905ae2be6122859695eb4fb457e8af50a622be257ec5250a562bf273ace7510394d3e05d934ea9bf483c25f54dda9a21562a6dc62f0cfd536642d8814a78302ec32593c0a9af1d4c3228205088a53569588398a9a71d44223921529a34a8c33754cf8f161dc2958d2b11015533602d8086a8db51b444a54cb8a961524a64c10b0901483e1d9920ea98f01741f052878eb64a1a5adcb5f0a462d6aa62c6fb03320d32566c35906ae2b32992c74f0dc64c92994c4572651530e1118270a97f0d9492553f5a7ea2d2a9f6ca8727da2a229b8c75f0db517769b885dca5bf076496f54bb8ec24ab2a5ac055046d52ce2ba846ca93b048c3cf878ca91f048c23688490f39522605383f1088614daa1bc7390a2d50763e592888cfb1d7c369873d0cf94fbe3778516a7af06a48dd82309a77166c69d934b04594d8606b80aea6670aa4156836105414cbe04880a8a50b1b0427f51e98122466a8edc5b900a60f4a8cdc5f707e53c662fc8f18a2ef16ec9dc47cf8f9e08b2742d32f0e9e39e63fd83949ceb1e8c0904e618d9a4fba72ac0910bee466c1f94e31807600d475047cf8f9e1f0a712c5ab0d2208b416880f10f81386699f877b1009383696b822c9c0b07ec9b04deb820237aa700c5ad008608c26fbc5ad00864cca6f5c69508d937a6a4588889bab16b402183ba9b6317e430e4daf912a206c1db4dab911a227a5f5c35917d5367e30882a69b1b140c2364d818ed61e726b9c05104b650726a3c08304dd34fe2fc88d29a6b024428183f49a5b16e42ef4d1b8b0e095244bc8970f9608aa688c22b1a1b476c30c456f9baa52242b78d0d1c0115be2b78da51baa095c1348d2c9a1b15bc6868d1b1b4a168411687c10f921f143e1881f0f1e22743b78d3b1a1a34d468d8da50ade16846a58e0d081238146888e189a7716e4692c6650bb934468d785f727ad34367128d4b03de34d4207840d1a3636942b785a11baa52241c6838f22ee088c0f38d0d286e016c023825704aa08b42c287c10f92207c3c78d11014200b46f1808f28ae349472a8e611b1a17ec08583f51cea0fca692c08f1baa52247008d251c09344668d8dd507160e3ca5982a3054202340568e19035e37da686cd35081e346c6d2856f0b420e2c1c78d1104d2523c11687c90f1e526c0548d0d011a52d2686cd1b1b4a15bc2d08dd52912351c6f48d0d1bd6014c13480d723bd34d668d8da50ade16841188d1b1b4a15bc2d087c910360eec6fd4d2da86e3442692c5fb083e0fca68dcda50076352a68bc09107e5342e0569357235d341602d93b29a03107c45f47dd8fba1e3ca2b4781817647a22b7ce1f1baa0e341c791a90b8e09b412b825500220134942856f1a1636bc6b98e7902be36ac03d87810f3e048468094bb1b61340624494528adf4a146ea838d071e46a412b826d1a0a34b42d582291b3e3754942838d071e46a469685ab1be6169c2d6856f04da341410d85c704aa013412b87c10f9234d468b8d1b1a761dac2068d010122349269ac7832939341601f8e791a0934b66968dd5071a0e3c8d4826d1a6a34fa68bc0f901f63a1468b4d359baa4a146f9838d071e171c12a804d294635f2696d285071a37541c791a904ae34b473c822d1a5a1f2440d88c11be61f1c4468d351a5a4a146ea838d071e171c12a804d2946360269acdd5071a0e3c2e38255002216c48c984890b620e346ea838f250a171c12a80111a6a0baca3484bb232534d62d8838d1baa0e3c2e38255003a00441c584eb23261aac34482e31c6134b69428dd5071a0e3c2e38255002246a412b826d1a0a00fc11687c10f921f1c42487a1103622348e28d1b0b6253048c98489096234b469a868f01f6470c356852b08d94a161c68dd5071e46a412b826d1c5636942d592852986346ca5f946ea987369401a92851c5616ac6ea838d071e46a412b822d0f92206c4608dfaa50b37541c6838f0b8e095400892852983) (ReplayFast.packedGroup 6 0xb4ca5f967d83c60c5ab3dd623097959e60118134ab7f0b6cadf49cf844a089c4e795bf135d574e08e85330e9a13ccae9565583b65952b05c4f30a5e582ab3bc371243d59d609b831aace705f40eb56718a4a05f48c152038a62480ca02566f8c0e0a6ab36c44115b94e9e2ca859305ba0b6c9d3802cab3b0d8cace565b86f6596aacec2db2b3959ae2798aa2acd313f422e566792e225bc2cb566590762032216c5c90859598e2e085f0acc3088c137565f840e110c2ad48c58b0e163432f416f823a08041ac8533118a202440687a70f6605bab2ec1db09c9596ea10818b031245ecac94149862e0c540a48250acb3065414e56578e721cc4b2740ef83d603ba9d7c0eb01da55c49d781c3008a5052b2ac1eb01d9594e22d80eaaca311c4272564f8c5e1c5a045c1e30115593627e9416ac97163c32f56498416591e061845101d9591623a83f90a2d590e2fe863cac8306341b1963f85a60d2ab1ec223044e0c52b1dc7390e621c6aae9c1f70aae21ec43c87a70f6205beae9816eac7350341ab817b271d54ee32c953aac6f1cf4b15527f85b60d2a2aac52f023a155493f816c97c70c7c5f1563588ea557ab19c7ab118958c611e962cac5713e4b15562f847a576ab16c2d7062958ae238962989ca13840a583e2ac4f2fb418f8bd8ac4b0ecc1d784e0ac47089c1d9869f0b2d58862788bfaac3f2ffc2208bf6ac3b0dc41ce4915922624542cb497b92f225ec2cb528185ae0c5a183c6bb02861ce439e88550fe60c1a82ec4f304060474940905cac371cc439e86d6ac330894111959aac2f461c273430789a60c1c23082cf0d41585604b829c8f6b1ed40da5613846609c2198c6e506614db69b6942aac2303ec66c560f86b22c6ab06c11d02e9533ea6780acac174a042aa560985a64722b03c14d0635581622b82152821580e0a184d2ac0301ac139525da4ba1562affc4470882291251dc20303fe28ea901d2030aad57f61ad95fb85c60baaafcc05d086d57de0ec851aabeb1cf439886d4abe7082caa055f188824ad610195e491b308f413841d183a22362433c755256a219aaf7c7510ab556c609e816e8aa71d442a951ddab6207ca03bd1dd00ed57b62dc934cabd7010c1de55e985d60b641bf55e7992a0c7c62f55e58ea256642ad55e38f5605c2af0c11103e5577e0cc8191090957763838c028f9f1f3ca5a55db829a0c62aecc0430459575e00e8082a96b16fca5a52d590fe20ec2ad81cf25a957560fd8359118951564318806a76b084c22c80eca72300ec0e6949aa38f00ec05581cda8aa08b20ddc17d27224ed20dcd1c707e905d60dc81cb037505c60ba81cd02e1574e0e881b4aba312bc6fb558b87c603241625233ab7a019cac54daf9b5e48caae7cc9518be0c7c57355cd832245eaae5c33905d557260318252ab8f011c04155c580b213a2ae1c45919a1570637f86acab7f06641a755bd80ce0942ad8c1e52b620b12addc06509ba0f92adcc46f097156de02d8059063545b601b916ca69308249a4442d885a019c1f155958026565203cc05300f156d6398873d0bda1b52ad9c7d5104e4782ad8c33f01364c5aad7c33f053d56b6940855aab5707ac07355a9a4ca47ac43353498eaa4d2443355a789fa117aad2c5bb26e5568e9f28486815f08f418c40ab815e000405555a180ba48fa603c443180d567e0609584ab3b06341a5559b81820b12accc87d1156199aacbc2bf0cbd36066c08122ab2b006c041559383b20794073559184160702ac7c6912409563602e83e2ab171974aa745dd8bba0eeaac4c4510cbd561e091800b0159561610580e6ab0703e4a915581857e0a6aa79c49b29e54dce2cf93729a23169c688557f89fa50229c5d42f2715509632d9424a7a31ce49e8519f8c0a467a16fc59305bd45b62d2916caafb16743554d3b807634eaa86c5a32a1934962cd8d24aaf700f41dd53d780764f5a9b0c03126c151ee2cd947aa7d7148c9f554ad8c8e52b2a50c59f294150160fe9404a5f71d4c97d52ff840a4bfaaa8c5c12aa14636103918caa4f1494a935579807608b2abbc03f0459363624a8d8caaeb00f41de548b870e522a9fbc52527ed4cd61b39334a607081c98152ab83fe4aaa8f9c38723e5552e0a4954aa2ef098c8bb4e31808638c2a16c6c5285950361ab940ca89712cca25533f83f64cfa99dc1fd2675489e1d292268fd7087c3f541c98712072245cc21b1171219e3aa8866aa731134a9c557389fa504a906c0c3241955c60ec81e501d955be2cf88c09ce7126c739556d811e17e4140556b8b520ef2ab4c3fd018e10daa87c59f0086543a9d5c6cd2755559e2e085c30e8d559610d876b0f8208a2ab1c287298955866658a65088632c2aafc18f0a3555761078560aab71cf439c86a10c9d55563799554aab301941f0555783c6076c0e15555831e11ec28d55538c0a101aaa8c5fd0b5e165aaa7c5c907c5553603081f2aa97090c18c540184d65002aa4ccd32a8f33042798ae8aa8b082c05f81f2aa8703e466c55418a9a030c0f94921840205ba48fc91f1242165aa9fc1fb040a0804512553d90da2132a9dc6550b2d54e61fc9537a72e15940ec81dd0a3a54d639c87d6a31b02dc223918d242923463aa88d0a94f02e42228645084d1da610a87690ac518668f485f7083a529c30c55338e621ce438b55318eae)))) (q (q (ReplayFast.packedGroup 6 0x7ec58856f983fa2c1ab7bc4a9077959b6b368ae6adcf4abcb735491812a52425f4cbef162e0d4c5f456f59e3e3df40d58feaa06b12a49024fb3895237da7d7c5a920693eae7d58fb3092e3eba76cc2651db15bce6fb8ee6a9eb0bbcb7082e6a3c7125c90251358b5643fa819c5a50b3e40ca885c5a10b4e16b489a51078b960942786c76d29e93c062dd825d26993bfe25996a09d7f478c2d585ad217d3af675e84af0932446275ed10b0936441a75bceff1d6e3af424b8ebe9dff3bfc25784991e193bfe780849b1dfd5bc687984af1f415bb685f90b7094e3e5a937d26f1de65bb4761526fade249bc7e856f184d2096c82653fba7f65006a008ef304ce3b0a03ccfe100f23f7ab77d257093612bc85a56ed84d2097476c56df8d1e1ab2b60ccbf195a110465e56bfa07a3b8c12d8fdaad4b3b6476182591dc50b061609532a2e3428c8b88c00858318bc16095f52d3f1704b44c5af0be159fe85d8df71fd9537656a84f31919416e66284ef15c9408e5cf8b1106a62e527e9c75129b93b6e76d902304c609a47e95023a046096c82d565b857e5a0aaf0c2272bc1591e02084af24090b061609532aa831a7cb5f5463811e518aa42c5a70459321e77790c521e63fa48498fa100a65212599cb3317d928666438a18a74f1d44a68531795060c7c59552b18ea64ac4964483990724d4a599cb1506a62f9a50cd6972d1112063a2874327ca1202454c20904022b92183c2090402248a160c7390e6218ec50c80c12a820b0401395f50e3609b41b2931685830c1c50c954101ca01f403580c1087e586431a863b0c5e4c6439893dd0c221ce431f873d0cb658c438d965b06a20d94afa86d70ba609b4acd93170582008c9cd8137029e13e426d96ed059e13ac9d38c950cd622a445387a70ff22cccb23969703ee2b5ab23d5e519422b5c08e816ca74f321c9d3554194320304183843f0c5e4c6439893dd0e72039c0fa95f50e360d44398873d0dae174c308863f2a813136626831f15a1550627593a7192a579464953a789d65b6c6348cd0a55305f42929528860f2864060863b0e721cc407595f504da0c1c013931706ca1c6a183c7310c5e57d4075873d0dae13ac50c826d2b3618ec2e9865d00fe01f406096190c6a4c649ee86110dfe1ce432d965b2c62486c0fa92a9013e104c38d939b28725194258835109f24e9c183942d99265b7c64a43078c7e5b6c66892c124aa4fd4292830710114e9e7a08fe521ba438c7ce90d90b5606ac73952a98e721cf432d802d274e1a84085942894332864317820b06f65084b23818b0312564cb2596a522f5286631787310bfa1d1439c874314321144462964b2d4a197caa8924f04e128662fe862f0c6a1cf4b4f965515fa286446296a52aa25b0250cd5712caa18bcb4f85fd2cfe18d431d93190e624f7430887450e7a4aa496d954103ea5bc42e986d709d650b411382e706a2270c31f8a192db65bbc92a542d8e621cf436b86592caa18d498c85fd0b2e50b432c807f00fa0f9427f956908f20b748bd542d89f20f1c20983fd086250b48bd56f1acaa17f4317969f0c6a1cf457e96c0addf25242928a12acff59fcac480eaaddb1ce439e86a0add71d4c1cc56e9a16e51bc7f456e78ea619b2b72cc5f0882315a8e5d1cb1f3d154e2a992a30cd55b8e100816c98d731ac18f8afaadc3042409a4a19928a26dc50c83532db55b7e2208c8aa5530d9492592a9044e54ea954c36505b6492a8f5c751255106ce0fb81b299e70824634c7550ab647ac960430799e631a457b831f060d5b761fc8436adb71d4c33496d9a55e4b1ab2cd6a10d412bf6b1e8afc95f358f40a695db25022be2925d2592cb2492a643d697040207ec5444b39990e0d541ac8b38990f321c1a98b68adaf1b940bd87b4adab1b8c0be852b0a151ed63da871090034cec400932cad6f5adc17756a98e8a1d0c30382a12d52025c0f956d38886322ab68c37905595b3e3199686ad9b089415256cb80aa08e2b64c131038d1eb629987acad8f076c2b14a31840207dc51856c586c20d325a1c52316855b0e104855a857709ec15d56c184f209c402d91dcabc3578401656bf822a1212b5ed68509d15aee1b6839cad73045c17556b786c257eab5ac7390e7a0d84b3ec2d32cfa0d2aa37c5ad28dd1e561ba8794ad6707642b25111821612e27e1c1db06313c1e7838fc322215ac62fc8d10ad5f595418d56ad86ee049c0e0566dacda2b929b6c53126d91ff645587fcabc31d143a1810d2bc15aae1bb82acab9b0654ae643958ea60e52b54c09b2d255a9e113811122f55a962c585910cbd5a7e1d7969ead472d14639835719515a860858134860b04f41824b3586aa2cd21f3c5c907cd5a7e1d8964b2d3b030c21b4c8582f63212b4dc0bf00d1477e01a91dead3311cc2725697841207f41018a80ad2b552c9fc56938c0e0a82b48c5250a5e32ea7e1c15f1f85159e1098566ad1f17241ef55ab83b656aab40c57b2d015a366558b4706ae31d2599cb3323ca2d0a652cb490a4a3292b45c13f027a316ab0bd6252c2d03be0ed80eead132b5c0fb8b44ad0f089415456818afa197a23cc7390e7a164c35084790059592e2c4964aa3bb1d1439c87430e625a028cfd19f08310b063a28743057e0b048ee568580c20f8ab41c60705395a069278254acff17042e58276a97f) (ReplayFast.packedGroup 6 0x32e4bcf8d2690bb35341e385431a0e5e7c7328d27197220fc3b6944f10ba394a683c3c7106220b44378841197234dc1e385410a7e14dc0d58cdda87a341a65cc5450a7e35a21fbc5410a7e12dc25883f7109a5e9c6af8e7f1cca3644bcf81ab106221bc29b43f78a8a15042a1853f105e21b465c8d671ab2350c29b83f107ee06b40468d491aa20a8c9e1950308724b2c67184f719b932e6436882f0a8214fcbcf8e6f2f3a362242ec4d7197121667138e2d0a8214fc2068e5d09120f4442c885d103e212443697a71a9a5e7c7378e650a6e12d40d58d889cbb0f1471685450a7e397424f8d671cde5e7c41688410896035c1e38d369cbb0f142a2853f07a2216442e881f1086112c6a6979f01ae0f1c6934e578ec2157a6e5c76d10920f3cbd38e569ad3035c225485b90821122428c85b116917ee42888ba87ef15142a080950bf60fda69cc75b0abd1a0633285450a7e112442387cb1c650f16bd7868107891b4e36086d28d0316c42d98d69087e1a043328d389ad316cc7134d398a8a150429f8cb519a254e46664539803a04d21e8c5430a7e13d21e2d7af1c5a16c46e58d69007616cc74985450a82150c29f83c1078a3a040ce8e910e0e14e443588730eda1e443e580ad26c202acb9180071a72034412b83d12e6e3972740c43f1ad23a4c2a285411d22105ca9e8e812f622d2c1fc8b50af6306acb508d9aaf5f5ebc6fe4d838a8a14fc332953d0892392441f88450eda21bc1e797a31c8612b424f8d8328963932bd7d7af1c595e6e2a2853f2f355ebe2cc97ab103a1f2c7008da6af5b15042a18cc2af5737541db84a91b915ea62a28543195d53662a1853f09460edca6c84f4af3f15142a0979eaa4703e41799522af47150429f97a2af4f15042a1868f08d15de62a2853f08965de41db553d8a82150c34784932f4e54f423457a78a8214fc38384930a695e961098082af471c1c29a43cf8a8a150c1e757a184ce55dabcfc09107e15e760d58536af3719942245799821600b2141c4891bed024e3ec8093050605fc3b546958d2a0b42bcbc75d07395e562fb83f4af2714c41ac9302af231d442ac48678412219abc7c38d0d861d1abc3c0672f0d5e361bd871eaf1717ac2f28596af131b0436a516fa2de0952bc3c5d107c55e1636484e6af070d049db577d8ca6187cbbe82c6a88716aca21538f82f64e3c996578180360314129861e8d2f1a6c34b8746a003124c800577f892e409abbec0c5053d5dee2e38252aef3210c40b577788ae1a12b22c6f32c895dd6378834eaee71d7c36e529b81764a6abb8c35925515dbe32582350ef95db635f86bd0b2d5dae323877caed31914222866caecb0814bb25767840a01d4bb2d2c501bd1eae3d596eaaec31d44bb057638eae1c5abb0c207088e156a26fc4df00ca0f92bafc6c109cd5d7609681c6ae3743cc87c849d217d4136b8d904d04ce09847e8575b8c02101abacc5c704dd5d5e322864718715d5684a90990e0e426aba9d37f05961974b475751889a4f22ba7d42f005a49a402d82caae9b005c00f8084ae970814b7e574987620eb420c5747840a0e5aba2d2c501b95d0e2268438ae23164c2ca942900595bc60308434addb5c44b7896ecae831914b7e573f92de25c401656858b0e5a12b82d705217243e42578fa2ae7b15ec2c2863cae77021402b805d08755ce62229430ae37425cb8d8fda80c30f9403087d6ae6f017404256ad86fa18ec38f559183ba0794ac896ad025a5052b9ac5ff0c795cce39c872d0cfd5cc62f585e523fd54469a7935310761f9a710d5111c4104963af8684823f0494001811eae5f17142f84b0586aa2c12b96c1ab035e3e5295dd2bb1e915cae1b6921e958f0c8c18e8ac6ad472c1c5d18357171d2dae1aa8b6a96732ce4b514cfd857e441a67bc7510e9a32aa5b3ccf719fa14ac5b35729978214ac588572799a6324c1ac8b529ce716ac739557b8b4a55ea7eac6071fa940ce2d69032946307fc51856518d8a5942b92c6ef0a3958763ae961ca5031b1c94056318d8e58c2b17c6c32c5d56fe37a95bea60f192c98355818c0e5602b91c5a72af158d63799634ab3b1bd4ace57218dde4b82aedc6cd2bb556f62e895bca7ab1bdc9ea44218a8a10829cfd3a3273d04e609e8138a2fb4e8c8be55c58e721cc4b4f8718a74f0174ae25233a74e57ba826d04d04b23fb22e5c5cb24655c7e12c8b74ad3f19ccb4f571d99a233342928b54ae37097481e5311a132422479b8fdb0b4a5c6c9889288ae370eec6ea803d1e415c661098564aa1300f4a8483baae2f005400e8086ae2b017404357138b8216c42f84c0b954e303c2788c0aae235bb425184a51f512aa627684f3155125ee2cb891512f613c44ba570f802e007c043570d888227aab85c05d2a9d5c262e0865e88631724218958ca20f016c883570783c6146ab77d21b220d563e0d581230016029a92bc03d2b1d472eb7791cb24ad5c16b828fa909523e5ab82c4ad095642fab81c5cb049d5b9e14396c4ac3f314c1908ad6a54b1d44952866cab335b9cb7555978266012a829c7512b3215627eac5cb2b2d3bf6b0f8c009dbb168402991de9dab3b747fc8fd51da93b7677e8fd504b23b7277ecefd04b6414a7eac26504be3f52b80c13d2c1707f408e960aadff2e945d68441175d5bf6b7392c6adf30824b7c56fb973e)) (q (ReplayFast.packedGroup 6 0x52dabcec44117495e6e22895a0a52314c40fe9290af331d5c36a57978b9a1b04a3b43418c160d04150568d8bfa17fc3a34c898c7218a42cb4c0786ee071a5b5c5fd0c064b0a59dd68d16d62cec1ac8c8896d70d4c5b54a499492301c60e44a5894a4c52b4cc1472e6d026604b80990c1d442e3609698a0671cf439886daa00f442c81990070b364012bbcc37324695d6e10980ecae730fec307537ba44e00f49bd57378d8213928cec60323395cb615193c2adbf01041dd56798eb21a12b39c72f0e7a1a128ced5030536025c16547eba92246743f553fda7fa51ba1f3c65107cd597606082caac0f030c32884550fad558e0fe85250ab149ee93d811eaa6f2dd45218075154554d636696068fbb1f7478c551382d25292a6cc05307561db43b58467289d53462f5976ca963094c8d4805f0591523e3479442a8bb10a41f1545ba9621f228edc41d23b5466611e82ca884b02e40fd83810a8a5baca6b880d2ce6202c455880d10761e5c3a982052ed2191405c859b084a03742fb80a30c3a4664bca52c986a64b229ebc31f2b3106de0bd8357036d06ee29581baa5e3004c97853558a964d529e2c20b28b54e56400843f01d94e4e9a882e2a713115c3415387888a5bf29b2c0c127694c1634780fb28b9064e0c984770a314a862d58230a51f0d84ab141cf81f64f5c2b6948e81c30114bcc40db81b6073c070527f870a04f43cd51d18942127c7d44faf83c60d2a702c74f02fa14ac7024fab81725ce276cc0b92542529a286c55926ca143275ec353259205ec9e24e938ec60e72748c76707393a2e37a927e9d130dd4bcb4e81ae0646a43424e7f84b2096c7714e7b9db240f272ec6470ea25d8422394d09cb73af47d54e17aa82398234ac3772841040608086949c2b16841154e038bd217b42cb4dcb88265d6c20d4db9aa820b9a6d9c59f1f5d366e9d595bd2bb5366636183168cff193c33f4d958b4e3434b914d918546517a6c1c75f0d0535d61008205145d35a6b968f11035a3ce26b3c21f011e1daa6b1c54b0a9a329a6afd37b118135662d595132dbd354607d849b1a931a3c2364d438b4209a4719934b1a593476ade80cd2f0d344e29881fd251d232629388c89a0f14a49c44cf183b647da431c6c109c1214e43188529973564491b4ca78b8a0f7a635c1971971233e10985608d030fe49ca4405908e165c202851c8a6f233c407839688f71714a3b43cf98d6329a1e2c43f0d0211ec2af83c5087e1a04689847b1a861cbc68e8d071c5a151429b8cac878b10fc3408d1308f6350c3978d1d1a0e0f3c1e28e2d0a8a464c00880490ac2076c273923f19e232b268ecd1d2775350e2a28543195e341e23d95391a2533c674584a71b3532e60c9802c8a6f32e42518536997332e4726447b8a8a14fc6598d130d020f1429f843f19e20ecc683847b13ca54ec6a183d9108e165c20293949a8754ec21a843b080a07acbc2859699e3344c1fc843f19e2344a28fc1e303d654d428f4d3787f21f5a698c5a90d5534862b086c12cb934760ed85609a27185c340843f1cad337602296a090b71b04a0b468190b6150429f8ccb19ba1a0421f8cff10b6344c2a1853f09ae3312689ccdd0d0210fc6784d078a8614fc6624cff886a10dc39c938699e3145c28c8739272533762a2853f10b632ca42ec1992609212e3ad884a90b713ecbd68681087e54dc27d97a890975accb9248478de61bdc2cb4845a8ee4b7a340c5430a8a1a041fc8caf09f6151429f868107f232ca421c7592c9d2106061843a8d035eb42a0853f09f6332a30bc5410a7e332a219c017005204d21fbc0132cf10f462e186c50b2d0f3e1e883cf07ee199471685450a7e10cc30b8489096239fcbd3885b1095185e1e7843307ee0f1442e443387ee199471683c50a8a14fc21986810892211443797a3091212b48c980491ae910ce1e28e2d0866122425683c719b910ce716859d07ee199438397a310de21c444f88bb0c2d0f3e71683f70866393c71683f7086654f472483cf07a219942a2853f1b0611242c3884728f21f2c68e8e331b650f3e71683f7086619942a2853f079e210472143cf87ee19941e285450a7e210c1e38449107e1db41e78d210d0236e2421c3d107ee199471685450a7e12242588dcb107e1122420c3cf1046210c22443d19c5a0fdc2198665078a151429f8e170892211442f83d10912127c420885d878e34dc3408dc890830f4429bc49f1c9d112e02484b5232510ce2ce979b10822054bd543f787ee10fc209853707ee38b42ce844b10ba0edc409876d079e380c7168d4d0b3a5de406b8d130b3a0edc40988492f4e385467f843290bb0fdc6fe443380ba150429e85430a7e135ca3c94c70b0e0fe42198cf1090e4f9400a97a4889737f42ce85450a7e12a42578d671b3200f41dd8813102a1db442083cf10ba112c72d804500ba474265cc4a91d11216602293448a6f385c1fb8e2d0b3a53646fe43f7878a38b42a0853f10b2389c20683f71ac63a24734979f106220b4427886f108232e469883c7091214dcbd381ab1cf612d46ca43f7878a38b41fb84891a8620fc40f8d492f3e359c2568d069a93122473784ad287a36226a1c3c507ee12241e38e2d10ba12b46838cb919b9341ea1e8d4290bb359c65c8d3687ef0f14716843f07ee0f1c42e97a710962134420882f1a9a) (q (ReplayFast.packedGroup 6 0x271c3b196bb12e10aee482831f133e118c3618865120a0c8c1c083b3076221741d797ad05a652fc09b81e303d65f844ae823d0576134cbff88e5087a23f439187e291cb5eb40f182d3004e163c4de47e3923e27e44fe96711279134ea5d97ad03d60ebc1d88fb511f9114e1d783b108a50aee2318905064621944ae82bb297623e215dc32b243e0b4cbf0823d04665eb40f181370d8652fc1c0832b123e134c48888eb1212148c32588f324ca239443b836324120aec1a344d38d8652fc16997e1047a5eb40f1813707660ec442e83af1cc2282c10084d3143e1c8c4c689468e47009c2c78363068e1a5414e44d38d8652fcbff891f09a65fecb6144d385a65f8411e97ad03c6220c40784d306c20b9a269c0270b1e0a741a383512581118e482832311de26541d983af1cc2219448289e105a65f8411997ad026e1b0ca5f820107020ecc1d8885d123e118cbff84d32cbe21dc904929b131e59c4495836305cd134e36194bf2f5a04dc1d983b110ba0ebc7308a0b1422287c4c6894706c65f22231c98b0d86593416997e104665eb409b94bf07660ec442e929b0fc6482442a880508c6268cba34463923e1c8c3a784d3142e118c504499784660ae24cac027075e0ec4bd682d303c607acbf089d92f7e10f24c6c38102fa3862432c865120a260618f899e92bf0d8414382a492a7082c90d4865920a0c7c100832310ca23be16997e1047a2572432c8ef0d86254ca5f886492a702c4013858f075e0ec405b80b9131a5eb416989f290cb23bc36180b1132a21943af915912a602ec486895e92a71d7c4a9890d8bde1b52432c8ef0162009c2c783af076226044cb88eb121a458cbd682d310ca27ce0f1843d137b1ce4b5a92e8932f23bc6f488c9131621963a786c303a60ecc1d8885d017627f44fc89f72f5a0b4cb2681e32fc227cc119852708c64a5443288690fca203c15a839704f60d441a34995804e265c48880bb2f5a0b4c50281e330165f824c0c8ef004e26f44c089952f5a0b4c05d81e32fc22804c05d1992f7f1ce4b5a965b069d26f636180b1123e0ebc1d888eb137a495405d835111fa5efcb3e498191de0ecc1d8885d1302263c29182d3123e49544d1c35105cd260605d864707660ec442e891f2f5a0b4c0f197e1046637a44fc852324ca495443b835124120d1c13d82b491df260405b80bb11de37a44d148f3923e2444bed88f2b0131b0c18c58078e9a155a482c9c706b63a4a1b5c6f10eb60dac38d48f387620ecc482885d11e526e61c389b8aff710fcbfd57c3af862762bfbd09b2122125c84457f18e6e1c6ab01c2c10d052326bfb97f11319214eb0188531191601610096eaaff70eb41d88412ac07118cb0151638c8a191c47e916311d55fde322864b13295fce7ad8f6d092e3dda8d3d1a71a595f4e223866cac4b0b04b2e55ad86e21c6aa92d5252d854e1e10195aca4c323e4221844713b25f0c4f75199875e0ec4bfd498387060e1c4c14fcb840e4a2a7dcc0c12331282e2a1854114153ed622684369bd30ebc1d897d2941b0d5c93049f7875e0ecc4d18e6113ed281e0c092949373192c6f4491f89d6589448f493f8c8a4e1a48fc4eb2fe65fdc506941309d626e4bfb893f0b1e16242c08593123e00ac1d680190766281c09a811d1f963ee42458fb4afef13ac4dc97f6b00717bc13a5801875e0ec421f84412d3a2762bffc7550e9e287abfecfdb28de4222bfdc0c308795fe63a9866eafef246c27789deafeb11043229052a8ff51fcba357f393c213c448d57f18c8e2802bf7c6c30dad5fb60fd817d03695fae371874f0e1d5fa61329314afcf1feca0657e583d21d1abf1cfe904b24122aecd5d9092e5102bf0c6c306295f7e31985f0905720ac8f457dd9f221aaabedc74d2ce105060a08447266d480e3a692029f5f0b4c18a83130e6e3ebabeccfe91dde0eb4bec8257216e0ecc87290f3092e4c52becc95d2126097c824926711c20c8c48d57d78b5a08b2beac7370e5a1b5ab65c5bf2d9526f6298852313795f0e22783af07625f0abe9c4512d39114e229969cafa313fc94284e8ae930b0496148e191c25cfe9f989c6a74707fc9b1531f827e13c498f521f87620ecc4d8885d13c5288e308866c943707641cf48e191c223e24dec8e52f822412470c9c727d223844e349b9875a0ecc25c49b38ec65aea470c9392e92238431989438056008401380192e7d2386be883b1075a104c21f97490c22458c2c0858f0c7a1dcc1b681f9243e4e8c47089b3143e26e44a18357214d26cebe989b3140a27e41ab93ea91c30e8c51188e1137a4cf450d53a387620ecc9d1851703b21cb41cf57d38c8a4a942988525142d5f461b897490c5e0ec41d6841322c6487c22f57cf8c8a47aabe6c6492675250e4a1852b0a6228424a1c9470a46250abe5c287055558963609624af930b4c1734d3989fa34e2be3c6c109f65892be2c3572855458e32e83af0762033421e5159875e0ec4328843ca25b4564896849722c55f0e3288434af83063c9d157bf8e7210f2bded339261a4d3a390c0cd0e415eee361831703b647e233fc57b0b0e179433f57b9ab960bba68ecd1d05915ede59e8c97100231b2bdac7fb2ba95ece9bf93a1298d553e9d0954f05955ec63a3850f2f555ebe2289786af5b0b4c6cc57ab8d2e1212bd4c3190b9a1b34a3b57a585a6) (ReplayFast.packedGroup 6 0x1d54b6149e380764a824f0c5a12f41277e1048d7493b30814b7549cf89f634824e3c75519ed26f61e28e0e9363006415788f924d126b601c958e93570d5cb6b49a783fa49724d1c74d26d911e62ca84788aab161cb3d422183ee155209cc2210271267e01d94628f5b07dc3d649998b0e58da4cbc5872c55265632295f085bf1b1c16f498f8c765b424c5c2691db9261e35e941684fb09f47e88fdb04be3b0a4c1d6cf11dd260600c8227044654d42ca85830b22162c4bd47e581861f5a395c22320990c063f387e503ae0c043954971a582482c15c49478a7e23e41c3822704461d54960880d100a075c4a388868fc3191c3a8921d0fc25f4a4a0c9410a6225c24a0c9410a4625124b8c52b141d25a636f86e30dca273a4aec805241220341c380b7040a1df418181d692331d3cba3933f11c50bfe19982ff06690c1e18389d1040624624a3c6b12ce9250e00f8223002e351a1cfc1db073d0bfe13f82fe927f089c173493d844e088cbf049398ea2191494b9338925b132448042f58dca08241c2853f02f64cec298887710ce1fe43bd82f506650bf61138223026e0bf41898966925702e4bb24921a6064adc22088fa923f14c495b491b8ba64ac2488c20908824a92486c4fd0abd2426102893e920b0d54ba348fd86465d9a47cc98711d7088c11296192382007c1118017010623ac479c5830446162c13785f091df16542c185910b16599a429c6bb10a523ae937827312b12396308968691c30ddcb6648df844e08941b49258919310fc20b486586f2089431d82a690bb089c175485789fa12ea231c19908c51fd6113822506ca49623f1c20f03851f4e0fb940d0a621ffcb1c887f02c6601a3dcc7370e5e0d6c50d834a8f57006465c47a58b8e09b4928477789ae4dfa391c4f92ebd1c466698b530a56332a35bc5ad1b65164e7d091d11f45163e02380848b13006437a86f92f15123e251848f2251122e24f849d091644aa2c0c5290a6614bc67c44d39ad2491a233c1fd03f607e452e4463844e089437d834e88a707ec0fc88f4876714c438841cf8352073a1d6c15f02c63bba0c1c75329a9009e10087ab1241006600c83ad004e42241d9909104ae426c75f81831fb51086223922480431d54a924019804200640438027075a0ecc84890891dc6426c01b868f23c50ec66789808875f09b42f842bb8d1e010c26940718d865e62015c43d08bd009e48d8071004e2574191973e804f01c4013802b260227ba081c45901d500ae03893f3138e080418f802708a65f1c1d782bb1362267c4f089d9020604fc3228187131602eca4587e7057208cc1374027923e01c415d85930056108401382e30762080cc0095ef10f21ec49f989c7063e26644b482e705d60d441bc8377022e26b4496817b0a6254a2013c07127e6271c191895d075e09e4038842105760ebc9f989c70402279cc00891f004e163c2e9894304de08f415095ef10fa22ac634866b06a2367a210c07127e6118c4e3832312ba1b0c4f7875f12190ec603889a7063e5cfa1d7c07127e6271c18f82bb0b2600ac0108019010e250c2338271075e0ec446c82e313561d7c95c927905460b9a1d8c0210b12095436186d50ebe27ba1d7c467057601c42c0876104264d941d7843f0ac90ebe22997c70ec2151c9f989c70ea6198400c8021010e09c4119856f04020e042c483af07620ecc12a964b0d861d1c36f845921b2430486689b113c2040c21089d88b03119c4a180190042021c4f382bb00e24fcc4e3891f0ea6198410080270b1e260436188d90daa0a843989199119260042ad887d115616041a88a23054d160648f8c6888cf250c00c8021010e01c49f989c7063e01ac15d85ef04da27bc2338753123e08044d8899f13ce6004bf098090ab6040c167813710f621dc3d387f92dc6045c177835106f20ccc37289f088cf01c49f989c7063e0064010808704da267cc0481eb276911963238996874702e4221928b2cbd0cb67f294a1216509f673f8e7a80e300842c085890032020c038827d24ce25741918321138e0cb42f8926e865b1d7c8fb81db3012267a13ec07111c20c8c4ae407180420064041807111c20c7c4cf8187847a09ba038c91f0042006404182bb075e0ecc4c184631cc201c44d888f91316278408181ff016e150c09f877b0f4a1e4c0b6818713ce498406f4187822e247cbec83ad076613f475b89de83071a3caec417f90ea4c343be41658fea1f0a038c98b00e208cc0ab8165075e0ecc2318e610576260c4d888f913c202dc2a1817f13de040c0eb87e725365f0a0bfc0b70c8e0ae43f381d70207061c0bd89e32f8224e2038c15702ca057c23183af0766398417880270576163c150898304ae247c010801901065f64c0497e103b60b3c47c806d00e226c44c588df13c202dc2a182770ba617bc0bf89ef0c8e39744f384fd13be11940c1827d23f2040c19689c683070eb41d783b320e641c424b907482ff02dc46f8257123e0e8c2e985ef13de191c72e89e709fa1194b6585bf0faa1f4c41387f707a60c9422297f9115e075c0bf81830eed11964ef802b075a00641d982b91f1a1f9c09a81d72f82061c4f1432da7721adc26a8857101e1e6c19692c68207150c1d183ad075e1f543e991950eee22343e0817f04521ee40818fff2022119c2328d3089a7125ca2144639302))))) (q (q (q (ReplayFast.packedGroup 6 0x224c41646318ffe24fc1a888f9070e086401882630fba515c37287871112024c17f45bd8c26081c43f87971076502c06f80dd00624acc04894ec88c724fc49d89c906e625ca1c9c8f9001e191c0e480b70ea214fc49f8351070e5e4cba5943112424b044b886150e062034402880b110e1e5c90488ab0b7a21d490e89f90062098c047878883930e4c47c82fd001e0724323893f06a2118c498974b0c225a1c4944463927e0ddc477439383920e8449f894506e625e217ec1c911c6238447441c991f2003c32381c905fa23ec47888e908c6243c3a5839302f623e405d8545127e0d44113822308a623d41cb880d100a522c9049433026e0ae43588303063623b2231c86511d10bf6477893f06da270c49f800f06a223e432388e52e9507263c288ee801f24fc0e489eb001e0bf4411846306c226da231c93f11ba118c1b6893f06c226ba231c93f06a24adc298852508c626fc4da87590c6227ca231c46311be285246ec93f06a224bc65c846306ba252c4988941256d208e17e800f0392208c4bc893511ba24fc1a88525256e25b2411c2fd104523764b5846312ed208e49f835b12d51e161b0893e85fb0bf4b6789ea87270e4450d42fd801e072447482fd12f2086449488dd26790bf60e48979001e072417e8973127e0d4447c892912da1d5467992c1256e4bfc4c0880d100a149405289670f2e20ec904830110e90bf6508893e801f24fc1b789eb039224fc1a888f9001e23ec48388f50a8a192c3aa8cf325824adc406880510764d4c98383e905fa243c296852311fe240c0c784630a3223c4237892d28650bf649f837d11d1003e49f82fd0f0a003c50e837d12f1003e49f800f14060df44b9400f91f224fc1a8875525fe4b04406879710ea00c4402920910764adc679819d0c964d4c983934f2536024400785050725003e02983a9127e0d44960880f0eaa081c29f88f9016e0e1c10c888b099247844148823001e20bca3a8181128e25744ce4785927e27541be896c85fb0bf44f289c30e9a067449f835111f2089c1118cf325824adc97f880d100a148c3cb883b241221d41c989a12a6a247427889f4872700c447c9353269e02548db9474865f1e4405642fd927e0d4447c82fd13a227ec3a79747101a20143cb920910ea5dbc03589610446600a17ec8f9127e0d443a682fd19e64b0495b92ff101a201429187971076482443a803113ae0c069a99307269e4a6cbb79475106a20b43c28821294a13c48f042fd927e272417e89af06ce25b217ec8f90c9625a43a682070a7e02dc1c382270446089417e8955046a5dbc81b903b065e0c0217ec74d040e089c2f782fd0ab214b44e6813105d50bf6111887d231658048f641c9a41607244ff82fd1442252449f88e71426118c4dd86e502f6242c1c989d29217242c4a481f911f2192c2a2893f06a20e1c11382230e9e246440688052916221c09b86b112ba0c6c4d448e7921625240fc893f06a21b8c29588e713a64c9c308968712f9239e49f839386da25f217ec1c910ca25f20e4d20b127e07241bc893f06a223e41c38227044a115c31788e9125225cc05b81f90a8a5814a08896d082e076448983e92eea4d4c4b5883d02f6203c3cc879b0726055c43a41c98446072417e974d23fa239a17ec1c9244a23a20e4d20b243e07249128457127e0dfc23188f9016e089c11189bd208a42044bb892912fe25b417e81f91319489612b822508ae18cc8338fe52d62438290fd6cf243d47f622b91fca43f5d3422b822323fa253a908c273129d482e99489ea982b063c8c44c0b8b5e18f2554cc0b15522ab42778c1480cb0194aa646fb83321bec1b0963ea4071d74ad651ff841644ac0e151e3813e183414e51c1819600b2045c46f01164eea2c7c05d0b1d466622382072519461e2d582672afa50fc115518581f611b2034c58b0b8e1714034802c991304f49c345e389ee158c0ed93ba88ef11dc01645e1ab665b2a1d7c5c7075d15a62f185690bc1006600c8c888cff006433f517b80324e928b1c01929a1038600c80e09c070064701440580321012423c019108d0f4600c83d098d70064635515980325d3a895c01926b944a600c9590a2170064b98507580325db2839c019261141c600c978aa0230064af0497b803225ea57ec01915f92be600c8af89fff0064ae6413b803204ea7dac0192d293e3600c96a69ea70064a9d4edd80324eba75bc0192ab539fe00c95509cf700649c54e1980325052707c0192849381600c93f89bd300649e6465b8032196a6d9c01927a1367e00c936e91af006446b464f8032193a6bac0191ea51f4600c87d09ad300649084d47803247fa698c0192309348600c918699f300648bd402d803200b22cbc0190b2d33deab880a091ab1c1c2b548a391aa1c1c3c68791111a228c3568cf18aea234a65cc93f11be0df44974c699a7e36aca864a23807e287e3489442943724fc1b688f4942f13e436b4a1186e225fa493c93f122a0de449349158b2a160c2c8858b1229283e4eb970d13c9282e01e8f2a94131ce43424a0583ce5f92500c2270627088c18949a383fa268a2aac57f0aa927f60fe9202844313cc11049058e9e2412247c49f091d27e632397f8877300f41dc49f786b238124f9c6ef0e2d265e35e899685bf165416f490d8ec224324f8c0432fad27be27c910a93cf) (ReplayFast.packedGroup 6 0x9946ec8d230f4a016c18b924329bd1ad66d48dd704b21ad2411c4c50e565234a2247ff8e661cfc36b47f58e761cccb2747e99a821c1c69e470383861c0a3f0c5c70be11f76669850715d11ee60ce87028f6f539420347ab8b0a4bb23ccc4c909120edc40c888d103a1e8c34888ad0d5a067437f87028f1306ac54347878a462c3a395c4c523c11c0e2a385490e225484292852316ad1b9e01d94428d6b13242448ebf1b524c4c6ff46318356107c5a545e1af2a002c6a445bd8b5653c2229c7330e761c5c26485470a96114c6ce94cb096e3a0c74684c50c6216f2229c4c9074e086c399873b0e2e15242d38453096e12c46d08d791b261c1c2df868f199e364c2818d8b1cea17846bd44538e661cec38b85470a96114c6d08e8f299616f474384c50c6318c42918cc48c63152c2a48cc288a70e9c2a487070b7a377c6cb85bf299639f43478ccf08a639d46f685e18bf2474a2dec5470a9616f467a850715e516f62a38cd309e22ba2285c68f0d223714a708dac87d70fac5ab450789e23322181c30319ad14162d4927489931ccc39f94e30dad126660985231819118e29685211835114e73585031cf9108638394f287db1214375871a87d72cd459e43c5959a29fc1aa8a808767196c8bd43a3831e45f41e1936a873f1ee4b3e83170e5a0e7a1c9c6230c5a165a1bac54905821d5c37787170e8e0dce312863520e90c0e221844519d90c061bb87aa85ff09c404442fda89e09ac8d342b382be4c1213fc0fb093211aa040c5a909521c1ca7583be801f0bf4007827f05660bf400b8257003e088c04096a4856701d448a427f85fa095c2c1858b2d0e5f7c395425b8c8e5b6a007c25b127e0d4448788e914360d841bb874f123223c44718807114a2394007425b90ca096c49f837b1251096e49f837906e21fd4229825b02f625aa12dc93f06f223a437f893f06f21fd41808797002e0bf412b88f9003e088c05b896b0606096c48a807501023b0a12dc93f06f21bfc17f8805241223e405b822304b60acc3be827f0c8e4b644be862f209d096e47c80b70f2e0e1c1138223046a096c48a896701be54d41e293ad12e90c0e78f92f31e650c0617e880d11d20bfe49f835105fe4aac49342ff927e28444b6400f8dca003c49f835107665f14483852b2a72240a17ec94312b108663c3945683931b0436b40dd8ea219ba04ac0b72331003e4c189eb001e23dc22289d6801f24fc1a888f9001e191c0e4809505fa02dc06e82192e964b044b8880d100a202c3cb9209115621d490e89f90bf2166c2dd826308c6187206ec207016e1d4429f8647107a20dc3f48799114e487415c80df01ba50d43378051006217e42cd82630c3a226445087d9232a1e0c3c78f1922ee01eca2b817b24fd0866007809505fa0dcc0e4820711f21d4429f86472566529c1808219254a47ac28285070725086647c842107d60fb41d480b704320bfc90a9199231a54ac43b803100a6166c2dc88610c3a474c44c86e70126536428542ff91f2108410385250a0a141c17f933906ea462c43e95ee85ff0ea410388f9016e1d4429f8647127e0d441c383031cba57bc1d1859b10ee4cdc018805324121fe444387dd05fe0ae2181c3c90ea214fc47c8647070e089c11184eb0b7a19bc8d588af114e1ac4264948b241204dc18182b88b7b174c2cd85b90e5646bc231c893113510861f68207016e1d44323921d2f7a1f9c904887f0f2e229cab180df286a19bc018859b1a150e4e27583c911f2191c1c38227044652b43369359115e1ac4264948b026e0c0e181831b09ce26921bac20711f202dc3a8853f0c8e0e1c99c89390f6e1e4c2e984cb2412221c39582b906061782180c2fd001e02541b992b3039223e405b87510c8e0c043f388af243a0ae4a1a866f0b76174c2cd878886e70dcc49f430191f224fc1808373940627241ba89728603081c05b879701ba037c3a8887f0ab25d8429f83872566529c0488301099613b40eb81a50a7621ac40f979528ea1f82180c0b70c8e0c044539209243a0ae4a3a91a323c10c0632394350cde5e548d1944e812b003c0e487510a7e23e4323893f06a20e1c04a88fb0602248467992c104125bf429685230e0613ac406880511fe240c443883b0d624c1c1e484c927c22402180ca1b11d1025600781c90ea223e4323893f06a202dc1038393012a19b48f5842127d622bc45387971076482406f803106020dcc9d191f3127a245a180c8f9139224f4180899a86e70724103800f0ea223e41c98095084202dc323866d115e1e5c06f8031114e482441d92a50a6224fc1a893eb23d60dcc2a788f908c62604180896686e7081c3a888f9012a108405b86470cda22bc3cb80df0062229c904883b254a14c449f835127d647aca56854f0a7e0dcc46e84632866529c18084c90bc1025604a861111f214c405b919900d6191ca6985d3040e1d4499d933704465a1c908409591f2191c05b875108c616f496788f9016e191c10385bd0fce0ae490e86130c2a1d4429f82230ba6025441e879901be0374035826300a218c413988da812b23e405b86470b7a1f9c15c921d0c2618543a8853f070e086495994a70752025402a87ff04c618c499c918d0f26148c3818887268e1ad435985e08fff23e43f3921d256602dc32382b90b76174c30a91990a461e2639594750f0b)) (q (ReplayFast.packedGroup 6 0x1d5c4938ff11fde3fac7f48707183e141c5584927924e24a448e84ed011e4192494d04f2e3e4262493cf332e3e3cda490c5c30dad247604884ec910b086c38385790bee4b647a1482f9fe23f8c7f78fd11fd63f9c2f0c21d0af3168c2fb83a90a061a3c4428579105e213c2f0491998d610040504917a04206ac793491588021462487c5510e21242e298852316a124060ca8191005902162d8890b008e24042048451087a032c042490b8ca2598a2edc5730bb51a1e3b7856888ab1154343483990724cea483c0c7017a117a481d4c52a812406420973a91ff2ebc51c8bad10825e721e8c3d12c2d0e7e169835b073d0a4e149819526620b2247dc5af2e5d23de031805f03e523d601c81ab238523c6257931491df576c24148ad895e22b4910956a8b97172c68e95bc86bf1bc41af871a91db194422787d708725852474c09b03e5239e36186d491cb1b941ab8d1291c7115c48648e1a1fa09a477b48df8b5600fca1d9223117a1f2cabb48dd857e5a4a3e8c5af0fa25cd246dc45b0c66106a090c5a7045501960908064916b0484b4648a182425ec244cc1212f55224e09093928d2f048434b4875824245ba435c1212f1d21960909544907b0484ab347ff82424d423fac121278d1fa609093e48f7304846cf4799824249023c4c121249d1d1e0908d688cef048433b461b8242186a3a1c12123491cfe090874683e704840f9473b84163b72399c1210d2e568a381d0750dad07c62ce81f10d551b4e3b084fb0da51ad619c82d32a2918c607b819f024504860908e1c87e715c41f9454d8aea0fca2a5d3792389152601e92048a8f016c13692e68a7b0d64433450ba8c2473a276d28900765182266c5870afe17c2264d05b08a713b42798ae08847323c2788ad485a300d46b941f1912622d20f6c6230d0507a6145859683c3008c14f41219c4213240f8854703c207a42a4854d0ffe048425b81ed08460b44206840f038603a42858453099a2bd43fa8a5f1cc6356c281878888a7142c0f487ff0992048425b81e105a2070c207840d084607b46b18d231a52340c2298d2a8a171ffc2648121096e0b44207840d0846362c2858d8e899b07a43ff84c9024212dc0f082d10386103c20684231ac6057c71b8e391a9e38ec229c1ab16b10b460f687ff0992048425b82d1099a114c69e44cd88461ffc2648121096e07b4168854b0d1e1334244853d2a1a22ec3c786b50c62362c73a84091af635148eb8d8e8d6b108c34784c903da12246948e7518d2343a318c15f1c7239d42048de51a9e475c71d454b9c8221ac6d044cd85a207b43ff84c9024212dc3f484530e0e39040af8da088a736740af8e3e85a31ffc26481210e661cec38b81e1096e151c0f4854905a1108e3ff84c9024212dc0f684b10e761ccc6c98e3d1a5e057c21184530e2e2ba2229c7ff0992048425b84b11b2638f40f68d2f02be07840f881e9081e070c6b080e91cee06ac06b8a2488471ffc2648121096e12c46c98e3d03da34bc0af81e10a8e07a42a486ff05a3070c57a41ed8ffe132409084b105a207b46e242d189921ffc09083c30d6a12c425b8d630912108c71b8e5f1b0e39646ec803f05a209646ac4423899204841e186b508a6133431882d10a96108a318c03f0ffe132409084b1091238f47438ddd1d0616ac12c8707045a1f1c44686ae899b114c26487ff024212c425b81e103d21534308840d081e108c0e18d611cce18c473b445389921ffc09083c30d6a12c425b8d93099a114a35ac05b04da021a2a5c53d0e661cec30887170a9637bc2fc92d91ae1152e3dc8e728a7b1ccc39d86110e2e15242818cce83db1ccc39d84230c221c5c0f644238242108c2068e090a1604842078e108a17140c09081e1081e07c42a385490a9a03b4ab044cd8242103c20687ff099212dc6b185490a9a361c6c7951f1b15108e16887ff0992048425b8e951b3a373c73981ab1ad90b4637f81ed899204840f487ff096e0784381415d903e212469a41218ffe0484264815d1ca212cc725868f091236d42d586ab117a1f2c4f18d52837700d42d5826503435104116415d82ba374c28585a90992122435585a9099212247c8415d899212242d693131bea095c1328d1502420114a6686b482a7016c9214121907a132425f94e11bfe04842668799099a01040f6873f29c20c5c3d284c90912054c71a8de105e605741de85ad1ba5057607c854b0a92204c8ca80f12d960b4412b86892e2e121a0a9c1ed0e7e538418b87a50ffe1324244854b0a9216a48e28819111a054c07984870d121aaa0a9c4c90912471440c888d103a1e8c2d4804109d61d0c0f885470a7a15242a684230246054c0ae81ab034206b435586af05961a3434587050e0e27f40dd8c471372338a266d4e1099212246d08d7f0b5252a4af58d76824337fc26484bf29c213340908da11afe1a4481a4121a9c204843ccce411c5e16a43cc4121a9c2132424485470a96152409080f301f2121c68c8e350d12057c2d491c524f620640ce888d2b822bd2090c12110c921ae0af8d4090cb13242448d191c6a057c211412189921224090869110c9048626484891a82057c09048658b524c3c8e244cd899a010401b8d08899b36140198d1e82431334090483d9ac636ec6b18e45099212242d693131ac638dc26481ed0a961cfc2a4825704b2) (q (ReplayFast.packedGroup 6 0x15c4ac801b0f3a105c4a488250b0a4ccc2f28efd211d14ee9f187d5003a006c3ce81b9022e50e402384b1082e20942c285870b86101c8b4941b2bf5073ead0801f04ae4f8c02c89610faa015c4ac801d00361e740dc9439091216c42068257211614ec301829d05425cb431992cb0be2161c2438fdb007e42548468f37210e424428181ce8a773f6c01f908f211a3cdc417905f083e515c8da9490803f50e400f8829081206e484d840d0b62214429d84cf0552217a29dc117091214041ff9635182a063c29d800f0fc6165c2f38a5e90bf045c0e3835112de2ff439d8a4306c62f9c175836f2f1a0b3c5f68c0323ca1d3c1028e788887110c5ff4851a12a42644178707162a5b445ab482fa12a06ac79b401f905210240dc943927c6007c4a1882e8a773fd48898f4f222a209c0d587070f9221c429d482fa12a4fc479b4829a13606e44148fdb211a20bc207908e905f00fc84a90990e0e5202414d09b0faa06e4ad0908b211a40f478687c11fb6209e2d59576904b4f8c00f801b081a1024a1c85b10be21d7c34195530c9e47c4ab880888fab016c13693e28e573ec425a91168d63103c206901289eb08742df8578839b00ec0e682368473243452f423780764cba0dcc90f04da5684a1c8047047201f40dc825712ee122411b84b7096a1ac48248fd1208e410c828904b0b56131434785510d56214427a46b1896a12dc24486b12126422c84a882f21211ac625b88cf096a095c244882910be1ac43ea9195104e1f04412872b1fce16ac115485f9fc2430c86585ab0d1e1aac45e87cb045a00ec79e46b184ae1224b6582f310be3f6484184c50e5642142d5868f0d61217e17294030bde50b418f966c90533fa487990e50b561a3c35588bd0f9608b401d8f44904b43cc865872b21d908de12b89771f163e64a5d8fa30b6208dc2588fa10aa2279465982eb0bd2107cb1181151f36100c01642379efa3ea42d583a70b7e015410e8d7d04ae12242d884bb1f3e1a3c2f485ef0da21aac45982eb232a1ef411382370be60abc2cb865f0ffd1ac641488250f96213c358482f8aa21314395882510be13d20dcc90f047201f4068826d2b4250e4023840f0812038c072845903723df47888fa7123a3e6a0dcc257091216c425b84b50bc217a4bea851712da20bca60874312f600b404681b921d6432486a951d21ed06e644290f921ae43b47a685030bee06e4b91497b8b221654b43897a905f3f847e885bf105d22162768f3f1e7a3ccc7a385bf110925b63609628847308e4a1c95a1121e095c4b689770bde117a4bcc5f71b2925de2448fe521823e7425b84b521b6438c86c85ab098a1a3c35588b3117a21243e586b188d6000c116423992da243c13694390912568411c946509623e747c58f991efa3e8c7d4840f081216fc7d388851f3508e6023808300b250e4007826d0ec2157c207855f0812095c2d885d30e46003638185f30b1a158c0ec801d009a122436b97d50d6214742438977001a15cc11c89790b7e3f4479986e720a125e68638fe11e7a432c38392d88473413c2df90c8801b20bc11c90eb21fe435487b8f4b0d1e16ac00642398436169c09082390f82411ca83905092ef0e9c1d590c28473169c10d81211a221f043e29195103e1ef444e8239046e18741c286470e961b848d58d4d2f3e381a4bac5f70371251e4a3843f121a50e24b9cc8b088a32524b6c43f121e50e44b5c90d128f17bc52f490f921e02222f0d0c5209216fc2f0490f921e4f8c00f94390f3a1cec02c805700b6007407681df0422251ca3286d105d60bbcc04896703da41c43ff82db12d30b041bf49678b6217c4b89883d067a224a4a3c79d27c6015c4878947276a007c77e85b112b907b632681ec92974f0c14e96830b0a360c2f8490f92961e74ab893e300ae4ed4a96801f28721cec02c894700b6256400d848912ce12dc25a898f12d225ac48790f921ce3fac347944300763d1a4b5c51907fe10349994969afc6424a4a5d3e300ae4ed43ce952d2872568402c896100b6252c4b3d8091f1e3e4a4a5c01f0e7612dc4c78bad16122ea45d8894b0a6243ba4b0c7232871251e3ce80891f3a50e43ce84b721b650e43ce84b7119e4f8c00f873b0b624fcc4a3895d8ebe1b5c39e81ed20e9251ead093e300b25d7c3ce85b10be2170ca0c8945128e2d3c6648359191d256630f9713059525565d48bad129713c454a4949919e02224a2c9452b424f8c02c975f0f3a022486d879d2b42251c6648cc5169e14c495b93f3191d251e4a384f115d22a0c29890dc928f50e45a990c1098a436425a8f9d21ba06ac7a04945a7c61e74a1c801f12871cec044494180725274055493b8076287a49cc515126b182420345138a262812498ca3908862e92497d6d314b124b65358cb70886334a3cec79d011124a604881ab007253a2493c8470a3924860e384d389a62c522c4c38b0b121cfa3cec047081e4f8c02d94390b62116c2f885c312425194258916927e6249a0aec0fb035600e40ae879d0245249e7c79095213642647c98f3721221c1c2d181ab007253ca2f0d0f121ca433c82490ef0bc243ca490d3e3003e011c02d801d08b65c4c8bd85b10be21614a1c8409081e2484072801b055a0aa4150838b067e1e62490c057276a034400f805b003a45ec2c2801b053a568402c87231242) (ReplayFast.packedGroup 6 0x1be47014cf58b8a5e12676c12b00591cae3958ce3a236058477d4cb98dea0d3a5fec73717f931a63ac94da968714c45a14c4788b2233a60dc8b50c79303693686d50d8609525fec60f0d952f9e31a86250d952ea60c881f3021a0d3a4dfc01b137d2d668e4937e966b1a5c92441ef87fa1f5a0efc1df03de039a504c72d14112bce3b188e6959b017c129496b803625aa19fc33f14212a1e5cc9349175929fe3ab886a94df01248cb4a6d8ca60abc47c838f0ebe41d439f4a53863e2e32516c78904a512ae2d684aa9443296c516831f14a5287e2ff86f50b2d25ae008896a943b4d5436485969437080c5144a158eca5dda509c697097d284691c8418940b29b42208a6e94073c4c74b81631d5527fe34b89fd8fd249224fdcf131d3d27d67d8911f0936445a365c6cb0d8e165a4f1c84713af31ac28e46098c121cfa4ead5cb2471274e8ce82c6939b180c2cb49c9826247fa4dfc023029d26ee2dc81f0904b038441244238846324a4dcc7130e2a1cfa4dbc69d0df9195e32b865b2b3a0a7a4dac2c12c8526be67c8e19014126a69f68122934b24fc7ff834c934332f4b488b4c933b1d7c4cdd0750da926064bd87372f3125fe6d9950292fb08cc2b787ff061e22d42cb497b8eae1c624bbc253225634c40f9496b803a45624b3c4f926fd258639b872d0da9257602e97872a9d25663ff82ec9293011417749458b5e180c4a24947829e07ca4a2c63d12870e3c15f85c712810b861708596928341d43a3485d85b60b9a2eec5b90b3e1772255c4ab2625110e084802c83731c1c38690ac803f015cafc400d888600349f9807d0bd2007c0e781b9022e011c17582ef044e47fc42e837f06720b6416d8fff1c3200b47018403014121762d887570fab351c38b400da872110c48b95a1008e020c02c8723001e17bc00f82570faa06e42d885d3001a217249ac8471269245e21f896a801b102422f95a70ec20032442cfe31fd63f9c0ae8f1e90bf43dc86a8f4b02ba43aa42ec48921c23f9486e8f412e4606ac25d87c88f1b3484274447798d6146a00fc477081a103c2218257003e1f540dc9439091256844b590dd219a3d043c6892888ef4fcc207844300fa073c0dc81172872011c29d85b10bd211dc312885d20ea214616087468a77077c0f780ec88ef16c423b85910bde18f223bd571081a1cec17582ef06fe0ce416c8e19014200b2221c01f01124fcc9f187d500b20e72210c4431485073e0e78089084210fc0e793e300b2015c00f87d52a5a0e76c048f8e839f50e40e784b1084210fc1ce87d508ee55c420b82a9099e506c28d94950e72597223bc9470841073e3ea81b9022e011c42881cf0d62217a0e7c851084210fc1ce9439008e5a1c20b81cf00fa0aa4267809f08ed073e1ce9687084210fc023801f0faa4f8c0e793db00ae170c839853a90bf20941b082ee90a350e442881b88f3b211c28b461f80b2595404145e78e5e1cf434144bb80721e843c79586884312ec210839d082e17bc3ce44bb88420e74156836105521f5402394950c3e498c02b808288430e7415683612d0e0aa43ea94390b62108425d8409099e5254ab880c1059647c432d44bb873a0ab41b0968705521f540dc8117008e12ec41282eb082e602416b8d310f3a13d61488e02897710841ce968705521f540dc811728721224ad085e70f3a038c07282eb0976221448b980903e6217c27a8d56922f01f40868cf90522230c487c2d71c05230e27c8856910b026c7c644f58ade35bc6b58d5d1aca13d46aa485fa872217c01c807d04ae034408b848905d612ec27c8857110a33e47c680f303e625040d58e6c910b023404d80a903e61e3c6de87c90451217e01c807d04ae034408b943909120244054878f0f9208a442882eb09f2215c42f8cf9013607cc2b78dd11b6e370c6e684f51b8d217e0798111128207cc0d58dc690af04340a74851822e12ea2f3c39d082d10862f381b9022e0e741568361008e16c43ea86b1104a003c154943909121024a4a80890106015c707868921c61084793803f2885108601c86e7204a408448b901d0b4610822f3c1b9022e011c3ea86b1073a0ab41b08825082e179c22f4825a8ce0baa358d80900b2020a2f3c11710ae50e21cec629073a179c12b801f0faa06e408b95a1287216c43c686b1097617a43cfd62305d51ac6207943909621e7c35889170356455c461914e8f3f3c9c7b588c31ec91e36206840f287212240b1885109621e347938f6b1eca00fca47478d881a103c41286b18072103ca1c84890f1a561c056879f01221f1c11486b08f1b1e343c7879f0f92048c11480fb203921467b39153227a407c01c81ab012220bea358228904b00e448b8119035644fc82c913b0752024402a95648bcf0e74207943912d60e74314840d081e06e408b8047104a179a414c36d2805209601494291c05179eab8885d19f2386405082a305dd0e76319840f003e1f54a1c93e300ae01644869809073a297c29dd52d1f1d0e761ce835128724f8c02c86330faa6024207890d003a015c31d81b9022e0224076894503be1b444b382ea873b4f8c02c801f0faa602429d86d1073a3e3a29dc5b10c6617c42c394392b424f8c02c87230faa602400e840d0372045c17484bb241e4b2c171444388862fda0e7c5b112ba17c200fc7d5003e095c0e7853b27c6)))) (q (q (ReplayFast.packedGroup 6 0x14cc4d54e819fba51c484e450b9e763e5c7ef80390a1522b64568fd89cfb42eca388fec9cf353348b44e778492165a73ac4510fc939ce8488f37211a42540ae8f929cdb4224a388fda97cf2f9c16089b89cd707040444d9d89123672733d457015a398e048906496c7153c5b145db8b3a176a2c4c75f0b110ace24d82b28747113c1d14cf7817a33da2a0c1fb0a8139461008e50936b07044da48ad808222b2318c0390c61397ea17917a95f31b3457c45558b1a1552707c8eb1c1d35d64758d7486931bd41a4491588aa37ca3aec1fd23b10216042800c8527065c48a40c5818a0a4a1afc75d06bd27be3ad97188727260c1c9462b888a4aca0a3c14713dd188631586210382003c2cb4d5f83f251fa212c4450849263601b8d5e8a8315044c64e5989364c122bbc57729b1394632393d68127087c04949118c8a2442725c357271d3816b1e8e049c8b3e4c8448fdb2ba2426a720d1c90492588a698cfe928e242da170c19105c134760e0800f1a39096682082591fbd288e85f907f1fbe288c7cb4a03862e58f469843138626280a71fc2a91c760a8271ed0891bee3f6a71dc2a906720ab2695c75f044e19cc6954e398d1e461a71bd62d0b2d38d618f8c649bc33174572831f19250b8649f82e106992a3608881f2878b0c8c1e28a8c971336a45d68867173107060e09652958b2e2454b48dba65e4d5c8e6445b8ebe458c36b44558ade09646d241cf86460c7456241c19bc2116c0e788db0381073e0e081cf0ebe1152717c73f27b60d02710cb0917620d645cc4c5586ee44a4ac24b059c422c12569cc5515b52a361918a8d15a5294e5298a9a9c435a8c1ac8353172d2c165898b05160d0b6616c834686930b6c1a44e1199a62d4c64997b51c2138767ff8de49c232d4c9968c7a9c135a4c00d91dc85c30a3c170834a9ac33584a4a4e079a4213926ffc3eb06b237d61a98c7e9a3b193c68e4def80fe33e469087e909d137b65cc8c31046a313a6b1d10b1ac5379604d82a09bc318cc0e04ddf8fd22262546c35315193776bc385c52bb60f7a6ebc2cf281936b616b864e9a8b039407181f29a470b5cbf041c18382116e22d8b9c838317bc0e04a1d943a1cfa33fc75f0cfd268e1ab89a2838307045ba4d119bae2fc25b5cbff00422fb253cc6532e0525c647b825088bb42dc6fb8fe8880f42a479c8fdd20c2023c6dd41c188b61d7c12b81c1080e1174341864d12e203bc500928120e125c612b81c1080e11743af86830dba441c0e0894b8d86595418c445d8cf203ac3af86c3071a22d433986790bca17ac9ed970f20e235e43ff95032b6e4ae412896ae882313ac9d58dc2880f1d7c47381c183824f645f641c188b607043178d448383116c0e08a9f0722101c22e966909d636b2203c25716d6413454f897121261b3c2f581c10722286493196bf27b65c3c4a5840706a229e427c8db705dd101e6f985eb0ebe0e448438d1112d2193432886730c9e003420895bf080d25c612b8b6b24c625c25b5c75f04463a0495c86532ee62dac94191811af2348a4b8c1c10722373c6e184eb1bb21d7c12b89712c0e48348d883db081a03ac2608133010d070622d8ddd06a2082c12b93c503ca02fc0e080ea9bbb377454fc323063a2a7a6eed3291bba377c5ff9349087e25bc39d4ddf9bba2ffcad48c030a5a2fe26eecdd91306116c39d4dd997f259ac5ff4be586ae2f925f5c35317d529e653c83231bae479c406887f1b86300c8ec8b149baf583c60f4dd3824e04b40164a7995620d6453c4dd1a4124a6a6e7cc0306b22c526e6c93510d5371e5f683231545371625b82ee92e32fb45e58bd917fe25c45fb4dc3954658845ff4dbdab7a5ea26ddc03b0a15240689589009b6f0114b8b81349b6b2dcc547831f16dd36ce5f68cf317fd1e26119824f0ade1e226d6cc0315462fb458a816f17f1242e2938c188e231c444858b570a4a333a6d4cbb1175a14c45844c6b927e07140e3804522552ede635851882bb12540ae4b0b976e2c2a6d0d6f92df5367e0f180a11a6136762418fb686370e34698802d03e6044418d4d97937e07ca0e0d2430381364e2988b4c98ab2e8c1908c549b1f1d3494940e98416481c07792df01d233ee4328cfa9b174b7c8c44aed95da2bbc2918af0973b1d7cb3986d497172a645cf831f17152e265ce831f1711361e5dd8a9b09e22f026c2c7430269251e3cc89469b0708d494d4d7f8a5e14b45894d7b808e5c520cac0a1225606541bf4971846a25c26bcd0750b1135de7f2904504b2423a03bc03500ed35ce172834e96cb14845b24d7186fe0b4c1a7490192020dfa159c033056525c605d864b12e135be91f83df002213e48c94d6d871a165c36587ff029135ae5cc8cf3175935a63af94230da935965e08cf317452a361e28a8c9ac71d6438c4d619d16223a6aecfdd1ab751bc84e4d57910a3df26aac69d05cd354e16c8cf89a9f17bcafa4d458eb2580a6a0d78504a934f60208f7c9a6b169c89a4d2f82be3a6a51bc1ff146d34ae3ff907094071b2c18b49fb940627ea694c09b2b5d348e14f977d0b8e5e0268fc38f05960b1c30d80c52f051ad617586b506fd347630785969a33343c1374d1581360a7a689c5af183534462f285890e8e0dfa687c5c710e9342e169837e9a130afc1374cfb817a37a25b1ccfb0a62148c5b14d038dea) (ReplayFast.packedGroup 6 0x2a167ee9315213918262cf944d007a51b2302c6050c11294e8dd8ade914712b445147cf9d2a010401e8f108f57390473047a5a98e51dc32c87e48c1b1d1c4dc893e8bb310dc21a93c903ba07acb5443b18ec60ec22dfc6651fdd14561c686c31169142e75f8f8a8863217c7d344078eae266a12cd75f1b850926191831d1595021e81b80868157294c56940878156011ca66808700b260246bd8085150a57d44b5808901a24f6c2758407209a092421f845904b25aac15682a92da24ccc1a8836104f618342ec8dba84b335ec042808901a22a7c81d4249a09a3e3c69d423b868607a6a5e82e2815702acb8b93db01122a1427584071cd60924b5582ad05525b441a8836104f607a436890350d9e3afc99982af071e030421887a51f224e849da96632e1615fcb5b82e31b6e122420d843f0bb209647468df704763f441798fd888634f6c20382491cd607a481a9333071e0abc5428ebf0d9e0ab41b082a92d5602acb8b808905e239e4017804505d63ec4b828431029a0c34bd9823b215e3f7c12c87ce847737dc1de8fd11fc2204c02a85bf232a08ea218d8091a8a33f40cd861b0a2a10620f4c40704920aa413d82ad06c20d44b6896ab0156022454284eb03d210fc21884590bb2142c82645d9971633cc5698b070a9720045c7450bae2e016c92892430b0e5ada218c08903d2039421f84070b6a0924156836106a20aa49ed970f150a13ac1c686c31cf20044022843103c639f497896930b0a38bc1288761209a35aa218d80925020cfc3d592f0867f0a2c73b41e9880e16d412482ad06c20aa4b8780892caa17640f487db082a10c4b2e949483d3602494097871b7a4dfc1ec81e8849302ac54f80890a16038c542833f0d9e39ac81a80ab01a24f6c2038e79008a0bbc17582d3053e4ed4124814d061a13fc244854b04b22dd2124c24912d230548cf450b950a0cfc36780ab1f1e0224b2a93db1cd6092473c98090582004402296ef0416342a19fc0ab1f1e022471e80e301ca4f6cb878a85080e01c43618e79002201149da833f03c6053427f8de91a150cfe1c68d450a160cfc1774e8fa53a48e43904e3d8156022420396551f1e1764bd697a91b7a4e74bc340ab880e422479b803d2132169404480d11c7a3f6c24482310f921e3c055819d1b6e3e4c0d590949c0b1b0c7024e7d9b6a07ac7a795f5059536d60f982bd30112a7e54f8db48bb34c4473e90071d1e1764812ce8d1e7600ec7ef4e8d80863a322ecd0250776207440a87cb0ede543c2ec85b91fc140ee2048dba9d1f39f474786651fde4ff485e4a85950a35ec04286d89a77426479b908f212e422c69d8fda950b2a1481bd3f3011140d62c2857d0be12a162038a8521e242dc2d28f45007a02240688fe9046237dc3e484890f1e02ac0ce8db72dd92a1673584071f62022436c85d3262240d47c786c3275650647c786c3087e505c36b895508461d24454832308a22b945748ae715ba191406e88af116221fc4078559072e1c3454250359f625e6c04450259fbe42bc80fc2672bd9404e1b682ac84936024bd6854704924b0ca7785f09feb36647c74fb1880e106a54fca9f17ae0c845504d0b85de342c1754f9b8a622cf27c8c73f2cba0d027c6c52f0a5a2d5a7c5ca231bee0ef47f894a91fb13dae7ce84ad21c53d9621d8c518e7a2b1639c86a11ea52a167f79471217923fe248915a88eb11d43ce43498a622a121a3c3492bbe0d1a0e7cac5039e31441908ade880f101c4d988ff008a021c02e8f650b6602147b583c69ecb5334043805930123d927b5c4b70db123fe04480d1080e39ac17782a31ed616cc6bd8085008e103c1e395f5299a243482688ff1e82419c4cf8fe49ed7101c17782a3011203447358ebf1ed616bc2f885c72e0a152c8448fdf1e76418c12c93909ed70224285c0d12e0a59fc2a58f3b20c6023c2854f678b660f1a799d3f516a5159e3b084fd0acd152e6fb8f1f1fe23f5c7be803d0a96526a789c35918d93c36b7096589bc7099c7f54dbb9e6e425c7ed8b5f21191b9eb8d86e7216e12a48774d4b9e6e426c844925720f52d7e0488dba8dcf128c24f90b88a931b9c78f8ff10a923f7a373d4711e761b9c85f4b37966e2d7c1aa8b40929347442c984a721f1115601d8f10880f3c342078e6b080e16bc04483af2e5e26d4068970f27b65c5c2f8965d0b0a1afcb9e93c326323c4c4a484550c3626e493582e688ab352c6f98da51bc611544cf4949871a45a44dc89489e2734c46ec8dc3098201141e844079e1a103c04480e523f2101c0388f64880f3c3404480e523f203449ed840f1cd65cf47898f33080e3d967c78e6c880f4134361916906320c54473804503c6555c169872d1ae22c142034f13a7b60224a6692511e2601147a7c30d05d53c367868e6b0b5e5cbc04280892e1e4f6cb3185f10a762104b9e83751b953cf6bcc973c9e1b5c3c79e87572f321afc78685b30c4a266a79ec08927e6595406893db1cd65cf4789904d30123c342d98d7b078e26d479e890d11fd3cf66da908e9e674f0cafa965c9e1b0224b2a93db1e2660249f98f0c9e27016c928825111ce5eb43989503258518f62bf863c9b9f373c5f64f0da09a36d47364edd890e12e2755cf5308753a5679d80391f2d1f3e3e790409d1f3f94a3890b29d1b00f478f4e87a77a39ea741c1f7023a)) (q (ReplayFast.packedGroup 6 0xf826bacd752f0e15ecac5518183ba15922ecd4950bb13fee1958ffaa22344442604d7f9afe2c2a8bec9b1058945ee6ba95bca2df083c9d85169838a48ec6f25163a16a42fc24990b8a2b713248acd7af2ebd268e4d18c96a2a7089412082bf1281412e8258cc0a27f51c485f4a8d846615bc11282bd047e0a24546513da6fe46fca4349a39926268c59e513ba49a53242c38926a26f135c2415135a8de42ba899cff128de42fa6bad29d2f0e35d4b4282c4a25f0fac6fa512d811e167c4c65129846615ba893d349191944867f290df04d23baa88dd26f21c9445e4d882c89e271c446facfeb28de42e21f5cfeb21ea09a4778432b87d637d4789832b06ae0faa88acc9519aa0d645aa47818f0232da220ccd519a6110465b5107ab7a0934b81805f0879439651c8baf088e2eb2862c0c72381430ea1f856ca16f017c21d50738e5e5fc251aca5b14e60d6451a49a3934631b2690c0a11a4141862d586a70461416e49f863720b3351c38d4ffba2424c547fd50518e5a5aca822c6b70b56168489b500194d633542228cb6976b2ed48229000970f2e1c54a8baf173239445be503d99822d342958cba891f1a5c926448b8916123a800d001201137d66fa8c96976b40c4bbf900291ff3ff4a3891228917122c47f84a9207923fe24588ff225d2c2e5858bb4a097148c65d504995be2e9c03a8a6087db41541f64347a98a55041a3448fa25a123c899848d22bd2da60c7851896c32da42938b608057102c0154539802214e2823c7370e7a2872822c4a9092240aa821c7370e7a1d0450e503d8926449a481c90328cd0786305834503c2224a7d8cbad17222ec44008b089d23006ca814e5b8a662c425c4ce21171138de9ea95550b2d35e682096cb215d1c666a387189adb14bca8048e9812e23a22f3c5f725b1052e0a585e718e357d450a42b38b3a0aca4e9c4fb2d1d179e137814b0bce31c42f283a10b5e19cc3b281c1001e18cc3118d7913a635b454f4c718296179c2f283a10b5e19cc3b281c1001e4ca431786330c4635e44e9837f1ada31c22f3c14b08ae052c3b285ef1d2217942f58e5b1f1e070400781ed0bce38da450c4d911413a4613e97fc9cb70e840a54ded82be3bc20a5c75f0296367e6b48ded0da92f8e24492491cb52a1e1f48720947f0f6427f4a2795622f8c5fa438d871a289a511cc9715d20c7c63046498c922ab24a6c345129919265f8831f17bd0e3651f8a408713589c551414b829660241c695db0ebe1b0c36b84ff2fc217ac0e0800f05ae41c4327860510d6182c6cf414b82960e242f78a22829719242f78f8f0295116e85690ab0e0e429a12fd03f04be3b920a5c649029617bc21f8fb108b60d4413e8a8688b7052c2f7867908b61b3c0e0800f0cea186c2c48d548297106c3198649083619cc2f7875f0382003c0a586cf116a41c469586971f1e422484d8d4b092e4242638d03d18e2421a324c9b31d220d6cb0e93e90bde3ec4330827d0c91367e0f595971b3d35566aa8a52942713e450993a8a07751bc78f5037875a5bb42608ade925f24bc649500783d6367a5b9cb7319e62dda517c1f9145d289610381fd14491e1e29887869f6309bc7d884eb0c66052a7d8c4eb04de116e22d942326e13eb667e908888b7116c7d0c76508ae157a686c5a71a1a08c277cc6531d0d39de14796c494a70b9ca5782ee88b7294c6e389b30382003c22d864d0ebe5f544358f8e9c7b0d441554a538382003c33f8dc71c7a39dc33a8a529cef1d7c2f386d694a71d7c0e0800f2faa1b5c435916314a6093a71ed0930ebe09f40e4895494a70a2c73c44c98992294a717c5b1287901860308ca69bbb09f45ba4dc782960e846ee84591b8d37760a583a1119e54dc6ee8ee29b8f54dc7718ad39b8e2dd2124cef902c23eb20b2c32902ca08b2055cad3049202aa6eecf8f16031b0ca0b43ada45a39dc1d6495194722e645d28909175d253630586fc8b9b5e1c2e6493192622eb2324c94d16ee25445808b7b16e219243ae414b8db2052c6ee8b74875b424c1d68fa09bbb38f48494db5a5aa22ba5c7cb8f03e5052e5ba827d1bb2370c36086d70ebe40d43b194c10b8e052c71785f108223774b04814d0b624a749ce829f013636d42288e95042d3e467f28eeb04ca423a76ec58d07fe3b727c5c6cb06311736aed83df2ab2173418c4e958262130273ed3151d8539e62e394b0862b1b2c18a4e7782d2058c75a4e6b8b621f82720c14923511abe4bd873728311aa608682e28adb1abc2b686a894ef14c453b4ced826633b26f6c6bf1bd938f677782651fd138be3ed95c92ebd173e9bf91bf0fb6138427185cf2b91366e36093708297366c12695bd049e052cbc24dff8b625cba6f6c6bd0725339632296da99073d4c21a4c719bfe37b25b2c5810a5a2d925a0cca30a622d02576caed09e2339231ec58d0c792cde6418b3719460d5c6384dbd992e324c2918c909b7733146648523198536de935871a8a4314842968cce9af706ac25d4c83966e0d641a98c829a7b4efc9a74ce788825f3a592c6470c8a2c923fdc7fb0dd12c5e6098bef06b22c5a672cce70a463392511cf8f1be5142e511850b1bee34f218dc6c3063534ee33290f697fb1cf45fe4cfda62a3f6a546c02d021b04345464c158e821cd436a4343a96e0d0c1524b8f8a26377a565d2172ed1) (q (ReplayFast.packedGroup 6 0xb7456240f3810e14ec06180ed041623b4014802301e609b49d085ed0bd252ec12b884108f65e5c3a390470b1a11f4b4c86d10c361ffc37986f505421c4406891ab2fe62ed401d899f20de40e4836907905e63892823c7e507f6380a60cc2a91bb123b604385ed0bd201f403f88ed005a08942c885951832364615496669833021c03f807d11da00b406180ed03ea4fcc2e9861117c3270c4f5825b927e0d4412d88f891db030c076820b2ae2021c2f6807d00fe0094ab483fd25a607bc23d84152c3613e447694f497b7095cbfe4bc583822f1418f8aaf153a30645524bc597c22f6c5e28c1993f248049a94bbba17e4c547f84bb9a88e48b2585cc1916152c365868b1117822ee42379216961b2c342988525177611bc5df4b0d961a2c4c2378786943b02246e349418b5e2502481c5c528b9178e23785e30ac61cdcafb48ed854623b448182a31b2223b41128a1d137249ec30182252786585400d9047087949ee0648720920719741b2966e91db180c47694fa91df23bc48150b7a90e42dc12a52759802290c2238bfe9b6f32b42228a6085db36dc176526983b21472933c3850702313a932cb5514662d2c4848b3c960f32fc6468cad121229822a5cb070a962e8a6d5c7070ada36ac8d752639fd643dc868891d1e8d4986a7b8cae99f756acac9820b19f6561292ec4b7083140ee541835915a91fee3fd839492f724fca98922b06e625ea50ec7150e2628724fecbff2b522fb24c5cc9516aa33344fb8cd4818b03140164079a07639dc03c9315131642ba385c4db13f906e638581b921fd496687b870921f125363ff894d0e7d2f965f28bf482875a2c57081431581495e2d392d72e45494664688d11979493e0489794a24f449c65e524ba396491e24182ea9c2f385c8e44d199a3209e2921d5fd05dd4906111806700592cb62988b2ca47f5a04b315239927e351c440522f981e33cc5f75225a08613a23bfc0370efd1ede19590868a23324c6598c4116a6332c9128cd28227415ca0c409d8226027428887b69437286c5d6522da6fe09d2912c0bb0a811a962ce86a4a44334d47f7859b1fd94786a0d9239053e1bdc28b48a38b46228a58ec40f0551281658e8a0494372eac2928b0893bf277c50d4a5d93be47840ff8a5ca43f2dec2988b76a42f14ac2988bbc945f07dc51751e193be286c56b4ca58e9a156a5a1cb431949474e14882aa88e7008c2398e06a0773fb498a90ba865b437c19690c087cf1d7c1f34f2f847a4e8250ec62514393c9e81d8f3a9cfb07d40e18a189437081c50d4e779cfa3b9a456c8ad1fbe3e5caa1907e915b4c544568ff09cb7435c87c850321d9365e254849121d90b1e94f8acd058d35fe77380d71e750f9e1f38684948b02dc05d8a44915b4c544568f7c950354fc5404d6f9e8243347ce91d321b9337e29f85430a8a337a68dd0df1fca099c8474c199afe396c5e04b659a425d7a097d175025d0b8601182e105412d86a3382452c45036610292c501b12d6e68d8a52812f0a846f280971b2d2c6e8e090dc958f439c24b90f88c4f189c4a04939958e587a03dc783001201ea44bc5a1112e177a37cd0073011195e11286568477026c11d43a393060e8a33fc6f91ced15e62c5867e800b027449c4001806a00c401b8f2300d645ac7968f271c5e3cc425a8f290d1e122400184091e4a3cac281846d109e0004002840f1e5e15e42b8883107e9110e1138442939b08944e64925801e070449249eb801e07044f54195803606520a0c751028125de11189769287088c4a149af80fe26ba538c5c51add195e32b9682847310fc11c4579892615e24bec22712f90bd61a982f48c872d6c5b28b608c83190432187bc940b307c60c852b16350c0e5388303140944ee048882e980b4b2c377939b2a05292689d857f24991b2e36591e0948f2924aff8a47088a301289bc4b3226d34860f181eb1a410a060479457245e0a02181c447060520be01d882ea4233f94907d46f216548367688ed709523b1a905d12b0389481e05781eb279504be0c58129825e04a401652058c02302a8fed0c50fad47ce301924b265547ae67694f4a3cb078439f4ebb82c605a475d4a2584062892363c75b20a905262c386c7029126c64d8865b059147868038afca0871cbc82151d98d962bf28ebc72f2d8d2b6657f8a8b06b22b628c0c435086e1cc48c050f38c8a191c55c418b83160282852c7d7086e19641f250a1803e020a7cac2bf25cd2d3e5a98b4f09e22a0a4a4cf391f2a4284853815d2149164e4a4859321e612b487751078fb61c848834f6b9ed643728e9c15d21b147468628f530fad473e5198b55088a2d2a841c1f10d1e1a4484151cd8b4206acb0851c19de2035c7a351bba1ce3e8c24d90f89a87350c87a513ba992063c89d51b79dee3bc42498eeca0fb08fc73d4d439de23fac6a190c6a07f39ec12a4823a13e40fc852882320f9448e87190dd09264362822c1bf037a1e62804d6a90879401600a95d68d6f411435b90090b3a40125c7c4db09b22e3a7fed123262a3ff26d7c59f1b5d46d6862843aa3573fac98a90b8897b11c425e51a787ee5a8470341ef805a43140f750478e5e411c9b445c98b9251da8d2c6a70455468e6ba9486a33f12a498a51979efa37dc7cb448789724444243518d8ec24b8a6bad29d1ae90326ba980c9019a) (ReplayFast.packedGroup 6 0x51f4abc436b807600d474d41e78fda4a1c2ae836b03ce27e21b5c49106d60decb1d4a1f84ae5a7c4e844918fda103cbc6436b8fda11641b59721250e15743ad84190c4a12444fcc37b0389274612b89cd810e4fea248c19d03ca34544e684891bbe458c02189d104ae27c43e4878f1cce3d1c2488f4293a3021ca9b91b6939b273412b80872a6e5bca4e6d3151e7644ec85849a98b561a9c1164999aafe117a4cac4892492122a4b9cdd9245d251e09d8086926b04b402549258b5e1b62491c045010e52cc138491384f2371a476c32b1c22219cbdb48b182fa4a9a37cc97314b1165613693a08b231b0c9c244f59a06239a23fc69101f226a2229ca7f0dd61bb4701807086370c8c1cc4307810e3bba179c0871b8d0b8666895011929096e04380ea83df4424a388ff681bb5f9c99f40bb83de021c9f994bb00fe17b405d800d2c92286422880c3287217a403e85d32ae2595412d80dd0b2216545f086111b21096e00692d3287213e425b847b2e220bac1138eaa83df021c03f85ed0176003422880c3287201f4112965501ba13e425b847b1d5655a4b8840dd81ba11ec0c5d61b087503760a396511ea607ba05dc0dd031602ec04385ed0bd20aa4b438451060d037606e93f317d9037612d818b01760394071843f010e17b4a5d826d0ba6070406e82e112462bec55682a9055a114c1a882f515750b8606e94bb0382334406e94bb17fe0bcc18f80dd04b6062c05d80e501c610fc04385ed297609b403e807f0ba60aa4b4382ad06a20bd42298c2905c213d418d445380fa01fc45842f5adb227e2170cd2318510376043826d0176037449e80e300fa01fc072831b2fc2070417082d71c06100c37c829118010b862e9808704da52ec05d818b05c2037449e80e300fa01fc072831b2fc217b417a845305ae380c20186f905222f2a229d65d2c62196a06ec2f327e60704ae794bb0176174c043826d05e6096c170845103160394071843f0bda01f403f82f511f211fcaf7887d1156037415482ad04f6114c458c38f2cba196c144873d0e72404467c87e90d41114e55b831f08a5037606e863f0c8a59745e6447fa9760b846e185d3297602ec0c582e105ea02ec47c8451010e062c15485e90bda0c1e03e807f0832027c44784cf19f224d423f847685eb10fc4fc853b115e0d4443f82ad1b86279a170c0bb08a21b04043826d2bb6062c17980bb01ca038c21f85ed27e652ec2e995a1060e22c447682a92d0e0ab413d82e106a20bd429d96ab131e0d8453d8abf272a2aca17ac1c115925aac4c7836105ea2bfa476c1c115ce1d5421f88ed154a244c49292bf17892496b2e865b133203746ec8db491634fcc360830707120c7c07280e3087e021c0e082a92d0e0ab413d835105c2114caf3853b93f24abc9604453931e0d84b55845285c3039407182e088a7308458f939518550c1e21f83cf060e0c7c631864517be0ab4b55835125622cba183c43f11da2ab415696ab06a24ac454442e1871e0a246f7425ba97622a412d94bb27e6324a12dd3f30412080c56a418b8176039404385ed27e652ec03e818b060e286409d840b1cfa31ac09d81c106f6049c48789ae8317184405d843f010e17b49f985e904da174c29d825b05c223b4af2905317c213ac07280e3010e17b42f494bb00fa01fc0e08451081656844f188b115ea31ac09d890f16ca062c2298de915d9243e15194fa91631d5c1b986d685c3184404393f300fa01fc0e089250816278c57b82e10c762aba170c0e5087e070457f93eb06a231ac56c425b921e0bcc9f981c12bce14ec30880bb087e021c13685d308a2568412d88eb2cba566c31f92b509d60b8212dc0bb0ba6021c13694bb27e6184429d84512b42102c03f825b116213ac5f089470845096e05d85d305e6184429d890f08a210fc12d831f139a2654af249cd81761144ad0840b121e14ec043807f09d613c462d894785c22d92487c0bb010e17b42f4826d00fe5f8449e840b0df20b5c4e648ed8c7e191c322965d08a22ae2458c43f256a18fc323965d186114ee043826d0a7624f4bf088b10da2145448748b1810e09b4aed847b127a02ec03f840b05c21be229dc2f327e652ec6f042e1810e17b42f4826d0382273430186bd2832586ca6097d5181659741518e1d05c214ec17343cf83820f3a428c93f143e3552325c5ab234914ee07280e3010e17b42f4869d2c460b5c30d8863128d02ee05d82f397b6021a079c1c119a102ee043826d297603ccb2a980927e6174c0e0841b0c2214ecacd8851079e21443c682f313a22fc46298c3315ae326c152836106f20c0432580bb0a8a31cc6548a19168a05ec3a5927f1162199a179c8510f1a0bcc1a88ac512462ab455d830125f628644764ac5863e08046728c62932b26543238c2685e7021c17982a519ee0fa45e248ed964a5b6a17ac1c1063e2af45688aeb151602ec17a48518f1a07041c482a506a20ddc1bc8a191446573c4288c8b167a14c4bfa485190a20c7c55b92fb1505214661292fb16551e360e0966d285a0c7cb7281c12cda0c7c62e453b8836021c29d85ed0bd2070411289cd0d7a214431e82a305e6027c209447d9fca4c5485944798d821e32179c93f05de0b9c0848cf881e7021c2f694bb00fa01fc4768023005203cc7a9961b05e60b7423c42f380523d4c39e84ff08fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77c109834b2d121b4441e834505cd0d2e109828d010e56acbd684e90b3e0a8c146825b081e084c1a594031f1d0d2e043959312c20d2c4e8825b087e500c27586110d8a0bbc16981170e161c8c3c6835900422c423c6cba115262e145cf874b19111c8e04381028e172e3454d8ba3178639445c046c5a2064404882919f1fe5084e2cf828d0c060a8404395ab03be23a4109827b09d20a8c12d843f0d8a1b264e88fb08d8b16bc3f084cd3012294a146c6c50546180c11282e70d920b6c1468e0304f11b261518603044a0a846f2801b0d9256ac13c826f0b5e47645ad46c985ce02ec1be8bcd061a2d6a362c2a309d203ac17382ef051a1f34a4a8412851b08941468d528b3f18ec99586f106ca2202274c4e906f613a431d820b0c064f7a274c60309d2167c151890f1a5218f42d980c1071e462410581f324364ed421f8131071e0d4438593e913f225ca2cfc4e90416180c9ef80c1071e082c11295850512021c67c874327cd13a627482a306c64caa274c20b0c0645a21f3c225283652545db4301841631aa122cf530fc905ce2fe865e82e30c0412283e7038259b421f80bb00d61b04274808727e6095ca16878d2caa05cc36284e709d6425c8448d232116167c404944d0f4e22540b8881b2dbd1b16043807d0176070479e83e282e71e340e0942d2cda080484b90892132348c332880918be15a43d3813d112a05cc0b5881b102113a604383e70b9a05343918e172bb6016c0f386c1062e04545008301048a10fc03f962f19f2386448c841b2c124caa180c6c906020f1c2bd958d0b06011c1f380bb0d82258427486c5062e576c70b8115299a4e6c67c46c587ce1b0405d83010db21b241e3857b2b1a13a4afa8047087e021c1be807d04aa254c36292c28d9310fcb2a430181760f9c21f96550e465e1c1be424586020914043807f00fa10fcb2a83e701760df4bc38723078e53f42bd82a904aa254c36084e909ce1b1677f8ce488b703047074301810e02eca61808701760c041f3843f2caa116c274978704e1116e21f86c50d92252a180c245010e01fc03e843f2caa0f9c05d93f30f1a350422d81c1087e13e4b6083012cda3ccc77f811d1f25350612293f30f1a070421f965507ce59b403580c112a6257479987232ebe5b042758d41023a578a4a5c0190835116e22d8270848b173421f965507ce1b340438317044e02ec9d58e61022a1a7c67c8245096225849cd8e16848b106c00c82452bb50f9e21f8d4527e61e344a58d471a8a4fcc3c6893d087e02ec043965507ce0914bd6928100320aa4a4a84169a8f35149f9878d038259b4a1680bb00e20c8c6a3843f2caa5eb41bf8d8f1b9e35726c7c6d91b8a13fa6b1c257010d351e0e08d4727d250b26a3c1c104163514b36843f07220c8c3c696ff00fa01fc7858e049a8b07049f9942d017601ac0e0966d040249842b092e50f4e20246914d41838250b4aea898f0881348ec0291e719a1158627586d887cf23643c6427399ce19643eb81dd086a0f642e285d10ac20f9c76d827312aa436a1f3c6590fae07742b08ce7086a0f641ee85c50ba21f941f34d1395ca28ac2238ae687cf0f9c139911a99ef324c2238c9499cf196421a85c50ba20df217fc2ff04ed339617597b928cd32a66a3861a92eb0244b9189750bee124429592569937186c6e34c998b4219948d68d9498e7113c0064c6781ae477a631d3151fc9316e37185231b1d31560f281dd0385314e209800d23810fce64f8c990a562cfa1e9c81f0eda014c20f83f307a52b360f5831715992d9e2f7827896c72d8c5b34c3398a210f2614c5ef0da217a482c819888b7521c6a041b988b606e492c4c2798ce0c7c6514c218ebe1b5a5fec08702952f8605d826e97bf52641504bcd81763514894837c8f9b12dc02294f48d2b1f3425b83c70b061a54485c94728411a563e681bd096e0f1ca5d84ff010e095c17291c906de1a542cc83891799118e231890b183d1f36022808300b651941be426384c61f348bb4bdb80b60df25ebd58320f51d163a287310e7a19cc6894bcd9fb603440ce91c71e6d2f16ac99420976b0bbc05d893f2352294cb4d828d19d92e6e048945894ff03249e441998da21b3c68941978332065c53f4b2f83822cbc5494385870a0e045eb4b4590ae0baa597cba1173e2e6c1018ce6963f0b5c0a44aff8c1656ec3a38847129a0c4a4c0c7632fdd22c634795168e4b24fc6b147198e322602294c13f03ee14a4458811d0e492bee9e490b695ef17bc576c63303822872575d77b1d2239e256cc9d10b8e09f256bd00717fa0c62568c14d2345129613284a4959312cc92649a98076099c4d4857525b12b1e2d5803504ca08b2562c00f008a40148da4ab9808a3bfa559c26d010d163e05d8088810b163c0424aaf80ba13e43d280828f17023c8c8878b113a3c6405683571b612a96372835725212a2649f8c548e3324fc3ab85e90bda1c6253fc02d04860b8a456d10b2e651fb6b8288ac83131c5c1f686ed0dd6380a002c37b038e1fb40c4840b00091c7622684ce800b06243f692870aba1d6c1bd81c50e3a113400249f9a2c6365c563437d84e2021a0c4c18906fa1c7c31d818887db258438b41e78b9a39820c4c7ed250e15741bd81c50312079c3ad928709660fb20f3c7ed06f61c7c20781e702622ed45fc44918076) (ReplayFast.packedGroup 6 0x184419796d1198106be74d81af1de10da69f98c8c835f1c3477a832f035e3b9c20485e6865f1c1c77b41af8772205c44e881910de1c341da84191dea169440881af197a14d4280871c835f1c341dc8817113a3bd42d2881104f6330419781af1dca5a443778cc117f215ac30e879506d217d46468ebd18f1204677a8db11dbd1c36197819d0c22103c2058ee71de23a6c77483b9035e204c40f870d197a26842988525198251d44088ede8e1b116422b844d07422c1a197c70d081e0cbc773470d9de22d343868b3719811c3677a870d1dca0ddc5fc432f88163a6c774803d07720244197881c966f5ab45fc45e79d86179c7744b05a92a4022549c3f908792a069bf8147248129c62f58dcc94bb32649a59722945f54143e04a2d817603aa4d5c74f118f50ac4d588c7022e1fe46eb82ea945332b42228cbe92533d047ce90dd0b5628b440e9575216628a4870840d219a35bc51784b121b605844944a298e0e28a2517cfe51f3a16cca7e83c71e82103400a90dd1ed63bac8668d6f012228b441a8a2f0aea1a241fa8501090928be45e85ab0d5528b60d587a30f221f2c4d6811f00ea209a514c5ab25124b643e38575111a3dac3564a138cda0fe4a1b48639cfe57d22ddc4f910c5098e2dd8262940311342b249df847e45f2147c287051e5c224dac1c11df926c64f087c7111a12b4383856c932b1f1c44688b0922b50f42bf944a8ee312d4717407b8b5601ea3a0c3a901221dc239ac40908790a361468a31150115be6f989b11c3e38ac4ca87410e6a1b5ca328d7d0ade369448a85ab104e1f043e380f1111a22c470994692a4637c24d8c5d31829265648a8da528de37ea09ad00502691cce0f2818f0e6525d62e38e408293088c3278653029229e24b9c0bb010525761358d2c871f0e3c8c4494ba18a10da4a2cf4b01ae4382492d0431c0d23b638888ec806700e401949198b4636aa020c41b0832113c26740338066010475041ad835a06a47bb491398be0e7c63e48f78d82370a15cc647057106867be81a104ae23dc0428fa483433ea42d594e71f3e1a3c1e384891e2200ec0d0490ba9ce15eca3c48f784ce3e4a03dc03f104e46e403d87c8914309948dc4077a372002403b4715804a1c5244acaf70db121462d389748637080418d438b87162ea2239c01508e5204631d8c0488eb161c23a41e18e5a07823d5c5b114e11ea63ad89f28f1b011c9a245e389ee178a16cc2bf1c1106460c882d8847729742a789de83fb07f45174111822208ea042c0bb010901e60e080788e77284c2604195802606520a0c20702811c8e2048edc8d6302ec35844338866469a38cc8a116691c5600d8918878b0e441e2470b91d626c2364c93f241511d62bf84748d8b416c38f40618b8a01820f0c73903c113463d595da867f089419f43a3831e27ac991932107f254e41d18cd50e722da40c98cd10d921d34336846108de1b145348cc7087a081c1e484d115cd1b260c7843f0d0a297c99083f90e72064c69b86c583ba4c748624685887e1cea336c3f91ce919062cb83ff1a39167e43b920911060e1c3cd82b9026e4d6a2ccc3e925b9154e1b08c6c880f070420382ac89d30704b558377080d122e2e693aa880f01e415243f386f21c621c7c13b2b250d2e119856f10ea23dc7024345954a200430892ee865b17bc34242cb927e242a14dd53917550a360fb81f903f628a20efc1df1f5212547b841df892612b478b407983be01e462341df851a077c31a832c83bf0b2c03c8dc703be53ec301822505364cac8f982db0b2e5d64489429b8c060b2c03c8dc729f6517c8a9962483bf180c165945f044a0d14a7d89b50e261c545f383650536540c8ce801b03be28b21a2c2cb00f216bc489432d859601e449294fa8597180c13d8225054618ec31c828d01d6564cad5843f28420b2c7c591d92f921f8436442cb85460a34075840f2b5601e411282ef05ce0424165832d050e0b6c00c8ad90db223ec5da8cf5132a2e9a196ca53099a1b62165c28d01d60a8c17394032b265084205840f0c7218ec03c8603044a095c13c826f0b8e006449396231d1612e42458b37207a3ff2146c079042702ec36c4079a97601e204dd78305cd01e604d80790176180c1128635080d01e604d821303be01e2109c09b0c76084c03c8225128a09064e88b748427026cb12807883bf180c13c826f0b5e250a04dc07909d2089404d82a30512077c12d91ef00fa01fc8f582ee83bf13a404d82a3081e500c50c843f00f20a1c06084eb0c22077c109808704822c1456c968913a1090684e8fdd1f6642b2109c07905120a8c1c7822505de0b9c0848cf904f209bc68485af048208f4428861a83bf3afc853909521723fac59c8b3b1c020e9410d92a50aa61f0431f864104ce0b2c3448b05047a294a04dc603181653ec2d9809b21ea42e47f58dd5008620743e594f92129026e04d94fb0b66180c605807909d2030438892d101d6096c0b8895d04ae0cb204dc40b0c06302c04d92cb1a2a258428e409b89d21c4203cc4e90c06077c14e859f26565ee41fb848900365cf48f194fb0b66104c22883e308b24b2c04d85991816034430889d100f227442448117087e13ac0358bcd06fa04dc12a839f2f920d446068749143246ac5b18af502da1ea43d388ab101219b41cb864507e5077e151828d010e)) (q (ReplayFast.packedGroup 6 0x21c445d886f113e1c1c2a18d89096a38bc7388cf10d4915166df8e6f1b125e8c43988b88a87097404e8b5d1c5a150c73297a7109a21b4bd18e6e8a87102429fce2d16ba2f3412e8e47013a2d7442d8e2d0a8a150c72787072f4621bc44f8d3f1bce14fc38e87a907f233842378cda8a7f185c1fc85450a7e337c2378cd6979b3924a9e8e4e84bb02747168b5d0a8a47a4418886f2f4637242a291e9283a20d204ece1b091238b45ae85a30a8a1c1c2548493095a097404e8e4908123954732425d893e12a438385a30a8a39342048e551cd102765ae8e2d0e0e168c2a2825d013a30442048bcc98231514204943d0afe512c72a8e52813b216c721809d0831097638385a31bfa10242a2825d179b39546c4425d809238bca1e857f0b062b2426d8da70a8a00ec72a8e7104ba376c5e68d272a3638ca5e6cab900b634148958bcc96bb216c713409d89ae10a41f08cdf013a1574032485b90b638b2439c7cb10e5216e4de8da7081e386c7d98dfc87af13ec42d425d8b7215142a1825d00aa08b4a8c83d6965b071c8bc925324492bc6305861a95df0dccbcc436f86de5082544c08f1cc528b65748323192d26fe12b80872b56564cac2886501825004973827c93430ddc544495fa0e65e622dec707093e16f24a9c9d92cca529a425c2052e89204622692e28e67380c91543698f1241320b5cc3b17f2263c0b5873306d24d9465e8adf0eaa030404395850636203443f8cc1169a4cec21f825a8e672e9c0b5c84b18760da447c8aef02d620444a98a2d137e1ccc4af86d909d64a1492a9799134126fe51680eb0382423c84b8171253a01e484c86651821254e40880c12eb5204622c8aef02d60e4421f88111bb2449a408c43f0e66257c40884eb2c365f5496192b700f25d8c4d0481199e6257a165cbdd063e2a9a0b5c81112a60304ac2823d0596082c57780c100d602ec09d816b19f21fd408682ea82d7082c06081f3087e26fc09b837b15e20bac08b8b2d154e304c100963302d52cb636986d912be13ac6794af185ca555a165c0c105965612577c81106a208fc577820b15e2004c3644af19ba60bba577c35107222c5cba480790e3d212e4258351080d2046060965d10220b12425c98f038232fc1b48c3b26ca1ccc4258adf063e31624d0c39106920c7c5968c2686930d24578495f9c6a2bba425c4e9072228641ca8809101a20143d3887f0ff2212c4af95a91979257e27586d9017609bc05d84eb145a56ac8ad484b89d2257c060884b2a9226842a8933b169926862758b5d19024cb413d961b0591212e274858112be1ccc0e0884b15de2d746778c8118ca50344d08b07859e5ae2425c9e72d8210fc96847d586c25f2a399c0c1047a2364b2e82c5017634222b2c5a71c190fb67f490f11e8a43bc42890ce86cb09bc6e342ed85da12241f6943d06ca0bb42b1d1bb0e663e7c2498fa886cb0bb424483ed06ca103c206884b2a8250f4175436585da12241f6875b13e654cc3dd889885db0bb4207905706ca5e62176c36505da0c6682b979885db1d6c18c890d07da50f48c9801505da0d4400883650da615940ee8563263259dc308840d214a2c1a2b1c45718f10d96614875b131e0fb498c800f0dfe0d942268409081e00343ea85e92a6e3b0c7748ef506d652021b2c75b06324c64b3b83ed0abe2434a3284fb23260bac1778011002a0d441b29447112654cc308840d23022c1a18cc3ed2632003c3ad8319081e1f5403885c730120c6422683ed081e1d6c98c800f0faa01c400681db0ac613f42f48ad9174d0c66038875b0aca076c1f68c892632003c18c862523b239acc044319a0ae1f542e3831899134c64007875b0c5e115c63c90570faa15942e38fc298f3595cb3c4c6b82f60cca614c75b2cae18bc9c44a41962a07ec0fc8a40983738cc01a945a87db18d43ad85b107d91cce8dd8495095a43b22b7c56f0e651aa62b786a895ff15bc57f4c158ade57ca602c56f1b0906662b7819897d715bc6544be78ade30a25f2c56f208923a62b788e8928315bc4a04bc38ade33ea4a6c56f12992ed62b78d1892e315bc4b846278ade189a5d4c56f23c9025e2b78096971f15bc5c7448f8ade123a38cc56f0e311cee2b7873a83c315bc0f049598ade256259ac56f166904362b7810c974715bc60d46058ade1812306c56f0c192e862b78d2a937315bc4dc4b8d8ade343a4bbc56f12ed0dd62b7837480cb15bc03248b58ade22d244cc56f1131186e2b7861a912715bc44946978ade1a5a43ac56f10e921962b78864907b15bc41e47ff8ade1ffa3fac56f0fe91fa62b787e88f7315bc3dc48cb8ade232a3ccc56f0f311d1e2b787468cef15bc33b47438ade1d0a39fc56f0e7d07ce2b781f293ff15bc4ff4b85888e33ca321d3bb08de5c1a2c0c64327ee1604675853119d123162b788c50d2d2e060f596bc96c70fe43904b5b962a2fac5f24b3b9d763c1a59ccef502be3e9a59bc56f193526860fb95b0902f004c011870c9023070432e8fd51a1202ec13843b590ee1fe41da47678ece0cb23cac6db0bda1c0a386d07d1cbd14f6298853c8beb157426045e789f2385a2b5c4f90d824eea29ac6c1142d0ed6977932c865f0d84be441af835e0cbc77a41af835e18cc5fc41af835e3bac65f80eb14c236dc2238cbd2a723bc48c6903d0c762fe2197cef117f2) (q (ReplayFast.packedGroup 6 0x21ac4be8847129a0aae1bb82aa873b17ac3af809b0bde021c162814b0b8e0704007824f14f239e4145837712b2165a093c5ef010e0b140a585c70382003c50e86cf024e07861278a791cf25e0459b8589276d049e2f781c1143a083c0ed85eb0ebe026c04382c50296171c0078d99024e13fc16a92810c9e21ac423873a824f0b5c2f5875f0b8e17bc0e0800f0c9e41c443588470c1645ec2f3409b8bde021c162814b0b8e1d7c093812d11ae0e741278a791cf25e0404d933506ee224c173409b966e078404d439d825a17bc04382c50296171c09381310ebe17ac0e0800f0d86185c50e85130ca62ddc88b873f052a2bfc268839c8a2717bc0e08087058a052c3618617143a171c098875f0bd625d4289885a8c2f04b409385c70bde3be41bb825112ea006cbd2439da65213fa162c5b1058a04c4a1e42c5858a17bc3af820d2aae0e72162c75f0bde0b143618617180e4fa456942c5858a19d42f285b10bde093cbbd8e792f0200448c98131010e071c6039783166d0b162f2875f0bde0b141278a790dba0b1cbc08af728ca186c0e386332f050b163af86c3058a185ea3286d6858b1b0c3af85b10bde070400786170ebe0b1230bd7730d0636b44ba454b8ade12fa200c93917150d3e885861a869b17b47b2434b80f24b0a17bc49329710b1657b86cf05d622d45d0428f95e2380a0b9c45102e507be1c489fc82e705cc05d81c104de48fcacf93f3017656ac0b981c104de602491f80c1058a09ec22c82c1087e07bc147840706a2286413787310c7e1cf40e0827d0dae13ac1a589c70ab621dc3fc854b269202ac1a68801109a0cc417b8b02869b2a4418f8b82869728645888b8b17822e7c7428b9483df02ecad5817304de602422c84d3087e2c5454f827d0c2e3eb20b9c2c109a61ce439880bb27ba0d2c0b982bf0802564c0f789691ae60d320f7c0bb044605cc1a784590cba564c11e873127ba0d2c50c81c10582134c21f85c10c7e1cf42e9865f0c2216bc20586d7124e1c4427581ef2b9e57946f0440188b205cc32e834f047e0afc060834b0e624f7405d825703820b042699593009624d405084010816197cb828a05235524d61778223005a5c44af48e7f0cbd05ce228817291df07045988a8b063e2d1a0b9c1c10b8247ec0b984d308310d2e05d81c109a611642e0820b2b3e56140f28907126a0d2a1a7c1c10b8202ec81a834f2b3e56221a7c1c10b825a2426980bb11de4fcc15f82c10e72564cad582a912d20d34bd6834f05ca2a7c722496986fe2d6c74048ef838240d42e095888cbf3f5415444d3881e16c439e8731038202ecb8986d72cc24fcca32845109a6196cac991891a120aa4477896905b632e2269c73d0e62070405d86d727e6564c22c94651cfa4624275843f0b82174c32f8607055218fc269835117e631969198bf105ea2f4a60ec2f517e12fce60e8cf317e5309e26d84fe905f203c4174c1186c20b6c1744bcd89721a5c2434b9b8bde163a5bbc2471c091e2636a89610d861e225b7c3632d912d7602b843c85ff113cbc385ef03820bfa596d78705fd2a3e0dc8c02940740143c691b48c9b1dec40243d1808a0f44492805d01c1125687590f71dea3e9c24a90988a27070400781152c46193428947758f8e15d43ba4899a16a4c547f347bb89621eec2894719807e280a2fdc5fb1b19144e38c8b351132249c26c85129407209c3e487a10f8221246ac8d510a56470a4ded0891fb6426c4788f92927738ec44948f98b525bda477c40712410c3e187826e8abf11342af48bf87f6320a445c1c1001e193a2cfc2af11f2196a04ec09d0b3d222604e9230910f02749ac484d813a50ca0ebc09d03ad1dee04e877a8f3702743cd482f813a222a40cc09d11111f8e04e888686075ab440c83032f1918862218a0286070decb1d83030c421f8c007882f11de22fc42688efa2ea10ea426c27104f2019c9d9482fac7641cc18187e3001e45d4205843d117e5e62181c7e3109a26f43108257000a0674181923d2786023422f8a5f1fca20bc7a043038fc621344de8621000a067499586250c6a04c41bd845f04ae0b9c18188ef148e448a477cb6111dd0c0e181847d081a24ea4dec6210eb217bcb2b94da83131d5c0c4484d8c420decb1d9073270a21324dacbe5276525de02c93b29277438c7f28f41219a16ac24848bf8c4a17144a0489f9dee3b0c770893b1d3521ce5cd91ae90df0af44bb4621ad5a18843f1800f15de5e32310c37b010e21bc0e387591b8e0deca3282e70296171c39286730ffe1882437c37b0e3e16bc1bd87e3001e021c6e384cd206a23ec0e3837b000a04c427f875720aa2cb2436c62f14bd216e4fc81afa09206ba426c819024e0b9c935888090330dec17747e386f6082c49f9175038a251cac2425989d60962076c0eb01da030c0b8471daa2222fa352c6ef2405185e5478b772e022dba0e8c75103a2582a210c9b50841178e5ff8b150a62300a2a2c54519a62d4c2998cbc8a8b3e346c98cc08a8717144b68ca68a7f09d45d2449582be03ec24a91b889c72d648d143bd8bc61cbc1de44e189c2475c27143bd8e5a190a12ec18f0fc502766a689bd013a09747168b5d007a168c1de881910de5e8c40e87cb2512372212ec09d16ba38b412e853f0812150c08b85448a8738b45ae809d04ba14fc2048e6f2f46) (ReplayFast.packedGroup 6 0x27843e3888d11624364a7385b321c226c486e425381c2094c7ce40e1865202ec07084b70539038604383290176438c03e94c306661a3c34890d92102038455c95412caa082c4654333865202ec18890b321c63f9484790df0d2a2ae4891918686530114041805b06520ccc717837c8667021c7f28257241d0ca624484b72166021c12b8c628623346ca378fe4853b346c90842539ac63f9485988f121c509267838b3b0491054e244970524a627e20a7c02b0875053662891fc828b15145308cbd191a4c0c65f410f8ea2155c9518668821b191c5e4410580b6043c3f040f1828a03c4082806303d6076c0f182eb05de0c34086885706ee0d841bc96b728ce1a2434e83d7029a27d428d8580829b3e4c28d814d0b0200fc7fb414d8a3616047fb9443223d051608280630b8e05147a78252828b04142e38145029a17b4078810500c607ac11e8e0f05d6230c2aa414d81e2076c2f6810500c607ac2e38145047a383c175869f10ae16ec19483c3151905160ed81e302a503c62e3806301e217bc129830d020a0baa087c2c725cd03c6082806301e23d3c5a240f181e204140f5961b03b607243ab91f900c6171c17795570d6903c607887d1020a3e4c2e382232d12066412b861b0dfe218c7ed909b0d1216ac353882681e3171c082806301e2094c73584cd029a05141868be31a9503c612b81051f26018c7ed909b007e34d411687c10f8e03c444688b12122136c087814f05e20c345eb41539e9e21d2082c5c700c60a74973833b058e56ec0f5929f0ca60414199825302a60ebc18886330832106c2e382230cf6113c53843118b8e018c97381eb253e094c1888223262219dc33c897e875f023404f908d1dc63f6c8449311211600d42d683bb28de19e440983d31f210cee14e8063020a0ccc19d85af26210cee14e87e08667054ca3280490c2e371a194cad126fd0a7613682571dc63f6c01a97fd0b62112c84d90910b5642541168247a87e0bda0dfcb6308bd06f60de81bf03e5072e27d9412809f10c4a3285b105de0bac113804f067a0b4c16d833b0c36134cb898f530cb6003422f855d1769033e24195db28cd013ea3282eb044e1b442188409081e10fc2d881cb0c36134cb8980cf078e00341d794e70342122432a8f532742217c44295950d120a7401f9443009d033e12b82eb044e10fc8b5826f2b02033c24484b12b4e355c7a98d35092a1a24a218fa9009f38a47a6906b009e43b2067c2eb2326004400980cf28ce0832067c2eb044e0bbc11e82d71ea6091c22f80cf06fe157427d825d090208362b18bf88397519417582ef0e72072c36884310b62011c1d780bb0d62401444941cb8e721b7c167822706a21b44218946509d610fc2d885d30652211c2e385e904fa347c5bc8b7116f62db43a586470cde229c3fc8c6b06662c540e5820d04ba3192194d46522d61a7439c82270da210c4204840f0b6245fc37e85f10f7617cc12b85631ce6355c69a8231092a1f243e385650fee0ca47d487071f450ca625d819d06fe0e441d08329140a37b225dc7a1023e12ec6974431a8ca102420785b10cc2260c63986750cf6186c2bc87bb22d6158c6ab82eb0d3a41c42f98d0d086123363ab89f290e70ab4490486f8f06544a42dcdd3038520f67aa8f511eb21c6479045178a32414428b478b9a7643d2385d0d921c63f9438c8f9c8cbf3f14889914f1e12455415991568c9f007492444998b5e09e2231c4630932303a30bd77b25ce586c74345d9a7921762030c061086913b6b0d84b118a101863eb8061028e43121e8cd030c350eae735827c834f4dfc137419fa8ca003c2d8800d2b2a0fecb0d83d108f62b12027c0fb075617e42d3808f007608c490992d91a1a13b43e087c90f8a02dc3a587d91ace1e3c3c58f1928ae1b940d581a7033e1c3c466879703ae013c06f45c59fe237dc85f456f810e06ba163c2c70d863082163c56f0bd617942f7865303820b1cbea8a6d051628722b7c75f112a49e22a5c359123d144e2d3849089a31024207909b1f2613447ab910f007244740d594730f1e1f2445c8ff889a3426c2d18f931e6e4254846803903561c1c439439d84d229721b7d59306dd074608e852f03a10b1616282570727021c13e42c584ae021c16291a927f50b1612b80871b8e47e40ee8e93058a0b249fd977b0c36006cbc142c59d260d6c12b87db1d1e021c8fc821504221d8c53c8a47048e3e42155c5c5107a2a4c8bf403d807a00dc0218e98848f4f741d0845e83c30ddc15241278136070400781270b1a15fc4ce41278382003c04d875f024e16142bd899a824f0e4c093414984e2341413c41279ad2026e2f78087058a052c2e381c1001e091c50e86cf03c217ac2f78087058a052c0e0800f0136193c16b8148813717bc0e08247143a049c2f5875f0136021c162814b0b8e003c4358847055656f44b885e70ade472c2a58bf88557070400785ef010e0b140a585c70bd61d7c4358847048e2874367809b06060aac3ff894d05aa012c38542ab8136555c6cc4247824e026c2f78087058a052c2e38303073a144c268824705560a24025886e85571d7c36185eb0b8e17bc1648acd12fa0aaa268c6c30bde13444ba4513858a19cc33a841a824f17ac2f78087058a052c0e0800f0606076c093839d1b3236b4268c6c30bd61d7c2e381c1001e)))) (q (q (ReplayFast.packedGroup 6 0x4a7422a85450a66040c9324455809237d21e9cc6d159e0c7c62543cf808a2d9c02486890a92095c00880170026374c67693832502076c6fa86e713f215143688a0111890c0674082e705b60c0218ac011002e004c6e983bf0b5e011402489b30c6618ec3148e6d2d121f847c78ad9062a38841728d5c877f18ec00880170026374c6768049008a4fec13c8ba716122ec4299912e875f011420395ab10520b947fa434d8a66392a1a1c76111cd0cce1bc9238860326cc1a892390655094e20d8903083107be297886683171b0c2f68746811317148cb80891fde37dc85e4089811237dc45c90b1145e3cea044cf1f1fc63f7c41592268087557c29c8476803f007c1b5801f1d8600c478f403d807a38c476380311e45007e00f83330112248a00fc01f03de0224199959527663414043800f031617a42f693a104a6010c423861b08563d4c97084750a71094e99982a90b1a1954147404386664ecca328043001e021c0c4802f060213f409a8be504a50c06502813108c507be0f780892c360ccc08293b283df007c2049024833f0fec21e418b803e1144007801f066600bc0419595010e017402b818b081610f439087392b6a3d4cafa844d033e12cc61982e505b652dc5f3419f81060174aca800f026a13fc5f292e11b7211e20c5d61b08160412021c0431eb600ec80140438086282a083c75706e61cfa044c451003f0ccc083818b09fa12cc0cf800f27660224aca805d00ae016c00f93c90876194432c837d0bda0d340f782e5054a0d0c6b041efa4ea002a0cfc107031613e405d819f26fe0df20c5c02f04260c040658082820f0ccc08381ef03150c06b0d93450875062e0c580cb2765062e42c818a83df084c083c1ef018602ec0838333005e067c02e97972bea1b544b087d70ec213fc51f84d706020b9435091c906fa09548d1834b0b6a223a180c30129e9067e05d819e83df0ccc017800f01060224aca9005026a01748da8be527921cc439c86550cb256d44cd859711025674a5b874504a5041e199802f1c5e50f42c18107033e022480295b52369067eafa8840820f0ccca1e8583033e15ec01794fd1c5e13ac08b890b00ba5e5ca3b878d2b764fcc36980c3082e284c1fe802d0886041c3a18317182a07d43e697990daa16043a483af03de3fdc01d8f54875f408401d8f6883df0d440f783610f160f3c477855710f21ec4a9492a919090cee5ed95c686670cec1998f7c867700fc22a433380723c7a070c00f01c2117a194c84102e10c464869541139d0c2ead598088563034454480a683df373c0f7429d8e9e14dcbf5425386062a3a0b2d5bd2e0610ea030c1651b8a018400686d880c3011c030825308120414228808284a7059414e84b72c3501860b28061096e0a720cfc047038219445014061853a01840cf81c10ca2094a030c0610559067e14e819f00c245c214ec06110e5091600f861f01061f94b4e82452ca21722030c06102ca12c425b840d1291018649f816500c21b62142c17114bd0186206840f008e018400642538f1a2b12123c40f001506ee343889a82cb011ca7a8087008e04ec041805b287209c209dc93f02765082090c995104d041602e8b5c81ef117c1fe843c81c3431439a407784da0412005d0e3001604847ce80e121b6129c23e81211f3a423c7f280e121b6129c00590b32fd2358c775400b80ee002c12b80851a35002e0908f9d1fca00fc07090db211e058c2d58e5921b20bac16784a71c16209c0b291b90f821f243e3800b01ee03d43ec87a1111a1fdc08f856d0d560c9c06e81fb267e15d434582f11012203467287f303ae419c18582b1050901de0908f9d01c2436c84781631fca16ac01f84a71c163bac7c88077158e22840b287c90f8e03dc07a82050f4222347a0811f0ada034c326933e82430a7487190dd03763f9486f85a1024212d486c82471fca3d0401d81bb1a3608bc86f4121853a53fc0dd8d1b04a63f9486f85a121c2438c0909081287622f43e597231e8104860dd90e321c2346c1298fe505ca428c38490c302410a760dd829c84a7038486d90dd093e438a0ddc0e121b60c4486c81bb0912123412941bb9fca06ec859831121b2438c347850483770c4486c8fe501c2438c0cf868f1dd606ec847419f809202eca1c800d033e003c030d61b00c10c467f280e121b6437418890e121c6127c383856d1176206c194877121650ca602183be86231dc407090db21ba42cc24e8af70b5e3f9498a82570fc235da129ce2f2165038687190dd04a63e742568fe501c224a4775425384a60c44070827884a7438ca3290b321ba12a4129431186660c4419494651ed50ca6199833b21c50c461998f6b21be0ccc244832901c23bac7f29121006a0c4485989152bda430219dd0b309524372199c3331f3a0cec86f8fe5211e438c2d0832901c23bac56387c70f8622343b7943b12ba420489b90c086770ccc7ce946504a50cce0708eeb0666057c847433381c20ccc7c88a9686673f9419480e109620ccc8594329a1b2438c7f285ab06523e744ca8fe521c603847758ac7211d0ca686c832921be438c7f2868f01c23bac8478ac70f8e2234891957c86673e4498a4329a1b2438ca3290b3092e094e0708f9108f90386070825306520214a1c8257091212c438590dc8653094c8718fe50b5603847ce908f21be) (ReplayFast.packedGroup 6 0x12c474b84ad081a3a942078ea700221ccc75794491d46107c2d588df0d563a742ba95410a020fba399c5ab045a1f1c4468719aafa15cc9a64715a29a3f0425d91428e270bbc175835b28cd1a063ab86808e17120c173470988821c4232dc65b15d11bf60eb87e7057104369198cf3021902a68798fd2800f001c05446f784ca51ba376c7e104f91b7e1bc85af05591b5e36b86c58d8646a2353d1cb0111026e04d80f08d4319e40e0800f0eb222b438b469b8ec65aec5fc41b181a606c2343cacb0bf91a06b0d86d72faa041c82b464f8dc61d3c100817d06b214ac2bc89f70cf6193c0da459fab6a167a33dc5792daa140c99246779d2e3aa475884bb1d3119b62d9943d038d04a60658c55018e04a20cdc4b109ae066a333cc310042310209dc07d00fe251c071813b23fe1fd44d7465b95aa0374567420397962ffc5518a43180602dc101928b194907f60fe8a25146d195e37686eb1c0625822fec44523d916ee27d8e568b172e9451c8445175d10f68d4875f163e222c4354165849a017c0b24393887a0e4c21e82f30c721f844e6443d8816096c30882f30c7618e42c5843d282652ec7108950887b2ebc21f86110666021cac995ab087a48ac28e8b99175a2ec45d28bab0a46244221ec6112d3e1f841a5843c8b170bcc31c840b087e096c308844d08a21b6447d969f0fc200ac39081eb087b60245c342ab808e428212dd61d087a0bcc12d85fd2a5e003c31486390c665a242dd425b8af616142c3858b087a096c7a982f31d261d8c8fc85bb06ba077415546019ea600ac755425b8ed2096a2fec769087a096e179863304b64fcc22f425b887a1da4319825b066510f621e84998bda1b6221ed1f903ba4fcc007876309321da432b86010bfa188c45a9797087a0cca24cc76323ee07749ee84992cc21da432b865b0bfa188c30185150056468c137465ba3ee07749ee84992cc21da432b86010bfa188c3eb83328b771d8c2dd46578ec61c0a32ac47b034d193e08d91b311b514a646585288c8305ec1df434d901a0d343cb93988c6f0d8442e46278d7a1a8230fc6d50d7a490a30bce151c02509c7dd460d8de61bdc39945e782f61b9444443e18ec65e221efc083020a117a1d9d1e32d0604120cdc3df07c2161c327406583360192014d043124a00a423883b289eb0d8c169964122e613d22e4c6c10ec6285a2ddd0750db516b627e8b00811713e40454579a67e515496e42b78efa4ddc15b4221888e08840ea91988adf07541104537837227e4609452990ca374a166c0b103a646f41664505801e4314199442994922da2133c429083104867958f771e363db4133812089ef140492744db978e2f541aa8bc889a72f9429c4329887e0ca225dc4930e3103b621f80ec894f179c9d5449f8022277a24ec0130e29125e258891488e7011c4b9431b8ea60c6a014c02908e50ef627b83bc892b3afc3f64227887e314a0cac9830c8104be49f812e804b00940ca4197844e065a246cb0d161511e6277852888eb18dc31343b391d60eca150cb8f13fd010e02189b50542011409a42a180860b94259812b02620a841b683612766016c1be80872b2a003c27e86cf0bd2085c00c87990d421bcc0cd42a18966010c172800f010e4ecc02d837d0bde16bc0cc86cf0bd21c4c30686a110c5010e246804308f211d2021c0452766016c043837d0bde16bc35885d300ba56544bb848d0c0609ec007847d04ae184417382cf1d261b4470185e907a21a7434f82db0d8a18fc91282a12742125429c804309fe372c107843f0f3205dcbfe95cf14460f4c3a586e50cce1ff419b44958bde095c24481312b4e245c7fd448d854a12321e8c3d11aaa186a246cd05001e021c1be84818b5e2f9a23ec4b71ecd11e6aca93c30ca6596c9d087390e7a003c022837d066616bc73f86572c9a3c3223ad3b32b2a25ac9e144638b72118a232d69f03321b3c4dc446384ce524c4f04441801e10fc52f83f908820f04209444187f2064cb2291d10786104a1bac375087e11041fc866d142633fc39c865908de211428e4441838210fc2a78171088214c479981311b150dd637788430a9e0dd4377843f001e297c9cb96450d024af47a94375858219b4507837488ab1f5c39c92e082ff191c0bf43cf85de005ca7a43bfa67e0d649af87ac875f0ddcb64408b8d82022a158d49d05610d0605b8e5d2ec2174c1a08876869b02dc10287532e8e0bd440285d30683482423282748667117c52f800a802f005c08182e50559005e022833302060aa400980170c0e34249994017808a0ccc137810305520d041458287047a0d3413c8257002e17b470189430d12005c83a827b0092004c008811719da374c1d7861b0d3627e42a443afa82e2864bfe8a2307a61514725931716790d06022833304f209bc2e3825702060ab41548049002e004c008825506824724361861b282e33b4180434d8206404a199c103055a0b9409981030092011419993fb04fa0044bbd91c926220aa47ca8015075e15bc4fc9249166a1d7c266433382060ab41b096d12026004400b80131ba633b4154827b0092045cbfe8a95174e2c245d88b91075e28c41a6431596b25f82180c4c92dd1040e1df85af008a0c545b38011002e004c13785c7066626cc12b8dd319da184402480191cda1a242a4830106a20a8c1e782551446)) (q (ReplayFast.packedGroup 6 0x59c2288459087e07040e789c90a21073e2788cc71b765d5c7e940a988b21f742118451087e07044548ae515ce2b8c29180a882bb11442458459099238bc20786c32c7a16c40c485e900aa102422c838f2b26249c2c090ee8277015413c41238246057436c412382ba048c204840f08a2116402a81f102760f044b084ff07c2564c13c851d03ce03440e78401015614b47ba916522922d7c81741f182ba103c18c41e78b9a129a0d6c459087e07045d78b2f19e62a645d982012e8104ee537815d0276048c207845900aa564c8c48279167243dc54c8a77153505760ae8409081e116402a95932cc20684b3090f70b6217a40c489270e210686ac98bc31c5e46220aec5d3024607049f98e6b02ba576c7c7415d827607045d7843f0cd622bc43f845108b2255459789e7175904ee20780550382095c09d8e6b1da904ee091840f00aa43ec1358ef48247103c84c4121841656140f281c2823f4e8499940fb867e597207cc5f70b720e9c2cd87bd00a60e9c40f876b0aee281cbca40f5809212d4b5596a081cb170c2e089b92e79038e36c84b32bea5e2424740a7811e4dd4ab6408d802e110a03ec5952b410186baf8aa880ab0154275821280ab038c02a80bb010e57d4164896129861b6403e807f04ae039403084e9080e0d841548271081e102c31c862913ae1b2c12a85870b6e1aa40a982eb2cfe2eec55c908280c302ec04389612bea530c9f9805500fa01fc12b81c108a20184207810708165cf431e80a70276275cac6815316b60dfc854909f213a16e46d7406188a2116405d808712c2530c36c93f300aa01f403f80e301a2062407a8e050b9a023424e84a709fe122407c89a52d922d6c8558f3900c24dec84e40f9920227246b840f5a7e60e2422c93f3013d029e02a808701c603947ff838b135d027e21f8b6a80ab015422c8225010e038c07280bb013e1fa467c88e90db212c4613409f81760df402a845108b201e4043807d00fe095c07180e501a2084c04f919309fe15ec0f38255055e05ac2b186951809027e910840909120f0492e84d10342355c42f95770f921e843c7809f123a26b413a90d6813f3d1c7a689b11e910156043807d00fe038c07280bb08a201e4112841900aa027c26786f30a1e47841f385b508b501562288419013e133c01687e908ed00262a28df48007103420785b300aa11f41e394e7091203e410e80030122002401d80a70b5603ec11687c1103e21243998fcd1f8e3f3c347850308d20fc4261841f01ea3efa07dc0550012029c23e85b329ce0f1c24480f9081e103410e8003007602441d48047104e1f243e387a10f1e223407d811f135a034419d411f8e32457207dc8270f8e22343e0803b04361a3c25d80fb0ed6013404180d100f2267cabe9076814f11f42d994e7078e122407c840f081a08740018fa9014e455c0ae9150814f11f42d994e7078e122407c840f081a087400180091cb611f47d4803b0122103c20685b3078e087424494e7014e457c88c9161035627843e087c9103e1e3c4389488814f11f47d48091081e10342d983c7043a12240539167223e27843e0881f10920fd42ba9184814f11f40ae8fa8801303e423e85b329ce0f1c244840f081a0874001800920623ea40ae902a80130244207840d0b660f1c10e848929ce11f40538f871f063e147c4868f0a06047c418882d109e20846a484690012130c07a8d011efd047e23e8f870b66539c7c28503081e3e0c1f89475083e3dec7bf80790f19029e048840f081a16cc1e3821d0912539c053902d2042409c2ce868f01f622c4459881f109207c4235900f098603d63d2878c814f06ac01c8091081e10342d983c7043a1224a73815d203a37048148121106a20c441687a30f2222343b786310246047c053957d0ada03d40ff80d50d161a3438285db03ae198c40c41218b66539c207840d078e0874814901d0912011c0f88aaf2019000e0018f2d1e1e3cac7988f290b3a22c434785fa8007000c7bb8fa91eb23dc47bc850301f616844f08cd90f8206b440f884900c251d46f58f35210a01e430182a30672565414f40038b56048478e8f1b1e2e1a3c28182f7116622f442487cb08da000c11741218b5620f411b81211ee508de41387c7111a00fc25d87191edd087600680bb055503e62d994e708fa103407c8f631ec23c947af84bb1e2903e62d983c70912539c23e840d081e087407c82370556003211bc23700760ac41f78fbd2bda3f021f7c5ab104e1f1c44683ef116245021f7c4bb0e2a57b489c42b19f52452c8a691cd228909d68a0910d1c72451a11bd00b202a406c80c868f137508762d983c70912539c23e840d0f1a03e603c80d101f2267c83240f99f02405c80a8039035603ec1584055881a103c1f7867722d6015477b85ab045a1f2407c916b0b5608b43e4878f092208dc58d81ab1d6903e67828eb9095a35ea02ac67722d60fbc20685b31d963acc76b8ed1012206ac0ae84ad1d9e12c413a8ed328a60044a248ec900aa171c36886cf116a1e7a02acecb07523b0410e80551b0203e476295412596033a13aced11d6612b42068ecb081e3b342ce85d304ea3b242dc878503e109d6258877704ea2e9a0f8c5b9083e15340f846778b6629ba1f7c5b314de3ab433b84b129fa3ac474c85ab1d3e45ac11687c7111a1f0440f8ead0cee) (q (ReplayFast.packedGroup 6 0x3ec02a827902e609bc2f485ed013e00a422c82550182383c1a586bd02ba005416e82eb0256042c78697d504a65f420aec02900aa1c3400b804a81f7015413782790bda00a422c81c10d86090cad58d9915fa564c0ae82910806059a05ed3f3017902fe0e095c2817b300c5f6809f162a116421f933f101a21fc99d8bfe813f0154ac280bf017a564c10580fb013e216cb30894e813f03ec4df816b04ae01546e384eb08b2027a0b5c05506dd04ee66884f305c103ee02a89a081e70154079827901f641344d093f301ce04ec1858f8e8277116421f8b8881f701540798279005204ec216937f2b7a172c3ed84dd06964a042da80fa827703cc07384eb02d6015409d827913424fcc22c843f0faa06820b5c05501e609e44d093f301ce13ac22c843f02d6094412780632f5a068619589d11ad505ae27580e701e6015409d89a127e6116421f816b2b565eb41958ad91ad505ae02a802908b210fc1268f8f009a3b8c84c90972112422c333859b01a255bc79b8813131a1db4048808f0e3904ee9f9845900aa00a40e080d100f2048413c813b0816564cad5816702d63e3c771909721123cdc896905e82d7092c0ae8d9882cf241c050415d9c0a0234025413b8446093c58f8018824357d41a540f381e613ac9f9845900aa10fc5e283511b6503ce9f980e709d6116421f8dcf1b65039e27580550eae486407980e7024209dcbcc896120e60d4438b861108a206b2091cb7f173e408c17a4121931e0b0430d8055038223cc32b80f316e9039e90c82c10446048c30d85c70cae1bbc3788beb0dbe0c0c09080e68247088c577831881e7095c02a80f304fa04863ab82c10052070493681210c361b3c3f096890dde1bc436f871f024646a44ba82d505ca1cea091c02914224b0a090c7570f120d2c18c40f38eae0b0407990730e7e1bc437782572f324864181898f01cf116450c85d309d610fc0e0812102d632fc5f480e682430704266802902a503ce12b9219058211641bd8a1913a20d44275802908b210fc0e085d30c361334377815302d632fc073c64705ea039a014c02901e629bc2c1857f081e102492e804900aa564cad581211dfe494c105852882430154ad584590052103c20480f324ba13fc9428a6f0af61144be88b8107c6561429c4113863e30aa079c11302420d4407980552b26462458a8029081e0154091813b2cc206240274123805213ac204840f08b210fc0688b7324c6486490f411380aa07040894121881e21ca079c407163a01540e080f30227095c1d589d081e70154090959304f600a4204840f08b210fc06880f306f2044c1b081230a3212c4585926282472ef45c98bbf10022c3a089c0552b260894204813b022616c45f085c7124d03ce1bc8409081e0344931850100aa048422c80f302270154014827905d605cc36786d1129903ce28097290f0e149458940e7a4663282054cae915062b5429e8ae480534fcc0549093081e114422c8055087e00a4245893d084603cc08987dd02461164054909308a200a4245842302ba080420785cd01e60f041e1893d081207046688cb30822039c0b38ad7034220141198dd11881057622c8ae508b202a484984510052122c211840f01e6044c3ee893d00aa10fc091c53d17862d3a079c4590152424c228802909161322014c0a92126103c22c8029183203cc054909308b2048c21140f381e611640ae8ae48343586c96141679c7a0e520aec201070203cc0548409081e114422c8055038227946688cb318ba1d4c32281130246334c66286bb02ba20141ca8bc32e4d057642687e318f61b8c9658cca81e7116420780a9212600a40798c19087e048c6e183af02b9048e0148409081e11440e083c3132e048c154896e82472d9436c97d52c3637fc3078e0281e700a405490930812103c22c805508462b54360909309e6270c64683c302263484b9b93bb096a36f407940298152424c207845900aa0894073802908462b542798c8d0786044cac995ab17864e7cb9b8b4308c21caa014c0e704f602a422882090eaa048c0148add1a7a2ada014c0a92126103c22c8055087e0abc0609585005237640b582ad06a207bc541402988b2030402a95852b56564c11280a9081e114421f83c30782059c145828902ba410c014978709cd05768498b4f022614f43ee412381ce09ec11280a92126048c204840f08b2015421f80d109e60574157816b2b2656ac5e18167050e068428c811311d9068684984b521363e4c4fd816111463bea0aec0a92126039c27884f30eaa082413d840f08a210fc0e08399101a2014405887f241222ac0ae81a1188630f4bab866f02261b042e98c452456502c3218c3e8343114402a843f03824d3c65a8c572eae19bc15a85d3046608d429f415d995a4d3c0b540e784f602a4228845901ce0572079cce31f25039e22c80f31926015406080e703ea564c22c958504f602a42048bff16a60a1c7088c7b2e4a0d4c3fd8cca82cf424c6e190952682044c502415d83822b946498c4119a232cc9e09804815302a402a827900aa02a42f496610812564c2d88927081e06240d0845901a21c4493140a980aa371c4148f8f00aa070436c80a91cd60c2a0adc45915c902a62048257081e114424593f30d8658f436c85d30b6205cc0c4954b1f7205742f483c313c60fb41e180a902b6) (ReplayFast.packedGroup 6 0x3e642ee8fa4829b422c84b85dd211104a60948147a26a3f82094c1290bba43d42558fec82531adc85d84631fbd044e06282ed0c7649d2062c0c524ea044c062c0c5024310fc486411394be103421f82ab018a297c00785b307861034089812100320f741ec8ad917724392090ca5f001e10fc2c3801d218a1f5c3988a1f2bea14d432a90e4803b00740a383e4822710fc52f8439001e10d4641894b2ad210dc50f801d05be07940ee8bb521c90316089840d001e10fc2d994ff23260f1c17580110242297c21c8129018a3d4c52f8659143e439413782d704a90316314843f14be003c3eb843503ca07ac0a680192c465bc449386990d3a1c44272861b0189053651f8272825349d4090d4ff05d6044c206843f271a048409485172596342ca334129824253fc175954104190486089843f271a16cc20694ff23260f1c175828d0c52005400782ef06c2048400c96b715b204a428b953909062be42c541298b6653fc177835105d60f1c089843f0c2255040948b1b0ac62d3452b8a731356296a094c56320790486a7f85b3081a464c175843f271a00442c386990d3a1a7c16b85171cae0c443b086d507ca1cfc8c08a1f000639cc09082271452035c0ef41218ac62882089c113024253fc6034121875e044e206800f087e16ccb218113047204a43eb41138b66590c206843f29fe31543eb918d14bd031613c80c4821b16cc175840d089629bca7f810d001e0124173812b0262053472b8351081a003c2d9861114be21b43198eb7125a28743b3823b125e0dfc96595610e224c92086c2eb0b660704a7f8a6f081a311c02340fbac36041a079c31f280d011e01480eb006602ec01485b301d6011c142808729860912073c4fd0db1031632f83eb21c903062d896630c3502fe52c8a39064628aa05eccd506062d52054c28706c2064424f80c4813f05ec0eb409d8052186202ac72f09b22cd2019c00b005300cc014809d06f2015204ec407005200cc02ac05501ce371a019c029131e00cc03c8029044a0622019c03300aa59842758681005100ce01482c12586027c22c809d143210fc0e080e7015200cca0c90930ba641cc1a88c01021a1922055d6d90cd502a649e8452813b587401440338052039c36c4029817a101c01480bd06da325c019809f017a0db405f843f068a2cf2019c0bd06da154a014c351017e10fc014891f013e00cc5848351013a02fc04f8055087e09e413785d3015614ec591402986a2027401980bf013e015421f8029162609e413785d3015614ec594402986a2027405f80bd00aa10fc01480a904f203ec13785d30a7602ac0898abe8157015411f95ab018102a61a88029017a0d841b680bf013a1d44019809f08b210fc0558b9702f6359454d84eb02c6361c27891bf091a269a014c033017e027c0148459087e4d2443384eb0a4a02a46c38b0b2b722efa054c4eb08b2015413c826f0fba03c48ac409d806602fc05e809f087e07045d7809d01520d8407d812101e63352090c1c116a903ce0e0853d068a3132054c4070179027605f81c1017a20a404f843f19562d1c1a28c75017a0d84203403381e602f401980bf013e015421f9593013a02a495b88d1078a4be439c96e68153027405e803300aa564cad580bf03824fcc4e3809f08b2286421f85450e224a3c1958cf3072e13ac406934110fe2d3c99d87dc813b4fcc05f809f013a3e6c64b409d817a114405f81c100664fcc4e3809f08b2286421f855910fa22ac0548fd30cd618fc322861125f2327c59f809d18dd02a605e803327e6027c2e98c97167a04843ea8c6d013b0ed405e4033817e027c21f809d00660c8c0548abf0a9629ea054c09d006603cc191809f08b24fcc05f80bd087e114405492b7207628b2054c323063a095c57a80a9078a4b2c37d83e914fa02ac41c8ac2815333cc0ae853a8067027404f845927e6286407980bf087e00cc5168451167a14c432387510ab23f4c43b826124124a6c6454033813a027c22c93f3143203cc12b80bf017a00a402a843f164230dc55a85310642308c3618033185a0d841698faf12ea0faa019d33b10f222943d8853106ae2a94372817b0fa6283491486150f5a00cc911409d813e11640ad8545017e10fc0798751013e11649f98a190ab2056c4688b3d0152325c618925102d6191c0e8905d2ba61b0c0d181d50139056e04f93f3017e03cc0ad816702d710fc3a884591432156443b920911a2313c6188d8308a2322a0b3c459005210fc0b385310a462cf401084eb169e56e45a8416798c2325c62284510f01056e04f845927e603cc05f843f02b6059c64b87110042503c3ee4167813e11649f98a19087e14c42288b25167a060c010815d8ba615820adc43f013e11649f980a9017e10fc0798751013e11649f98a190ab2220c40796eb10fa22ac43b920905e230c432391f5254a174c2cd86d908a213e46458c8f2536098c98f40f3817e4fcc04f843f038233545aa8ae7192a0c8c29e40bf817a20a422c8c9302ba11645d680bf013e116450c80f302ce0c8c0ad416788b210fcacc863f0c8e31041a5909881e711440ad8611017e0c6c40292090646116465980bf013e116450c8055087e19140c185d301e6310494d823324dd03ce05e809f08b21f540798e1104f640cc961415d817a03ec12b802908b23784bfe40c1817a))))) (q (q (q (ReplayFast.packedGroup 6 0x334464a8755041200a466689eb19aa1b8c29180d101b25d1c99292b724aa2034308843f14be13ac40193d30836105c1e083e907f60ff4573850909e211844928cc681b30d44b6440d1806633440148ccd19aa148c64a820916aa44542bc9325256e0fa430888c8814b00cc66884f10b92331a019c4fd2ae600a4666876915ce32540198cd502a2048465a403389fa27ac340402981a200cc66a80e9222a00a2019c0a50d8e00ca052c03313d6029466a86ef2ec613f407d40a586a200a601480d101d232543a79747101a1e5c1c08b5503f200cca9c8cb501720ef4663848913d227b44f58ae7027e035406c890d2afe075c47e91ed014602940ec817b02f206945d7806d0ed647c463e881311224b2c1dc856908120ffc701913081d300cc10a957e81a355cc019c02901a20ccc0198cd5005233440b289e913da0e8c9668b552f9a31f2019c0330d4a3252019c391006603a466a911506aa2dbc63e40e980660d4437788808117263c6004033805233440b28cf30066022c66a83f927de11bc66384f115cd022e019802919a2081c3aa8397101a21fc0b2933b07462d52019c02919a2081c3aa8397101a21fc0b28cf301a2117c0198cd5267605ac5aa4033980218ec466402994d200a40198c9501d233544f7808a806700a42b3821101da00ca074ca6915ce00cc023802913d603a406a408b8dde022c1a888808117486464a808b006633441ba925481172b9c66884f10116331a0b2c0d1088105565738ccd196a054464a972b180105465aa81f70a5605f43a780d506b24cfc019880d14d21e5c05c8d5f23da05442a0412181aa00cc53482010e9e1bfc1c89115072e20343cb8b55100621fc99d8cd10242037c03680d9014a1ecc4f4841d2a72333496e867b0a565fb408c8740824302e405b8cb518861134a9c84390b32333206cc0d50e9e1bfc1c89115006629a497e8165017232d206ac2010e9e1bfc1c89115072e20343d9887f16aa10fc06a898b01de32fc0908cd10eba14c4a0284f102ea074c663816302c215ac06c965514d103be299960c81ab035421f82010e9e1bfc1c89115072e20243d38b55297629a406b8e57121a16ec2758cbf198e047409f96e281ab08043a786ff072244541cb8807114a203443f8b5519a24f3c3ae8cbf09e2331c06a8ccd0ad6055421f828501de297a0aac15502cb08043a786ff072244541cb880d0f662d544c5953919a214c40db92cd18f9055620e82010e9e1bfc1c89115072e20344018b5502aa33442249539107e333440f92dd23d219ea0aac43f04021d3c37f8391222a0e5c40388a5101a21fc5aa93cf0eba32fc27584f1198e1b0406a8ccd07f24eec237851e81ab21fc3ae88030f6608041c0817d2ee2193c0aa80d503ad056e08b815102b50576883840b02c903d604d9751029d03ae87d90fd0e0e43d2061c029008e03aa05dd367100901fe1a18f8e80f3196c541404780f201fc014808726160704206800329fa233c023407f8176021c12b803300fe3fb47f88fef0cca06ec33288d51fd501fe04382570066030c03f8f4d14ba43fa03fc0c30176488403c808704ae01fc01980d104561f1c3e287c3111a22743b7815d1e96471c87b81ab05ee3e9c07a90ea82bb1994a2840c38176488403c808704ae01fc06890fb21fa3d248e392890f8e1f14446889d21ea4aec38388d301ea15d4a8590e880f302ec35b808704ae00cc06880c321763f7c79d815d2722225c3e290630ae2227403c947b2179030e0438257006602ec0688e8d28de0eec7f68f1f102a54243b78fd70ad201e42df407f8052002c05d95f5297605c401487e507fa0ca4bcb80c31a6e48dc043807f04ae02ec0e080d12f320df454085811e8e43d487c8feb0b3a4e4483480790f1630020efc521209507463848544839f28cc2238b548227026c08941c3975a2e646d48e21256d06b62f7809b1ad1068e04d86dc834312bc2d4877f293d064604d96888307130c17e417381361a0a0b5c17302d6060c0e0800b141e1a120c1c4eb02e6060c0b5963527aa003c19990710cf9060e27597d525c2103474a4173a5c6557412e872d0966557a0b5c3f916d2115420984b518a9059e0c7856b273e076c98e415b81a6070c0bb81d6829b07ec1a983968253081405b834d072d049e9d08332824b111456e410d814a1854922409b912a18cc04d8125087e2e7204dc623024a10fc2f786730c36021c04d8ba10219026e39b85ef0ce6188c092843f0382003c0a58ba10b122bacbdd809b05cd04960058167010e07040b3815b15ee09c402d8633081e049431784572766095c33087cf029a049c09485e31f45056e0b381250382198404382570bde000c02187cf02b605320b3c00b02ce19e413c4167801619e49fd863316e905764f882291c2a00ec7ae412582ba0494bc3816b0296103c0e0827d3006059c005893113a628520b5c125010e0704ad08b2c82cf021c339816a824b19440b380870bde0492001c08704ae01ac001416796ce19440b3816b82ba16bc30d85ff17420c543ed814b14de0baa0b3c651024b113c092415d95ee059c35c82f315ee05746cd937e82cf0bfc576415d95ee09c204dc6330c4618bc04d837f0dea070400790711739026e39c872d0e6e18cc311862d0382003c504832d17fa2e842c4809b06262baa0adc1291f2e) (ReplayFast.packedGroup 6 0xddc00581130bd218e431482570c76151c025805f048638141fe83aa80bf026c199929d0016044c85b807d2346017cb6e8f12817f18a413086370da20bbc173804305ae1ffc13782d9054901dea2186ab24e63f7a015c09b0c76073c78990f51bc64252011c09b0db2174c2d780bf0bd2586cbea82f7004610fc112840f0c52096c00c824f0dce01dc02590370206444425c82d508e2069c01541038476026c3088cbd197e19ac457887f2bde5e4426495490866148c9908cba8097040c02540778bd2026c00c86890c52103c205822504ae16bc1bd801f177601148cb850b2886588c44240238016051404d86d90b5e01dc05f81130bd2006412d825700525ff401184471bc21ac4aed97e1008a155418041458136002c1d781130db202fc12b96e92ffa05a494c8e76817f16bc04d87e1010e02fc005827d05a502fe04d839280fb19748ee40238046096c05f4023804601f411f961b0bd226cc0a2826f04aa017c04d814f03750516011807d047e17a4b0d82f7038a026c17a82370376053c0f281dd03d608bcbaf8144847f17a4a43826f001a08dc23d805d04b6006407d84bd18220a147db828880fb586c40b82c11aea01f4151823e858303d40ddc09b0665008e01185af013623ec3f084cd066660240f583a680471b0c2d785e92a96008c18a831b07c9008eb0d85e903162604361954b038a026c9d5802306660516b0d809b037610d421d840d18aa1304b7682c1028906ee04d843f081e053c26096ed18aa13241608cf30375008e04d80170c42008c19980c701ee0b8218dd1bf0c52588a11fc26f047e021207ac65d019a03d210ace8b0cfe0852082c4090e420892042c2e7011a0bba006c08504da00349d085ef0b6250e418d8473046e015c2f4819f0b1a1af4b268105081a102421d835f1c7e0aae194800a820b50e418d847300ae16c400680850bd2067c2c6823704da4e841558105081e586c1af95331c7e013a0cfc215048a067a1ddc387016e1e6a1dcc0171cf6008c31043b595d22ec403a820a857b519420d4155857a383a061c0c302a9074606186f881eb030c07a41cf818607420b3c0c3039d044e0618112801f003c0b3433b81860cea062c0c301890ebe0618d128153003c054414581860512093c0c3024d02fe06180be8757003c365414f8186053a101c0c3040507f606181fc874f030c00786008557030c15543a38186162a1cfc00f0d010e6e00786568733003c27a4395801e18321c7c0c30a090e3600784288717003c1e840438186010a1bdc0c307bd0cce0618332820f003c083418b801e062a09ac0c302690dd600788be86e7030c4cc40e18186038207bc0c301ed0dbe007870286bf003c2764353801e216a0dfc0c3037d0d3e007834e8293030c0a4428f801e0a3a0d7c0c3035d00ae061802a869b030c4bb434b818629021a2c00f15dd06260078188867f030c824432d801e1e52194c0c324e90a36061828c8643030c932431d801e120218dc0c30f190c6600789408627030c6db4311801e0dca11dc0c304750c2e0618a4485ff003c8ec42fd801e2eda17bc00f08e90bd6061900485c3003c8da42df8186473a16ec0c320010b5600790c485a7030c87242c9801e33b2160c0c314690ad60078e368563030c498429f81860e32145c0c312a10a260618a20850b003c4124277801e1e7213ac00f0b1109ce06184668033003c00c4263818654da130c00f1c05094e007840484a3003c423424f801e41d2126c00f20e1092e0078fb4848b003c7a94239818628ea11bc0c32b2908d60618a5e845f003c3dc4227801e1d1a112c0c308bd085e06182168107030c041402d801e00b2111c0c3149508760618a54842b003c2cb4213818628f2108c0c314c108360618a588417030c5354209818628e20fdc0c3145507de0618a5083e3030c52141ef818629920f3c0c3149907160618a668383030c53141bb8186296a0bbc0c3146505d60618a4e82e3030c53a400f8186003a0b5d0891fbe0994773416597622c242998ba6813f0e0c04f4047808e248a0aaca51088a315a0a8c58507ca067a09dc47b26fe09c2090c05d01f7011c9d940ed835a00a2074c6c512e90366332802881af0e9492f957a800f00d406b800718cd03562b88d2481a3083c0c780bd86ee0712052c32324ed022e0ff8ad4806713bc92d402998022b9c052972b192a00cc5738c01014a5cac64a82010702022c66a87610052083c95681cb102245bc53481c5198e32d463e8177027e02e4326890480533004052972b192a022c66a8ae7005232fc5aa91150242035429983bf02aa05ec63e92cb11fe102489240a5817a0364052802919a22b9c05e93e916aa32fc3a695d320ba0d5c09e8912817b00a40528cbf19a22b9c2798c95027635b429680bc814b33440148cbf15ce13cc0528b5501a23254ae78fc918fa0cbc60040d9ac3a3352068c9b3180102969f48029197e0c0c66a852d15ce13cc4f58c952b9e0c8c92a8baf06aa13d463e403386ee2d540148cbf06f20d8466a864118f900a660080d916aa00a463e803319aa0d5c0764033ac3a0342014c0d10ee6310c074839f18be0d7c66a839b070e00a466680d916aa00cc66880d1042229a457380b7027a0294bed40ed81d200a401980d92e3a429a074cc0106da034206cd3e901a3022c0618a690066)) (q (ReplayFast.packedGroup 6 0x128487b412f9f4e00fc77a909900a63fbc69a94a2807f00fc0068144807f021c12b8fa721f63fbc01f9497067604ba0a2c12f103a1f2c7d38fef21fe358c413412fa17a3e9c8e290fe81d3094428d40418ebe01046cf409b80e21b62020c145008206b40d1867500160ac43298739173617ac21e827c8083010411780410bca08642048145025e25b45cd8215034606b404d827d12aa0fb2020cb9b0ebe0104074814a80831d7c02080e9886205ca020c1ad0bca1b3c1a782750bd6186c128823f136e2b340748041253d08fe367875f01360902097c75f01361a5c126812f047e1b3c120c605083108fe097822f9736052c10ac75f035a08ba097c75f035a04bc10a822f858e1b5a097c75f0d2e09342f585e50c3612c43059453002a04ba10ac1ad173617ac22581ed875a09f454a41458ebe05120d1cfa109f606b4471932908ae30a43b2809b18e20af41d0822f05d6120c0f681a3042a0934a2982db002638fc1bf422f88ae026c15e82ee816b02d406f42198ebe05ca10ad1cb035d04be0978484818700a40e8831f0185073e0e7908883bf30045fb844503e1073e77181df0016021c0e7800d042a425a0dbc707036d085633280ec83e7003419d41df9dc613440ef84b701f61a5429c41df9dc6003436c41cf805642620dbc4ad020d05e62f486bf0db5024e0498219016e05ec0bc82b682734c840c783f9037e14643bb8394814f14c490a8879114a1ec443b87f91106111c3a683832f8a50340bd81b70dca2004051870f0d2204e41dd877b016a029a038c4eb032a0dc41bc8351039e13ac038834f18d101c60ca837106f20d443ab873903be2dd40e786530ca2108400586a100e20da20efc19506f218fc39e8303162a0dc450c83511a9e5e6460083290ba648cc9588bf0839f0ca46d94195832a1d5c1cd871a832b257c38f95c50eae073c367873f0dde0654266800309fa0bb40a981ae839f1d5c4bd8195206a1abc2d7836e82af055c8c141bda6c62eba04bc607012d06ee04d8464835f021c0d7412f813604ba0d5c3610429003e27c800e834f006c1d941998f56150a0cbc09b0331065604d87248317026c5d1408b840a022a02ac73d00a9039604d80e4824315f40904167a71a000a0aec09b121d053e1889056828b026c8d840c58136031209ac09b0c7904ce1ab88c6825f09440ca404181360102091c5e9031501160228134824316341ba410f84d2306a083c5a725121dd496c40f7920e03da081c38705f20bec37e40a9802e02a207ac69b17dd031e1768002817f505c35e86bf003102ae1d08002810b134c07d407787f20bf2025c4471f965d82012cebf1fbe42fc77386ad287e2b1a00fcf1f1fda3f7c3048fe0801327e4b82936b2991000e001809b003e00249028025087e00ac20940258096007c001809b0012302c3018333253a00ac0cc825b2e7a174c37380770972137c01240778476026c65f8cbd187601dc32393d503be3f4a012c04b01360ccc005842f0006007c01580091816180c31e92050332130401281bd27aa04bc1ed8486804b026c0058003003e00240cc802b2e7a13040258333085e302c301825b0b5e17c4902821703e60214012865507b60b22042c003003e00ac04d863d2e7a00240cc84c1009600742d785f1024204cc373825706ca0b9c8d58197140901de04d8611197e32f461d8b172d2e191c0558b411fa5012e00f800301360024605860306664a74015819904b618f4b9e85af0ba618441ba83a7087e07ac37380772ebe121c65f8cbd1876191c11d84c92bc90026004800304f2012a004c6d90006007c015809b00125cf4021947728f2472c27c8bf88013000c004824080974fec5ba4009810a026c112804b04e2002412180bf2bea053a05fc1e503ba031c1a940858006026c155407781360e9c0f282528097000c58a800301360ca4600801f0c22300c0f88bff0666081c29880f5254a191c5e5400981ea000c00f809b2e7a0022015c113048d007e1a2801f0006026c1cd810706660e7c18e83510c7e13ac2e983030c2200a401591f903ea076496d8bff2bca043c0b384470a4a07ba015cbed14325b6a011ccf70419007e1818003013618d41889799073e1194b4f80870fc2186c74986f10dde2ccc84390a704be286a004d4ab02b9000e03b804b0136000c199802b003e008c04386390012103cafa82ef05ce005c084838f029e44dc4fc889917761a3c02f4077800600ac01180870c72002421f89b309d60d446b5404b8136000c01180870c7200245d7802b087e26cc19984eb0c22174cb4f88fb0cd603d40a788af03ca077406580c710fe0d4c0428da106c257bc091402b8136000c31c808700160b4c004c09b0dda4fea001c02301360ccc3148639009609c4afa82790006010c004800b00ee0fe4603802a80ef10e467396f1086a2be4a4340098046012c13c80430006026c19995f504e218e431482570c76102c6038009232e46ac03b814f03ca07ac7938f1305fe06ac966851928ce125203bc5d10eee259c13b85808013095c24480088097026c31c86290666095c31d85e904c21a24025840f003e017c24489f92c460b9c1bb800880bf3afc02f404b813618a413086890bd218e419982570046002c0898ebf003e012c137804305d6588c8e5805f80ee2eea025c09b0666008c05f82a3253a) (q (ReplayFast.packedGroup 6 0x54e4667817d026e311405b82b905161dea09bd37d0f6d027e601820b0052325c4ec88052412203413481ff06ee0d845ab8c7f026e311405b82b9013e0a2e119813d027e3184aed8cc8826f0d8463f8351041600a44ec88050ff220243f9880d03fe04dc212809f196e4e8432e8f2f046619c4630872706110a26010818b19a500ce0198285192d00ce105802913b220243d381ff0042334c84984fb09fa33246608033023a062c5ab4137826e04f409f8c6119921b34057402180420a163b196bb180505fe94e80f882c3082c01495db2c5e08ccbb58c448043325c574820b005200845168a23176205840358169030e0d04622416180521d4410584470a9e05843ee8779009632dc05b8f2f1889058610580292bb658bc119817f1889008664b8ae9041600a4223802104d213cc12b816119fa073a0b0cae9041600a42238c970042141c360954709d623442a781612faa3e4c32181310e2106c63d9817b0362027a13bc41904eb0fe4083426b8ba6584a134c087076a3b8a0c5c3031806062c30896aa83170c0cab98cc1009a062c1bb866d07ae1c2c4fc418b8606300a05ec6c30a2a0bfc0c581e30179097e77b8ee709523bc212dc2350426111c5e94253a7f609e4015800307425ff403f8002849f2434a29422d844a002a003c04d1fd6169c7788035045a1f243c787c1103e10747a391e921a2030c003800a818710246fa40418082030a0efc04103bd06f602081bc8273010409c40238082008a082c0410209074602081d08053010401440c180820302093c041024d09360208cbe848f01041d1423f80822eba11ac041180108c6020837281c3010407040f7808203da0dfc041037d08be0208dfe844b0104194421b80820b7a10cc0410fc1085602082d283df010414541d7808213320e6c0412069071602089c6837701047ea41b780825c4a0dac041046906b602085f08347010461a419b80822af20c9c041193905d6020817483070104624414b80822c9a0a4c041132504ce020899081b310942658952813b010416e40658676019436c809d029243f43088f49004a43d40db8fa4813b00ac026804100ca4fec13c8baf0296002c36c80d90c22009404e8f371e8e26c4788409d808201942d093fb0db209e45d7814b00160dac3088025045a1f1444e87c1103e03640b990951a8604cc204819b21a2113404e41738e0e234c2ba864a81b301949fd8f4d21f200ac20480d90099052e08981458cca0132032c041028a002c0328fec828b051436c4149805601320a2cfed1fe2167478f8feb028a3f9c258840f009a1c1c2048fe302923df4b7a8039095a11fc2b68fd91166550440f84f682933f6c5378497008e15fc7f08ec303062b220a2cfed1fd63c7c7f8859d092605140a484b7008e0cfc76141459fe23df4458927111e904ce87c8ef11f460acc873412f9dee1c1c778410fa1961c1c86340d990a2435a032c11301b20132016c0650059041e020822481ff01041d740f980820cca03dc07b057903ae460920d076d03562b891d4819714e412a407b8082000c1d085af0c22174c00586d109fa1b3c45a802900f6065ca08918d032a07d40ed853906a206ec4dc82ff04de18fc03e96db03a101ee0209465007600a436886cf116a000c27e83a10c22005c4c7918d1cda53d41fb8539051a0d441b08e0507a6288c7c7874b04de17a413082550d124f242a483210a6604ca01dc0410b5e000cb97865509ae273a012c025009a3d3489f8ef728ca43f4470839d0016102486b885121f1009603d800b009a168c1b582310f861dbc3e2889d00765194012866511aa34341f580d4804b00ec03d800b009a168c1b582310f921e3ca328049004a3bcc87a8f4901d64d84083819d09265a84874407b809a0dac01d9465022e102403d870729023cfc86989a9211901ee2d1836b04621f1444e87c1103e086c77883eb21ea43447a38513039a25e42fb924f23d202448d081f925b205f40da87af106e218407c94a680770134a3890b90e0e3b9c01a8f3b25b215d48304025891212dc259803b1bee013485c90b50e0e1a3c0129088807712cc25b8489009a021c12b9315217242d43838d5900763cea026d0ff00ee3bd404382571fde013487d800d217a4c5425490f6809b174c03b8ef5008e013203bc07721f63fbc01a807b1e02413a03dc07721323fbc01a90fb00f6407c864407b80d601dc13c93ff009a019c3ed95bd2f0e1b0c94e82bf07722dd203bd09900ee42f437b8fee80ef0104026946521e216c402485d300d6388c0148e2f089643fc24490eb21ee1a3c7a5807b087e102433590d5115e0244281810f044a10741f880771062332c0f7884f040e034c234846d098e03fc0eb407780ee064c28c829304ee032c0f18068821f16c4026844b21d643dca3290f100f6102486a8503089a0664a0490c909c207642628519198501ee717800b128a154448681c4809b04bc8788fa7007e3bd484c815f1fde09940a2804d21f609e44f0810f0f8e43243fb87db05e20c9a026c03f1dea09947d3815f21fe507c03d849b009a014c8759449219105167f78ef5209e34d4168412f807e3e9c77a9099025e42f42528fee825f04bc864803f1f4e3bd484c815f028a43ec1358279152905160208fa7007e3bd40af8dff04ae3fbc0a2848900f643fa0a2cfa715be) (ReplayFast.packedGroup 6 0x140198caf18ae31dc42980d11961009e002803301da1d2c9338143017219140138c8f189e31b435d86e510a62064648883b26360392013c08b01da1d2c005926704ae009c1e996ab06ee0d542078d5c804f02e44ec892b1096009c0ad880c80df0014019874b24ce07ec56f8ad515ba2b0457086450d7601bc8b78acf0dca20bc482406f8c8a2b540fd8a83207614cc97a92b11f56431c0868ef080830014275843f01da00cc1d084fb09fa29fc189918d030e086c020812503f501060e8804102dd00e62e982530289008e001811b08350086011802129ba053a011c039041a008c06b8b99010e045c6de8ef08073008427580d708461b049f095b90c8608bc91540218042008e4c78bec8043031c014820d0046053c0e280d700de28640588b430aae21f48c5887710c22e6499b802100720f240398b3d1862023c645407381724e8c56a403980de053c0588b43041a00e45cc8ad5010e01d478140399732053c06b806f143208340e280b11686155c43b8837294e008c99b803900e6259c64593a1186101ce5cc814f01ae01bc50c820d038a02c45a1855710ee20dca53802100464cdc4308c8b167a30c4b6a84610b9e4e82010c021029d00e61068023029e071406b806f143202c45a1855710fa462c5cc80391692328c0398ada807300e4063c0b1192100e60378b3d029e071406b806f143202c45a1855710ee218496e83a9041a008c43e918b10f61e9c5cc80c7049a2b7c4e580752746463c0ea816d035200e462d40c7829e071406b806f143202c45a18557041a008c43e918b17322b54039c075044215bc0de402381ae008a037c0d700460674058814f038a2e641068029138227140458bed004236f464897610dc621dc43e93370ff221848c58c3100de002c083841d0cba033406d8613018e01cc2869295024e05fc97b83e91a2e441c13d8c6d106a0bc419b87ef0201031e10680c7005101ce0e981850302012c03994ce81b7035c106814f17da022c0018c5b06a20ab2063c117231d02c65cc813d01622cf406b8023018e063c09380f9001606fc9758777060d031e0a7820d040e071406b80230ab621f48c580df016e30c2058c20d01ae008c01980d704e6053c0e2855b10fa462c06f80b701b62e64058800b04ea041c0e282730ab621dc3fc819d00522fb461885d70baa19740df8159191a4b340638c6d06564dfc37282cc82b330c44e2819d251e31b44d1880102c22392058c14f0a62071406b82730ab621f48c580df016e1de40ac8c8b04e6156c43e918b01be0754058887b10aa0fe454983c9005248cc39484d5191e059c0638c8c82cf00a4298822115a9058635187de82b318fca6981930cba068a0a9c00304ee106a0a7cc9301af035c5cc813d841a045e03a8ad481af053c3b08029000a083401989c101162fb43a5813d167a55cca0981cb231a45bc4088087022e323c21f8ead18da322c69986e50c8a17f476c86870f260f2c2d286130fc61acc06b413d80520014019874b17da083404589c1029e0e9409e85a50c26054c2958533192232341db9539077a204c0e88c8b191e19142fe8ed907961e4c3de88370d6618ac42683e9259631b20a9c0871de104f600280330e960834045868719161134a9c8ad5121a324464686e30a5605f423c8e83023a323c63687b5139e0d44b048461068e313cb6a8287027a21a41dd8c30829f05640e68761029e054c2d8836e82b3053c36c4153810e3b9a0a7c08700523bc427e8117841a022c0028033191a149c2998c91167a54e464585fd0f2620dc27d81170c55024e0bd874b088e14c4049413f823a05bc013813f02e104de1cd860b04a226da08dc267020d04661fc81b480131d8cafa8008822f0fa4072410ba67621e43d888770ff214c4a068a0d059e045c1b682e881ff03fc95b40e5871a097205ac3bf187501b605c86450ea608141c0880d100a202c3cb883b115617f4213976900da16e430a86130f7e177c37088910fc61db435983d4814f1a4c3ef4093812604644d340a38c8e1f9c457877d04d619ba049d21510f21ec410380a70236283201cc6130c2a485443c88a50f6221dc43088372552549c37196d525ba00e408c80a3245222c434788b3103e21243de876b233611ac1e694a680df01bc05a408f950e4b72028c77d00a2023c0188092818f11bc2b581e30a3101560fc85e680132bcc4494005832a039431d815303d60794072814f018e002409b840f0aba00144fc970519ba042c172825f00aa098c4dc831704f209bc1618b8c82a708d407283a1000a0d2c0638009026e103c2ae861106a210fc3ad814f13f20a8431f96fd17d9053e0638bf8826f031c1bc82ed0dce2fe2072c2ed0eb61c5c37587a9018e5b440a98bf8818f053cb264009826e18ec005941103ea04dc3128167018e184411a81df1a7216ec0ca834506a2174c07283190c7e0024b6d8bee826f0bb420d409fa3d242c204ed40d160e2832019cae90042334c1d0809d0066288c1978c02813b00cc10581ff0042334c0148c7f05122d5c1428c97145a288c19592c917621b0c404880d100a59343d392091982058408e8cc9027e13bc0d896e28067008466983a10042334c0c58029192e1d4c019820b16ae027c04e8cb7084a0564495409f96ae300c04f820b0052325c4ec880524120e040ff802119a6)))) (q (q (ReplayFast.packedGroup 6 0x1fe43d8809c80775e4c591400f8092153c009823509b62f54109825b17922e1495b803d0a5a148c58a8c3b17a2003c5e784f11539004e617801300aa2a7455f819b03f60e848fc9779157607d401d8a7a80ab3a2454e4013802658744d98bd480274fa41d081fd002626cc58a4013985e0e8402a876300265aec5e9401380d2004c085406986ae25944b18093042501560ba81330292060c11a977902960154be64067841e5d74364405580562df422380ec809f5d8443c87b10a5e06cc11080d302ad01262a7804780065aaa021c02b01da2df201ec2352f262f22015c257005500ee223810a80572f2c4d981e700422df455b808701490076bc9801d1795004e22381e6801b19144194007a67e203440187b306b214cc371829d2fda126c68340018026001c000800d04de07b200ec98f0065005617582cf05de301c1b080788027004c0038001001a0bbc175826f04fa08bc060802b067a0aa400a85d9048e002a00ac013001a0004003826f00560aa417582ef01820cf40db822f04fa005427e8ba7019e158a00ac10501ee4d0a009c007001a09bc6ee4007802a4dfc003803d09f608b42d88015000e259c8c98013007a00ec00082eb0432171c0248e3b026e237430d4007802a4dfc2d885c700865cdc0f180e9003a0004177801526fe010c8df85b106ee019cb4c85c72c3640fc1eb80030d82089c00697870432095c1e18581000d010e00e800105d6045434f96b70b62171c000801526fe1b04b0d8227003a0f5c00697870432010c00182ef04ae0eb4003837715e9010e2d88219002a4dfc1eb80030d82171cb0d822700020034bc3825727020ad41d68593000e0d2465e401d802a4dfc36085b10432171c000800d2c36089c9bf83d7044a07243b1874905de0d44b0d823500ce5e1c1d6800b03f62ac45568aa1085e4adc09486b50a462a7409c8aaa802b010c00a803d0002003400e40438002003400a803d081e16c410c82ad03120bac1678e3b075a26cc1bb8078807b103c2d882190312171c000804f05d60aa471d81370c3606ec16c82d7048900562d882190002005417582ef0086011c01e804980560aa2023c00b0b62086400a800105d60bbc02186d102260aa4090822504c200141d0824f231a1ffc0088d0b00f9010e2e383390bb204dc0dd861a803b0eb45514015802a00749e4803d83be002a00ec00d000216c410c8015003a586c2e390b703be0924551401d85d60c3c186941704b2321a00ad61b00020bac00685b1043200542c8830f0246002ca0b80c5036a55a40908e3e802b586c00082eb0b8e002c57d81b50226093c3b08015127500062d88001003a0862000d465007a586c71780490256000201ec22f001a09ba00ece2f0b62112c02494650b8e586c01e801d0caa44f4b17973703921c340788763071100f6a32961b007a01240848001800203e407082e0807b16c4a3297d50896189c130803d000203e201ec5c707f6067c39081e503ba07ac6cc8b8c800316c42258e2f28ca1d842af81992afe076cb9b8049049e1024207843f03ba55cc2448769000a00342e9812b0b5a00f403481ad04ae586c1b785f3000224ec1728235162a06e41f68a270446305c5fa80d91811000602683ed113e00040218feb1fe224647f14043809a08a42b287c9021e21bcbaa403d9c5e16c4abf81dd03b201241278409014216b4095844b28ca1d842af8199081e55cc2448769000a261c1b78297052a0a44a4182e316b60dfc41185e0807308945b54027a6865a4c30d4025804e011c01c802700aa000c0124039807a009c9fd8279047e00e40058fdb00ca010c00180ab00fd010e761804d24fa48847ef80eb0066204c002876d023603e48ed8fe0807b009c023802721ea3fb49fd806521fa467c85d4027807a009c001403da8ca013403780f9083a010c03d8023004a00f47f08ec31fd63f7c7f8805311f203548b6407ba8ca01ec0264043a8ca163c136834d01f6095cc0497fd00862f9491a81b9055a0c0c513404380de163c136812704ae08dc07d80f928ca013475f80451572122444c91ab0b8a1a3c38386ad117a22dc3e5889d045636c430e8fd70be6047c0d34027a8ca010c0138e6c80df01bc0269465000a00cc03dd755025e49f41328073a2661c1c6fa406fa8ca163c12b97fd09fa38bc27d8005004e021402280432d5601ca013c4fb09fa01ec03785ed0aba1b3c3b08005004e022c00b824b07ee02f4b55408b832e01340128feb2bba3fc2039c70b0a6d009e03d84fb09fa01bc71780730e160e2c4fc802700eb0b2c07a402789f6157427e83cf004e0a9491d809680e713ec27e806f04de17a40398377004e032a039c3a1071101be71781d7249a27e419f8ef71dce3bb415d8ec280ab13f43b083a101c609e4032807f2fee06ba020ca931c2d009e0c384fd09f60e8402084eb001615742268005006603b4064825700de009c4ed8cad0422277462c8c8d063e01d44ec402784ae0324076806f000a00cc3a592670286009c039808b1916323c6278b3d0c8a02e435d8533023a01547d180a918d9022e076825701160c7c5958c5704f20d64322891a811705bc4ec893712662d2c03ac06d29ad01ce10681f702ee0c7c09f4027800a00cc076874b24ce45bc0398645004e08340fb821d0382080418f86e50d7620bcb754073a2de) (q (ReplayFast.packedGroup 6 0x6417780250212095c24c81950036373c542401b803600bc15380bf000500be08881ab03d100b600c82ef001209bcbe482d7061e090c012800904f2095c00c819504c2505c001802d16b6356a016d1d301190066172801880572b5407f8ae4804f51c400ec00902d50066a38801921123e5c0af800c80330024773400d95460db41bc8014801307cc00c800901f6016c6b18027003a113421f805d004a0034a098044801b3afc11587c5113a1f1c44687c1232a0e8411a848902624c545dd8fad23560a3458a8f3b1bf200346bc856d0e0205cc38281a50c8e0c2c0818886804f07cc00c8009004a03ec1a6805d04b2358cb744019801203ec02d837d1ac6001c0128019003a07cc07d82f50bda1d841eb94132c365f541b78539179a1c8c9349408803b002407d80252aba243429c4019801203ec02e805700b60d346b180070032041c9d0837d00065aac2f485ed1366067c10b8637160a0aa200ccd63001203ec003805d00ae009400581b50876048439e87310659003685794b520810026004800d0675002600c8009001a1b4c07392470742472c1a18d6300d64c545538bef17ba0c7c0e740198012003417a82ef05d60d84afa87610686224a004c00d0676003404d80091ac6003430b87c90f1e007400388d9000603e400c887306b6008c747401982fe000c035887301f210743e7800306a2006424489d501110026004800d013500266b1800d003a0894005806b05ea08dc1be8007020e0bbc3e7800f000626f4004836305320bac2da89612bea5ce45b091cb004e226434785c48013041c17582ef001208d4685837f0c920a7c51392cd1632025200ec00d00060cec2da82a9046e0df43e78d63000e007411e815519ca1a24013d1cb00bd00766b1800d0c2e1f1c3fb805b04661f3c4d980032d562864156836106a20aa413d800f266630345ef85f30e920bc401f89bd1a1a0c9432380bb072d00666ec8235044a00e491783850c92289c14f81c519e614b4025918f1542074c059804f015900261ad8008801b00340008019089a00742fa8230803b358c003800d0ec20bd400082eb07ae120c8e58df72112007401386cf0002098445a8240803b1d84b0d97d5130e21acb5b80748033358c003800d07ae04ec17587610bda0004005890d00320dbc6ce81210626093200ccd63000e003400285e9000200740cb8019004f1a243e7970500bd0076000841a801b358c003823705ea09b4000800305de004400581b5044a4e844d996ab06c2085c00680270551003611281b50006586c00683fb02324bc401682e08023001c175823705ea17b42f48001020e004404182d500b201740cf86bd0d3e4e9c00e85551f6e132422e401d800212fcbe8401184da041c175800300020044017801d0da200ac1fd8418805710742f685e900020984b1187ff08561a9a00ed3a105d617b42f48001003a0984b1186891f6e017a00ed7d52c360bac00197392f7207a4c0495db03d60542006c003087e1052003c00707422dd454a8239001a001c0158215047e2eb410480331612255c4ad933b021600745c8400d96ea5de4003ca95047e008410080310ec20824003803d00864b1c40588ab1022091c0064043804200f41aa8031000e2dd48b78b90807b00c40c58007800e00ac710400796122a540158021006208245d8823f04024b1c01d803d0086091c5d39539000e2eaa021c021008654e4ba183e90af22eaa021c80b11560084006823e807b2a540158021006208245d8823f04024b1c40588ab0ec213f4486855f087e00364ab895b001a2e9201dc02b1c42021c1048031152a00ac019800f047e008410092c7100a482490e880d1612087c40186470ec2256c01d85f9007a13f42af824700aa2e9201ec23f016e0804963880d0f2e256c4029209243a087c3d9864702ca2e9c1df80ef00a2470406f403b80420d640f7867b053500c60158031175a08fc1048447038500c60238b74805700144c7807105e500763b9835d0282003a009c4472ec221fc051400f801e0e84015400f988200740098bc9006200ec1b0800e80770074009803d1791004e009835b00633a4c015cc31003b00c402181e700560074591402b979600c42a796ad0066003c1b3802b0a5a148c61d8c3f2836071c25a8152805700c45e596ad001e2adc02181e7088e00ac5be88d1063e0e6461240318076010c0298c41179645bc018405580da4ac201dcc410086014c0158b7d156e01a40378bcb00aa30bc01d817b121a02d2037c0690086014c0158b7d162a01540184069956e13ac27e8c3b1646014c1df816f02f60c7c6178bcb065e309202ac76102f212640d581d92811014e01980051881012618f80f30fe22762006c06d001900f6002800300560fcc5be403b83ce10fc617874f029a202c455880d107620141aa803b0c8a24247d594a7001a21344c485b9007900c66178355179600c400581e7120a11144028c390ff254e461f80490dd22c8c13d81e080931b9475e87eb0af100c60f3843f185e0d54372874f040a2414406880510161e5c41d87f9115600ec32289091f5618ac00691ed294e21344c289890c26024401880530b7200f414094cf066203f419a403d8c2a1b9406e80a71d7900ee2268c38801f00cc0158b7d001e03b40099697185e079c223803b164214c499d887710f2) (ReplayFast.packedGroup 5 0x1b4c9bf827903e6007a007c09b04f2000c11284eb00d6011a006cbed03e22a8c5ec804917f5002601e800e800b00c401b802d004e006c0d0802e8007002401286d9004e000c0008037004a00d4251802d131e00cc4d98021000e021c7c781af06462b6401785ad0262064403b8005207600aa004c00313660084003802d05de0c8c0064003802a009401a8009000200dc01384a3000626cc6468015004a00d400b802d15be05a418f802f18b2020c361954a800700540128017131e00cc0048001006e174c01484890256586c0138ebf008a191cbee80270e9600e4370868b0fc6229c0018668802b00b4018801d006a058c4c789b300290076018898f0066002400080370d9e1b4401396470d12098445a80030099002636c8065007600940188257006e1adc3e793732dbe56942b985b91026007400d884926fe1ddc261827f0011003e011800e8007000c93e404b82fe003a00fc003003d011e1578202808b1c3400740439e5e003a020c0af001d00fe46c800e807b58c4007403b80063fb201cc0031b4500de0018fde806b000c7f4403180063df2017c0031d8500b60018fda804f000c7f8401d80063f4200dc0031fc1006632e800e8013000c7f34005806e0204383857522d9000e004800327f600040134003800e000c0178001001238c412b82290f92206c0048dd51dcd000e00e801b005e00641738003000a16bc0ae8001006a095c01c82288037013401a8257290a1f243c1801b005a007401887c7111a1f0440f800904de095ca37801903e25e1c698907f217e35fc20e85bd0016030c01d4031806a095c018403b813e3cea016c02d00320b9a01cc7c90f060024137803504ae00642718031add25ff4a898146805b0de400d825700e600ca00ec02505d6006600c800100c9006e000802e8033009c00380191d26006c004826f047a0064177802d059e00241378233003900b60848019005a006c00b961b0e1900be00482788047167c361828f240d007611a81f117b22fb4551838913b21fc4182401b80360064004801d0046371c016c02505dd008e004800727f62b640c896aa803b006c00c8009060600b400e80230316083c0178bb5031a294c09a81b8805f006c011801900120c3caa580668047006c016801d02620094004827904de171c12b8023290e095403180612dd1008e00d802d025a002413c82d7061e552c125800302620094bea961b04c203e404c80230082054200ec0252d56504c001401b80323a4c00c801b005a00940048dc700760f3c141801c805b0064177401b80323a4c00c82ef001209e413785c7005a095429c8489001209bc13c85c704aa))) (q (ReplayFast.packedGroup 3 0x647718323001d008e00480868007000c07a401f80060b1200ec0030449006e0018dc28033000c13140178006307a00ac00303e1003e0018aa2801b000c5ff4009805a002400680030ec2586cbea886b0711003600680090002174c007800301f2010c1c4400f8006089411d82350c8e003c6ec88f71b86506474a95b9140a3f4c6888c1c8013002427e800d07ae0094000800324962fe2004c003001a1b44367802509d6174c07c800f0012012c00c8ba905d5003e0018225047608d4323923317fd003636c8003002a09c4007803f046608d4369800c802b000c275822516d6000c007803f0711003e1388257001e) (q (ReplayFast.packedGroup 2 0x2001c0290e96000600080090ec6072400d8034800300248fc81db004a13ac006801f0e26001c0058019004a09e413780012396000c4b380048017007417a80210022002a006c00907621b0c5798ab3001e00a4020801300190086004876315e6187a00cc3910011003e00c802e8013002400380230042) (ReplayFast.packedGroup 0 0x20e840044001802a0024749802900120dc400180170ea2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34169 : (runProg 6 (evenMask 217) (s34169,get4 s34169 0) p34169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h110 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7251 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z4640,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1906 102),(R (R (R Z5379 u22 22) u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3763,(R (R Z7494 u24 24) u88 88),(R Z188 u76 76)⟩,⟨(R Z1046 u22 22),(R Z4910 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2131,Z5689,Z2131,Z2131⟩,⟨(R Z2908 u88 88),Z6663,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),Z4026,(R Z7633 u92 92),(R u1 Z426 1)⟩,⟨Z1357,(R Z5057 u22 22),Z1357,Z1357⟩,⟨Z2295,(R Z5954 u70 70),Z2295,Z2295⟩,⟨Z3183,(R Z6847 u122 122),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z631 15),Z4320,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5221,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6130,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,(R Z7045 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R (R Z7274 u82 82) u110 110),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4726,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z5431,Z1989,Z1989⟩,⟨Z2781,(R (R Z6392 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z244 u70 70),Z3816,(R (R Z7514 u24 24) u88 88),(R Z244 u70 70)⟩,⟨Z1075,(R (R Z4941 u22 22) u76 76),Z1075,Z1075⟩,⟨Z2149,Z5734,Z2149,Z2149⟩,⟨(R Z2961 u122 122),(R Z6721 u70 70),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4100 u76 76),Z7690,(R Z483 u26 26)⟩,⟨Z1402,Z5091,Z1402,Z1402⟩,⟨Z2349,Z5995,Z2349,Z2349⟩,⟨(R (R Z3229 u110 110) u122 122),(R (R (R Z6905 u70 70) u82 82) u92 92),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨Z678,Z4438,Z678,Z678⟩,⟨(R (R Z1657 u88 88) u92 92),Z5265,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2545 49),(R Z6168 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R (R Z7090 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R (R Z7310 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z950,(R Z4788 u22 22),Z950,Z950⟩,⟨Z2038,(R (R Z5469 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u63 Z2808 63),(R (R Z6492 u92 92) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,(R (R Z7532 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1171,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1171,Z1171⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5773 u36 36) u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6748 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4170,(R Z7804 u110 110),(R u15 Z524 15)⟩,⟨Z1482,Z5141,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6028 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4513 u36 36) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u102 Z1755 102),Z5309,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2621 113),(R Z6209 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z7149,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R (R Z7400 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z979,(R (R Z4861 u36 36) u100 100),Z979,Z979⟩,⟨Z2083,(R (R Z5616 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2859,Z6602,Z2859,Z2859⟩⟩,⟨⟨(R Z379 u24 24),Z3962,(R (R Z7550 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1280,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨Z2236,Z5827,Z2236,Z2236⟩,⟨(R u63 Z3125 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z580,Z4238,(R Z7841 u122 122),Z580⟩,⟨(R u90 Z1531 90),Z5183,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2502 u110 110),(R Z6080 u70 70),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7012 u70 70) u110 110),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4568 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),(R Z5349 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6292 u122 122),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3536,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R (R Z7256 u82 82) u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4672,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1951 102),(R Z5396 u22 22),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2743 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3769,(R (R (R Z7502 u24 24) u88 88) u92 92),(R (R Z192 u76 76) u100 100)⟩,⟨Z1052,(R Z4917 u76 76),Z1052,Z1052⟩,⟨Z2136,Z5706,Z2136,Z2136⟩,⟨Z2912,(R Z6675 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z4036,(R (R Z7648 u92 92) u110 110),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5063 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2316,Z5960,Z2316,Z2316⟩,⟨Z3195,(R Z6865 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4331 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5240,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6139,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3373,(R Z7050 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7280 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4740 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2004,Z5439,Z2004,Z2004⟩,⟨(R u102 Z2789 102),(R (R (R Z6397 u24 24) u88 88) u122 122),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3828,(R (R Z7519 u24 24) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z4946 u22 22) u76 76),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2153,Z5749,Z2153,Z2153⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z6725 u70 70),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z492,(R Z4126 u22 22),(R Z7755 u110 110),Z492⟩,⟨(R (R Z1420 u26 26) u60 60),Z5101,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2355,Z6000,Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R (R Z6911 u70 70) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z688,Z4458,Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5271 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,(R (R (R Z7094 u24 24) u88 88) u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R (R Z7315 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z961,(R Z4796 u22 22),Z961,Z961⟩,⟨(R (R Z2051 u36 36) u38 38),Z5503,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2824 63),Z6547,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R (R Z7537 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z4988 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2197,(R (R Z5778 u36 36) u100 100),Z2197,Z2197⟩,⟨(R u127 Z3061 127),(R Z6755 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4178,(R Z7813 u110 110),(R u79 Z555 79)⟩,⟨Z1495,Z5147,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6043 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R (R (R Z6956 u24 24) u70 70) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4522,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1765,(R Z5316 u22 22),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z7158,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3741,(R (R (R Z7407 u24 24) u88 88) u110 110),Z139⟩,⟨Z986,(R (R Z4865 u36 36) u100 100),Z986,Z986⟩,⟨Z2104,Z5644,Z2104,Z2104⟩,⟨(R Z2881 u24 24),Z6611,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z401 u70 70),(R Z3986 u22 22),(R (R Z7554 u24 24) u88 88),(R Z401 u70 70)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2241,Z5843,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z585,(R Z4264 u22 22),Z585,Z585⟩,⟨Z1535,Z5189,Z1535,Z1535⟩,⟨(R u49 Z2509 49),(R Z6091 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),(R (R Z7018 u70 70) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4577 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z5356 u22 22),Z1871,Z1871⟩,⟨(R u124 Z2682 124),Z6314,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3543,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z7264 u82 82) u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4696,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5400 u22 22),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2753,(R (R Z6376 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u1 Z201 1)⟩,⟨Z1059,(R Z4925 u76 76),Z1059,Z1059⟩,⟨Z2141,(R (R Z5712 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u49 Z2921 49),(R Z6691 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4048,(R Z7668 u92 92),(R u65 Z449 65)⟩,⟨Z1387,Z5069,Z1387,Z1387⟩,⟨Z2339,(R (R Z5974 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3201,(R (R (R Z6887 u24 24) u70 70) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),Z4357,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R (R Z5248 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6147,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7067 u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R (R (R Z7289 u82 82) u110 110) u122 122),(R u1 Z36 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4757,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2015,(R (R Z5454 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2794,Z6426,Z2794,Z2794⟩⟩,⟨⟨Z300,Z3832,(R (R Z7523 u24 24) u88 88),Z300⟩,⟨Z1141,(R (R Z4951 u22 22) u76 76),Z1141,Z1141⟩,⟨Z2164,(R (R Z5763 u36 36) u100 100),Z2164,Z2164⟩,⟨Z3018,(R (R Z6730 u70 70) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z504 90),Z4146,(R Z7763 u110 110),(R u90 Z504 90)⟩,⟨Z1469,Z5124,Z1469,Z1469⟩,⟨Z2364,Z6011,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R (R (R Z6916 u70 70) u82 82) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,(R (R Z4476 u36 36) u100 100),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5276 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6194 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R (R Z7114 u92 92) u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R (R (R Z7319 u24 24) u88 88) u122 122),(R u1 Z91 1)⟩,⟨Z966,(R (R Z4828 u36 36) u100 100),Z966,Z966⟩,⟨(R u102 Z2060 102),Z5601,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2840 127),(R Z6568 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3880,(R (R (R Z7542 u24 24) u88 88) u110 110),Z353⟩,⟨(R Z1259 u26 26),(R Z4999 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2211,(R (R Z5783 u36 36) u100 100),Z2211,Z2211⟩,⟨(R u124 Z3114 124),(R (R Z6760 u82 82) u110 110),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z567,(R Z4191 u22 22),(R Z7822 u122 122),Z567⟩,⟨Z1500,(R (R Z5152 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2465,(R Z6059 u70 70),Z2465,Z2465⟩,⟨(R u63 Z3272 63),(R (R Z6976 u70 70) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4538,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),(R Z5322 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z152,Z3747,Z7444,Z152⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4886,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2112,Z5656,Z2112,Z2112⟩,⟨(R Z2885 u24 24),Z6619,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4002,(R (R Z7559 u24 24) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1341,(R Z5041 u76 76),Z1341,Z1341⟩,⟨Z2249,Z5853,Z2249,Z2249⟩,⟨(R u127 Z3154 127),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z589,(R (R (R Z4276 u22 22) u36 36) u100 100),Z589,Z589⟩,⟨(R u90 Z1539 90),(R Z5196 u22 22),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2514 49),(R (R Z6100 u70 70) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R (R Z7026 u70 70) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4588 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),(R Z5369 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2696 u100 100),(R (R Z6350 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3572,(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7269 u82 82),(R u65 Z23 65)⟩,⟨Z811,Z4710,Z811,Z811⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z5408 u22 22),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6386 u24 24) u88 88) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u65 Z233 65)⟩,⟨Z1070,(R Z4933 u76 76),Z1070,Z1070⟩,⟨Z2145,Z5727,Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z460,(R Z4078 u76 76),(R (R Z7677 u92 92) u122 122),Z460⟩,⟨(R Z1392 u92 92),(R Z5083 u22 22),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2343 u110 110),Z5980,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3225 u122 122),(R Z6896 u70 70),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4424,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R (R Z5258 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R Z6155 u110 110),Z2541,Z2541⟩,⟨Z3399,(R (R Z7086 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7303 u110 110),(R u1 Z40 1)⟩,⟨Z941,(R (R Z4774 u36 36) u100 100),Z941,Z941⟩,⟨Z2027,(R (R Z5465 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u102 Z2798 102),(R Z6464 u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),(R Z4958 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5768 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u63 Z3036 63),Z6740,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4152 u36 36) u100 100),Z7770,(R u15 Z513 15)⟩,⟨Z1478,Z5134,Z1478,Z1478⟩,⟨(R Z2372 u38 38),Z6019,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3254 127),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,Z4500,Z696,Z696⟩,⟨(R (R Z1734 u36 36) u38 38),Z5299,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R Z6199 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z7133 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R Z7379 u110 110),(R u65 Z116 65)⟩,⟨Z972,(R (R Z4849 u36 36) u100 100),Z972,Z972⟩,⟨(R u102 Z2071 102),(R (R Z5610 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3886,(R (R Z7546 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u90 Z1267 90),(R Z5009 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2218,Z5820,Z2218,Z2218⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z6765 u24 24) u88 88),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z574,(R (R Z4214 u36 36) u100 100),(R Z7833 u110 110),Z574⟩,⟨Z1516,Z5167,Z1516,Z1516⟩,⟨Z2478,(R Z6071 u70 70),Z2478,Z2478⟩,⟨(R u127 Z3292 127),(R (R (R Z6981 u70 70) u92 92) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4560 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R (R (R Z5342 u22 22) u36 36) u100 100),Z1808,Z1808⟩,⟨(R (R Z2668 u36 36) u60 60),Z6260,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3517,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,(R (R Z7485 u110 110) u122 122),(R Z164 u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z4905 u22 22) u76 76),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2119,(R (R Z5665 u36 36) u100 100),Z2119,Z2119⟩,⟨Z2897,(R Z6638 u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4012 u36 36) u100 100),(R (R (R (R Z7563 u24 24) u88 88) u110 110) u122 122),(R u1 Z414 1)⟩,⟨Z1350,(R Z5050 u76 76),Z1350,Z1350⟩,⟨(R u124 Z2271 124),Z5865,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3165 127),(R Z6822 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4298 u22 22),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1544 90),(R Z5205 u22 22),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R (R Z7035 u70 70) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),Z4632,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R (R (R Z5375 u22 22) u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2707 49),(R (R Z6361 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R (R Z7236 u82 82) u92 92),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R (R Z7253 u82 82) u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4646,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1907 102),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2733 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3764,(R (R Z7495 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1048 u22 22),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2133,Z5692,Z2133,Z2133⟩,⟨(R Z2909 u88 88),Z6668,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z429,Z4030,(R (R Z7639 u92 92) u110 110),Z429⟩,⟨Z1361,Z5060,Z1361,Z1361⟩,⟨Z2300,(R Z5956 u70 70),Z2300,Z2300⟩,⟨Z3185,(R Z6852 u110 110),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z632 15),Z4324,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5235,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z7046 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7275 u82 82),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4728,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,Z5432,Z1990,Z1990⟩,⟨(R u102 Z2782 102),(R (R Z6393 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z249,Z3817,(R (R Z7515 u24 24) u88 88),Z249⟩,⟨Z1111,(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),Z1111,Z1111⟩,⟨Z2150,Z5737,Z2150,Z2150⟩,⟨Z2971,(R Z6722 u70 70),Z2971,Z2971⟩⟩,⟨⟨(R Z484 u26 26),(R Z4106 u76 76),(R Z7693 u110 110),(R Z484 u26 26)⟩,⟨Z1411,(R (R Z5092 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2351,Z5996,Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z679,Z4440,Z679,Z679⟩,⟨Z1659,Z5267,Z1659,Z1659⟩,⟨(R u49 Z2546 49),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7311 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z951,(R (R (R Z4789 u22 22) u36 36) u100 100),Z951,Z951⟩,⟨Z2039,(R (R Z5470 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u63 Z2811 63),Z6535,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R (R Z7533 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1174,(R Z4983 u76 76),Z1174,Z1174⟩,⟨Z2189,(R (R Z5774 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4172,Z7805,(R u15 Z531 15)⟩,⟨Z1490,Z5143,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6031 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4514 u36 36) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u102 Z1756 102),Z5311,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2622 113),(R Z6210 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,Z7153,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R (R Z7401 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z980,(R (R Z4862 u36 36) u100 100),Z980,Z980⟩,⟨Z2084,Z5628,Z2084,Z2084⟩,⟨Z2865,Z6604,Z2865,Z2865⟩⟩,⟨⟨Z386,Z3978,(R (R (R Z7551 u24 24) u88 88) u122 122),Z386⟩,⟨Z1287,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1287,Z1287⟩,⟨Z2237,Z5828,Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z581,(R Z4253 u22 22),(R (R Z7845 u110 110) u122 122),Z581⟩,⟨(R u90 Z1532 90),Z5184,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2503 u110 110),(R Z6083 u70 70),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7015 u70 70) u122 122),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4572 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R Z5351 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z6294 u24 24) u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3539,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7257 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1953 102),(R Z5397 u22 22),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2744 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3771,(R (R (R Z7503 u24 24) u88 88) u92 92),(R (R Z193 u76 76) u100 100)⟩,⟨Z1053,(R Z4918 u76 76),Z1053,Z1053⟩,⟨Z2137,(R (R Z5709 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u49 Z2914 49),Z6679,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4038,(R (R Z7651 u92 92) u122 122),(R u65 Z441 65)⟩,⟨Z1367,Z5066,Z1367,Z1367⟩,⟨Z2318,(R Z5962 u82 82),Z2318,Z2318⟩,⟨Z3196,Z6866,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4332 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5243,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,(R (R Z7054 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R (R Z7282 u82 82) u122 122),(R u65 Z32 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2006,Z5442,Z2006,Z2006⟩,⟨Z2790,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2790,Z2790⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3829,(R (R Z7520 u24 24) u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z4947 u22 22) u76 76),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2154,Z5751,Z2154,Z2154⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6726 u70 70),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u90 Z495 90),Z4132,(R Z7758 u122 122),(R u90 Z495 90)⟩,⟨Z1447,(R (R Z5117 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2358,Z6004,Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,Z4460,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5272 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6182 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z7108 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3699,(R (R (R Z7316 u24 24) u88 88) u110 110),(R (R Z87 u70 70) u82 82)⟩,⟨Z963,(R Z4798 u22 22),Z963,Z963⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5588 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6548,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R (R (R Z7538 u24 24) u88 88) u122 122),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z4990 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,(R (R Z5779 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u127 Z3062 127),(R Z6756 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4186,(R (R Z7814 u110 110) u122 122),(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5149 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4525,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R (R (R Z5317 u22 22) u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2633 113),(R Z6223 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z7159 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3742,(R (R (R Z7410 u24 24) u88 88) u122 122),Z141⟩,⟨Z990,(R (R Z4867 u36 36) u100 100),Z990,Z990⟩,⟨Z2107,Z5647,Z2107,Z2107⟩,⟨(R Z2882 u24 24),Z6612,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3992,(R (R Z7555 u24 24) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R Z5033 u76 76),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,⟨Z2242,Z5846,Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R (R Z6799 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z586,(R Z4266 u22 22),Z586,Z586⟩,⟨Z1536,Z5191,Z1536,Z1536⟩,⟨(R u49 Z2510 49),(R Z6094 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R (R Z7021 u70 70) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4578 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,(R Z5362 u22 22),Z1885,Z1885⟩,⟨(R u124 Z2684 124),Z6322,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3553,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7265 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4698,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z5402 u22 22),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2755,(R (R Z6378 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u1 Z211 1)⟩,⟨Z1063,(R Z4926 u76 76),Z1063,Z1063⟩,⟨Z2142,(R (R Z5713 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u49 Z2927 49),Z6703,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4058 u22 22) u76 76),(R (R Z7669 u92 92) u110 110),(R u65 Z450 65)⟩,⟨(R Z1388 u92 92),Z5072,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2340,(R (R Z5975 u24 24) u88 88),Z2340,Z2340⟩,⟨Z3212,(R (R Z6889 u70 70) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z657 79),Z4359,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),Z5253,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),Z6148,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R Z7290 u82 82),(R u1 Z37 1)⟩,⟨Z917,(R (R Z4758 u36 36) u100 100),Z917,Z917⟩,⟨Z2016,Z5460,Z2016,Z2016⟩,⟨(R u102 Z2795 102),Z6430,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3842,(R (R Z7524 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1150 u24 24),(R Z4954 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2166,(R (R Z5764 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u63 Z3030 63),(R Z6731 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4149 u36 36) u100 100),(R (R Z7765 u110 110) u122 122),(R u90 Z505 90)⟩,⟨Z1470,Z5127,Z1470,Z1470⟩,⟨Z2367,(R Z6013 u110 110),Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4484,Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5288,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6195 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R (R Z7117 u92 92) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R Z7341 u92 92),(R u1 Z92 1)⟩,⟨Z967,Z4831,Z967,Z967⟩,⟨Z2065,Z5604,Z2065,Z2065⟩,⟨(R u127 Z2841 127),Z6571,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z354,Z3881,(R (R Z7543 u24 24) u88 88),Z354⟩,⟨(R u90 Z1262 90),(R Z5001 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2212,(R (R Z5785 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u124 (R Z3118 u122 122) 124),(R Z6761 u82 82),(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨Z568,Z4196,(R Z7823 u110 110),Z568⟩,⟨Z1503,(R (R Z5153 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2475,(R Z6064 u70 70),Z2475,Z2475⟩,⟨(R u63 Z3273 63),(R (R Z6977 u70 70) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4542,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),(R Z5323 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R (R Z6232 u82 82) u122 122),Z2647,Z2647⟩,⟨Z3503,(R Z7181 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z153,Z3749,Z7455,Z153⟩,⟨(R (R Z1019 u82 82) u88 88),Z4888,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2113,Z5659,Z2113,Z2113⟩,⟨Z2886,(R Z6628 u122 122),Z2886,Z2886⟩⟩,⟨⟨Z406,Z4004,(R (R (R Z7560 u24 24) u88 88) u122 122),Z406⟩,⟨Z1343,(R Z5046 u76 76),Z1343,Z1343⟩,⟨Z2255,Z5854,Z2255,Z2255⟩,⟨(R u127 Z3162 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,(R Z4282 u22 22),Z590,Z590⟩,⟨Z1540,(R Z5197 u22 22),Z1540,Z1540⟩,⟨(R u49 Z2515 49),(R Z6102 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R (R Z7031 u70 70) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),Z4624,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),(R Z5370 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2700,Z2700⟩,⟨Z3575,(R (R Z7227 u82 82) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R (R Z7271 u82 82) u122 122),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4712,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z5411 u22 22),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6387 u24 24) u88 88) u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),(R u65 Z237 65)⟩,⟨Z1071,(R Z4936 u76 76),Z1071,Z1071⟩,⟨Z2146,Z5728,Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z470,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7678 u92 92) u110 110),Z470⟩,⟨Z1393,(R Z5084 u22 22),Z1393,Z1393⟩,⟨(R Z2344 u110 110),Z5990,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3226 u110 110) u122 122),(R (R Z6897 u70 70) u110 110),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨Z669,Z4426,Z669,Z669⟩,⟨(R (R Z1653 u88 88) u92 92),Z5260,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2542 49),Z6159,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3403,(R (R Z7087 u24 24) u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R (R Z7307 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z943,Z4780,Z943,Z943⟩,⟨Z2028,(R (R Z5466 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u102 Z2799 102),(R Z6468 u92 92),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R (R Z7528 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1155,(R Z4962 u76 76),Z1155,Z1155⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5769 u36 36) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u63 Z3037 63),Z6741,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4158,(R Z7778 u110 110),(R u15 Z517 15)⟩,⟨Z1479,Z5135,Z1479,Z1479⟩,⟨(R Z2373 u38 38),Z6022,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3255 127),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,Z4502,Z697,Z697⟩,⟨(R (R Z1735 u36 36) u38 38),Z5302,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R Z6200 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,Z7134,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z7380,(R u65 Z117 65)⟩,⟨Z973,Z4852,Z973,Z973⟩,⟨(R u102 Z2072 102),(R (R Z5611 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2850 127),(R Z6587 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3907,(R (R Z7547 u24 24) u88 88),(R Z376 u24 24)⟩,⟨(R u90 Z1268 90),(R Z5011 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2219,Z5822,Z2219,Z2219⟩,⟨(R u124 (R Z3122 u92 92) 124),Z6772,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨Z575,(R (R Z4215 u36 36) u100 100),(R Z7836 u122 122),Z575⟩,⟨(R u90 Z1527 90),Z5173,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2479,(R Z6076 u70 70),Z2479,Z2479⟩,⟨(R u127 Z3293 127),(R (R Z6997 u70 70) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4561 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R Z5344 u22 22),Z1809,Z1809⟩,⟨(R Z2669 u60 60),Z6263,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3521,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3760,(R (R (R Z7489 u24 24) u88 88) u92 92),(R Z165 u36 36)⟩,⟨Z1023,(R Z4906 u76 76),Z1023,Z1023⟩,⟨Z2121,(R (R Z5668 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2902,Z6655,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R (R Z7564 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1351,(R Z5051 u76 76),Z1351,Z1351⟩,⟨(R u124 Z2274 124),Z5867,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3166 127),(R (R Z6825 u92 92) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4300 u22 22),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1545 90),(R Z5207 u22 22),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2525 113),Z6112,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z7038 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),Z4634,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z7241 u82 82),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R Z7254 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z766 15),Z4648,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z5393 u22 22),Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3765,(R (R (R Z7500 u24 24) u88 88) u122 122),(R Z190 u100 100)⟩,⟨Z1049,(R Z4914 u76 76),Z1049,Z1049⟩,⟨Z2134,Z5699,Z2134,Z2134⟩,⟨(R Z2910 u88 88),(R Z6670 u122 122),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R (R Z7642 u92 92) u122 122),(R u65 Z434 65)⟩,⟨Z1362,Z5061,Z1362,Z1362⟩,⟨Z2303,Z5958,Z2303,Z2303⟩,⟨Z3189,(R Z6859 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4329 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5236,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6132,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7047 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7276 u82 82),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,(R (R Z5433 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u102 Z2787 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z258,Z3823,(R (R Z7516 u24 24) u88 88),Z258⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z4944 u22 22) u76 76),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2151,Z5746,Z2151,Z2151⟩,⟨(R Z2986 u60 60),(R Z6723 u70 70),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4110 u76 76),(R Z7714 u110 110),(R Z485 u26 26)⟩,⟨(R (R Z1416 u26 26) u60 60),Z5094,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨Z2352,Z5998,Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R (R Z6909 u70 70) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z680,Z4446,Z680,Z680⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5269 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,(R (R Z7092 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,(R (R Z7313 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z952,(R Z4791 u22 22),Z952,Z952⟩,⟨Z2040,(R (R Z5472 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u63 Z2814 63),Z6536,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R (R Z7534 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),(R Z4984 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,(R (R Z5775 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6751 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4174,(R Z7807 u122 122),(R u79 Z550 79)⟩,⟨Z1491,Z5144,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6032 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z4515 u36 36) u100 100),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u102 Z1757 102),(R Z5314 u22 22),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2623 113),(R Z6212 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7154 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R (R Z7403 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z984,(R (R Z4863 u36 36) u100 100),Z984,Z984⟩,⟨Z2087,Z5634,Z2087,Z2087⟩,⟨Z2871,Z6607,Z2871,Z2871⟩⟩,⟨⟨Z397,Z3980,(R (R Z7552 u24 24) u88 88),Z397⟩,⟨(R u90 Z1320 90),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2238,Z5838,Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z582,(R Z4255 u22 22),(R Z7849 u110 110),Z582⟩,⟨(R u90 Z1533 90),Z5186,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2504 u110 110),(R (R Z6086 u70 70) u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3298 127),(R Z7016 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4574 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R Z5352 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2678 124),(R Z6304 u92 92),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3540,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7259 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),Z4680,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),(R Z5398 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2745 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3773,(R (R (R Z7504 u24 24) u88 88) u92 92),Z194⟩,⟨Z1057,(R Z4920 u76 76),Z1057,Z1057⟩,⟨Z2138,(R (R Z5710 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u49 Z2917 49),Z6684,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4040,(R (R Z7663 u92 92) u110 110),(R u65 Z446 65)⟩,⟨Z1381,Z5067,Z1381,Z1381⟩,⟨Z2319,Z5970,Z2319,Z2319⟩,⟨Z3197,(R Z6873 u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),Z4340,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5246,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6142,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,Z7058,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R (R Z7287 u82 82) u110 110),(R u65 Z34 65)⟩,⟨(R Z887 u22 22),(R Z4744 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2009,Z5443,Z2009,Z2009⟩,⟨(R u102 Z2791 102),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3830,(R (R (R Z7521 u24 24) u88 88) u122 122),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z4948 u22 22) u76 76),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2155,(R (R Z5761 u36 36) u100 100),Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R (R Z6727 u70 70) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z4140,(R Z7759 u110 110),(R u90 Z502 90)⟩,⟨Z1455,Z5120,Z1455,Z1455⟩,⟨Z2360,Z6006,Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4468,Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5273 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6184 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,(R Z7111 u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R (R Z7317 u24 24) u88 88),Z88⟩,⟨Z964,(R (R Z4803 u36 36) u100 100),Z964,Z964⟩,⟨(R u102 Z2058 102),Z5595,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2834 127),Z6551,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R (R Z7539 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1181,(R Z4991 u76 76),Z1181,Z1181⟩,⟨Z2203,(R (R Z5780 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u127 Z3063 127),(R Z6757 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4189 u22 22),(R Z7816 u122 122),(R u79 Z557 79)⟩,⟨Z1497,(R (R Z5150 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R (R (R (R Z6958 u24 24) u70 70) u88 88) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4526,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1785,(R Z5319 u22 22),Z1785,Z1785⟩,⟨(R u113 Z2634 113),(R Z6226 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z7160,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3745,(R Z7419 u110 110),Z146⟩,⟨Z1006,Z4876,Z1006,Z1006⟩,⟨Z2108,(R (R Z5653 u36 36) u100 100),Z2108,Z2108⟩,⟨(R Z2883 u24 24),(R Z6614 u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3998,(R (R (R Z7556 u24 24) u88 88) u122 122),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5037 u76 76),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2243,Z5847,Z2243,Z2243⟩,⟨(R u127 Z3152 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z587,(R Z4270 u22 22),Z587,Z587⟩,⟨(R u90 Z1537 90),(R Z5193 u22 22),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2511 49),(R Z6096 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R (R Z7023 u70 70) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4579 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,(R (R (R Z5363 u22 22) u36 36) u100 100),Z1886,Z1886⟩,⟨(R u124 Z2688 124),Z6332,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3559,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7266 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4706,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5404 u22 22),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨Z2764,(R (R Z6379 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u1 Z213 1)⟩,⟨Z1065,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1065,Z1065⟩,⟨Z2143,(R (R Z5714 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R Z6712 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4060 u22 22) u76 76),(R Z7671 u92 92),(R u65 Z452 65)⟩,⟨(R Z1389 u92 92),(R (R (R Z5078 u22 22) u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2341,(R (R Z5976 u24 24) u88 88),Z2341,Z2341⟩,⟨Z3218,(R Z6893 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z658 79),Z4360,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,Z5254,Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6151,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R (R Z7084 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R (R Z7291 u82 82) u122 122),(R u1 Z38 1)⟩,⟨Z922,Z4761,Z922,Z922⟩,⟨Z2024,Z5461,Z2024,Z2024⟩,⟨(R u102 Z2796 102),(R Z6448 u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3843,(R (R Z7525 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1151 u24 24),(R Z4955 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2171,(R (R Z5765 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u63 Z3031 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4150 u36 36) u100 100),Z7766,(R Z507 u76 76)⟩,⟨Z1471,(R (R Z5128 u36 36) u100 100),Z1471,Z1471⟩,⟨(R Z2369 u38 38),(R Z6014 u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3252 127),(R (R Z6945 u70 70) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,Z4494,Z694,Z694⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6196 u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3458,Z7131,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7356,(R u1 Z104 1)⟩,⟨Z969,(R (R Z4839 u36 36) u100 100),Z969,Z969⟩,⟨Z2066,Z5607,Z2066,Z2066⟩,⟨(R u127 Z2846 127),Z6574,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z357,Z3884,(R (R Z7544 u24 24) u88 88),Z357⟩,⟨(R u90 Z1264 90),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2214,(R (R Z5787 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u124 (R (R Z3119 u92 92) u122 122) 124),(R Z6762 u82 82),(R u124 (R (R Z3119 u92 92) u122 122) 124),(R u124 (R (R Z3119 u92 92) u122 122) 124)⟩⟩,⟨⟨Z569,Z4210,(R Z7827 u110 110),Z569⟩,⟨Z1504,(R (R Z5154 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2476,(R Z6066 u70 70),Z2476,Z2476⟩,⟨(R u63 Z3274 63),(R (R (R Z6978 u70 70) u92 92) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4550,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),(R Z5326 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2654,(R (R Z6238 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3505,(R Z7186 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R Z7460 u122 122),Z158⟩,⟨(R (R Z1020 u82 82) u92 92),Z4893,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2115,Z5660,Z2115,Z2115⟩,⟨Z2891,Z6630,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z408 1),Z4006,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u1 Z408 1)⟩,⟨Z1344,(R Z5047 u76 76),Z1344,Z1344⟩,⟨(R (R Z2263 u36 36) u60 60),Z5859,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3163 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,(R Z4290 u22 22),Z591,Z591⟩,⟨Z1541,(R (R (R Z5198 u22 22) u36 36) u100 100),Z1541,Z1541⟩,⟨(R u49 Z2518 49),(R Z6103 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R (R Z7032 u70 70) u110 110),Z3324,Z3324⟩⟩,⟨⟨Z758,Z4626,Z758,Z758⟩,⟨(R Z1896 u38 38),(R Z5372 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2705 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3582,(R (R Z7231 u82 82) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7272 u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4718,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5412 u22 22),Z1977,Z1977⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z6388 u24 24) u88 88) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3813,(R (R Z7512 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1072,(R (R Z4937 u22 22) u76 76),Z1072,Z1072⟩,⟨Z2147,Z5729,Z2147,Z2147⟩,⟨(R u113 Z2956 113),(R Z6718 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z472,(R Z4090 u76 76),(R (R Z7683 u92 92) u110 110),Z472⟩,⟨Z1399,(R Z5087 u22 22),Z1399,Z1399⟩,⟨(R Z2345 u110 110),Z5991,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3227 u110 110),(R Z6898 u70 70),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z671,(R (R Z4430 u36 36) u100 100),Z671,Z671⟩,⟨(R (R Z1654 u88 88) u92 92),Z5261,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2543 49),Z6164,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7088 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u1 Z42 1)⟩,⟨Z948,(R Z4784 u22 22),Z948,Z948⟩,⟨Z2029,(R (R Z5467 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2801,(R Z6472 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z328 79),Z3849,(R (R Z7529 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1167,(R Z4963 u76 76),Z1167,Z1167⟩,⟨(R Z2186 u122 122),(R (R Z5770 u36 36) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6742,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4160,Z7798,(R u15 Z518 15)⟩,⟨Z1480,(R (R Z5138 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2401,Z6024,Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,Z4504,Z703,Z703⟩,⟨(R Z1736 u36 36),Z5303,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2609 49),(R Z6202 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,Z7137,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3727,(R Z7387 u122 122),(R u65 Z118 65)⟩,⟨Z974,Z4855,Z974,Z974⟩,⟨Z2076,(R (R Z5613 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u127 Z2852 127),Z6591,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z3911 u22 22),(R (R (R Z7548 u24 24) u88 88) u110 110),(R Z377 u24 24)⟩,⟨(R u90 Z1271 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2224,Z5823,Z2224,Z2224⟩,⟨(R u124 (R (R Z3123 u92 92) u122 122) 124),Z6777,(R u124 (R (R Z3123 u92 92) u122 122) 124),(R u124 (R (R Z3123 u92 92) u122 122) 124)⟩⟩,⟨⟨Z577,(R (R Z4216 u36 36) u100 100),(R Z7837 u110 110),Z577⟩,⟨Z1528,Z5174,Z1528,Z1528⟩,⟨Z2498,(R Z6078 u70 70),Z2498,Z2498⟩,⟨(R u127 Z3294 127),(R Z6998 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4563 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,(R Z5345 u22 22),Z1810,Z1810⟩,⟨(R Z2670 u36 36),Z6272,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3524,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R (R Z7490 u24 24) u88 88),Z173⟩,⟨Z1037,(R Z4908 u76 76),Z1037,Z1037⟩,⟨Z2125,(R (R Z5669 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2906,Z6656,Z2906,Z2906⟩⟩,⟨⟨(R u1 Z423 1),Z4020,(R (R (R Z7565 u24 24) u88 88) u122 122),(R u1 Z423 1)⟩,⟨Z1355,(R Z5053 u76 76),Z1355,Z1355⟩,⟨(R u124 Z2280 124),Z5870,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3175,(R Z6827 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),(R Z4302 u22 22),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1546,(R (R Z5212 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2526 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),Z4636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),(R (R (R Z5377 u22 22) u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2727 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3594,(R (R Z7244 u82 82) u110 110),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R Z7255 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4652,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R Z5394 u22 22),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3767,(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨Z1051,(R Z4916 u76 76),Z1051,Z1051⟩,⟨Z2135,Z5704,Z2135,Z2135⟩,⟨(R Z2911 u88 88),(R Z6672 u122 122),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z4034,(R Z7646 u92 92),(R u65 Z437 65)⟩,⟨Z1364,Z5062,Z1364,Z1364⟩,⟨Z2304,Z5959,Z2304,Z2304⟩,⟨Z3194,Z6864,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4330 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5237 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R (R Z7049 u82 82) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R Z7279 u82 82) u110 110),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4735 u22 22) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,Z5435,Z2002,Z2002⟩,⟨Z2788,(R (R Z6395 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R Z269 u38 38),Z3826,(R (R (R Z7518 u24 24) u88 88) u110 110),(R Z269 u38 38)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4945 u22 22) u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2152,Z5747,Z2152,Z2152⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6724 u70 70),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4118 u76 76),Z7754,(R u90 Z491 90)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5099,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2354,Z5999,Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R (R Z6910 u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,Z4456,Z682,Z682⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5270 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R (R Z7093 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R (R Z7314 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z960,(R Z4795 u22 22),Z960,Z960⟩,⟨Z2050,Z5499,Z2050,Z2050⟩,⟨(R u63 Z2815 63),Z6539,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R Z4987 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2193,(R (R Z5776 u36 36) u100 100),Z2193,Z2193⟩,⟨(R u127 Z3057 127),(R Z6754 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4176,(R Z7812 u110 110),(R u79 Z551 79)⟩,⟨Z1494,Z5145,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6042 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z4516 u36 36) u100 100),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1762 u100 100),(R Z5315 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z7155,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R (R Z7404 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z985,(R (R Z4864 u36 36) u100 100),Z985,Z985⟩,⟨Z2099,Z5637,Z2099,Z2099⟩,⟨Z2880,Z6608,Z2880,Z2880⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3982,(R (R (R Z7553 u24 24) u88 88) u110 110),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,⟨Z2240,Z5842,Z2240,Z2240⟩,⟨(R u63 Z3136 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z584,(R Z4262 u22 22),(R (R Z7850 u110 110) u122 122),Z584⟩,⟨Z1534,Z5187,Z1534,Z1534⟩,⟨Z2505,(R (R Z6087 u70 70) u110 110),Z2505,Z2505⟩,⟨(R u127 Z3299 127),(R Z7017 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4576 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R (R (R Z5353 u22 22) u36 36) u100 100),Z1817,Z1817⟩,⟨Z2680,Z6311,Z2680,Z2680⟩,⟨Z3542,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7261 u82 82) u110 110),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4694,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1962 102),(R Z5399 u22 22),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2750,(R (R Z6375 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R (R (R Z7505 u24 24) u88 88) u92 92),(R u1 Z200 1)⟩,⟨Z1058,(R (R Z4921 u22 22) u76 76),Z1058,Z1058⟩,⟨Z2139,(R (R Z5711 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u49 Z2920 49),(R Z6688 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R Z7665 u92 92),(R u65 Z447 65)⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨Z2338,Z5972,Z2338,Z2338⟩,⟨Z3200,(R (R Z6884 u70 70) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),Z4352,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5247,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6144,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z7062,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R (R Z7288 u82 82) u110 110),Z35⟩,⟨(R Z888 u26 26),(R Z4747 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2010,(R (R Z5444 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u102 Z2793 102),(R Z6404 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3831,(R (R Z7522 u24 24) u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1129,(R (R Z4949 u22 22) u76 76),Z1129,Z1129⟩,⟨Z2156,(R (R Z5762 u36 36) u100 100),Z2156,Z2156⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6728 u70 70),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z503,Z4142,(R Z7762 u122 122),Z503⟩,⟨Z1464,Z5123,Z1464,Z1464⟩,⟨Z2361,Z6008,Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R (R Z6915 u70 70) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,Z4470,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5274 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R Z7112 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R (R Z7318 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z965,Z4810,Z965,Z965⟩,⟨(R u102 Z2059 102),(R (R Z5598 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2837 127),(R Z6555 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3879,(R (R Z7541 u24 24) u88 88),Z349⟩,⟨Z1235,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2204,(R (R Z5782 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u124 Z3105 124),(R Z6758 u82 82),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4190 u22 22),(R Z7819 u110 110),(R Z562 u76 76)⟩,⟨Z1499,(R (R Z5151 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2454,(R (R Z6056 u70 70) u92 92),Z2454,Z2454⟩,⟨(R u63 Z3268 63),(R (R Z6975 u70 70) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4534,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),(R Z5321 u22 22),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6228 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z7167 u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z147,Z3746,(R (R Z7430 u92 92) u110 110),Z147⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4885,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2110,Z5655,Z2110,Z2110⟩,⟨(R Z2884 u24 24),(R Z6615 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z404 u88 88),Z4000,(R (R (R Z7557 u24 24) u88 88) u110 110),(R Z404 u88 88)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R Z5038 u76 76),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,⟨Z2246,Z5849,Z2246,Z2246⟩,⟨(R u127 Z3153 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z588,(R (R (R Z4274 u22 22) u36 36) u100 100),Z588,Z588⟩,⟨(R u90 Z1538 90),(R Z5195 u22 22),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2512 49),(R (R Z6098 u70 70) u122 122),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3320,(R Z7024 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4580 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),(R Z5366 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u124 Z2691 124),(R Z6348 u122 122),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3561,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z7268 u82 82) u110 110),(R u65 Z22 65)⟩,⟨(R Z810 u76 76),Z4708,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z5407 u22 22),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R Z2774 u38 38),(R (R Z6383 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u65 Z232 65)⟩,⟨Z1069,(R Z4930 u76 76),Z1069,Z1069⟩,⟨Z2144,(R (R Z5716 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z6713 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,(R Z4070 u76 76),(R (R Z7674 u92 92) u110 110),Z459⟩,⟨(R Z1390 u92 92),(R Z5081 u22 22),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2342 u110 110),Z5978,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3224 u110 110) u122 122),(R Z6895 u70 70),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4368,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z5257,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z6152,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R (R Z7085 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R (R Z7293 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z940,Z4764,Z940,Z940⟩,⟨Z2025,Z5463,Z2025,Z2025⟩,⟨Z2797,(R Z6460 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z308 15),Z3845,(R (R Z7526 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2177,(R (R Z5767 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u63 Z3035 63),Z6738,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,(R (R Z4151 u36 36) u100 100),(R Z7767 u122 122),Z512⟩,⟨Z1473,Z5131,Z1473,Z1473⟩,⟨(R Z2370 u38 38),(R Z6015 u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4498,Z695,Z695⟩,⟨(R (R Z1733 u36 36) u38 38),Z5297,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2594,(R Z6198 u82 82),Z2594,Z2594⟩,⟨Z3460,Z7132,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7361 u122 122),(R u65 Z115 65)⟩,⟨Z970,Z4842,Z970,Z970⟩,⟨(R u102 Z2070 102),(R (R Z5609 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2847 127),Z6579,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,Z3885,(R (R (R Z7545 u24 24) u88 88) u122 122),Z366⟩,⟨(R u90 Z1265 90),(R Z5008 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2217,Z5819,Z2217,Z2217⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),(R (R Z6763 u82 82) u122 122),(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩⟩,⟨⟨Z573,(R (R Z4213 u36 36) u100 100),(R (R Z7829 u110 110) u122 122),Z573⟩,⟨Z1510,(R (R Z5156 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2477,(R Z6070 u70 70),Z2477,Z2477⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z6980 u70 70) u92 92),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4558 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R Z5341 u22 22),Z1791,Z1791⟩,⟨Z2660,(R (R Z6240 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3506,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z162,Z3758,(R Z7483 u110 110),Z162⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4904 u76 76),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2116,(R (R Z5664 u36 36) u100 100),Z2116,Z2116⟩,⟨Z2896,Z6632,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4010 u36 36) u100 100),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u1 Z411 1)⟩,⟨Z1345,(R Z5048 u76 76),Z1345,Z1345⟩,⟨Z2269,Z5863,Z2269,Z2269⟩,⟨(R u127 Z3164 127),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R Z4294 u22 22),Z618,Z618⟩,⟨(R u90 Z1543 90),(R Z5204 u22 22),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2522 49),(R Z6104 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,(R (R (R Z7033 u70 70) u110 110) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),Z4628,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R (R (R Z5374 u22 22) u36 36) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7273 u82 82),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4720,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,(R Z5414 u22 22),Z1978,Z1978⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6390 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3814,(R (R Z7513 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1074,(R (R Z4939 u22 22) u76 76),Z1074,Z1074⟩,⟨Z2148,Z5731,Z2148,Z2148⟩,⟨(R u113 Z2958 113),(R (R Z6719 u70 70) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4098 u76 76),(R (R (R Z7684 u92 92) u110 110) u122 122),(R Z482 u26 26)⟩,⟨Z1400,Z5089,Z1400,Z1400⟩,⟨Z2347,Z5992,Z2347,Z2347⟩,⟨(R (R Z3228 u110 110) u122 122),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨Z676,(R (R Z4432 u36 36) u100 100),Z676,Z676⟩,⟨(R Z1656 u88 88),Z5264,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2544 49),(R Z6166 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R (R Z7089 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R (R Z7309 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z949,(R Z4786 u22 22),Z949,Z949⟩,⟨Z2030,(R (R Z5468 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2806,(R Z6488 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R (R (R Z7530 u24 24) u88 88) u122 122),(R u79 Z331 79)⟩,⟨Z1168,(R Z4965 u76 76),Z1168,Z1168⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5771 u36 36) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6747 u122 122),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4168,(R Z7799 u110 110),(R u15 Z519 15)⟩,⟨Z1481,Z5140,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6026 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z709,Z4510,Z709,Z709⟩,⟨(R Z1737 u38 38),Z5306,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),(R Z6203 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7142,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u65 Z126 65)⟩,⟨Z978,(R (R Z4860 u36 36) u100 100),Z978,Z978⟩,⟨(R Z2081 u100 100),(R (R Z5614 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,(R Z6600 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z3934 u36 36) u100 100),(R (R Z7549 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1277,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1277,Z1277⟩,⟨Z2230,Z5824,Z2230,Z2230⟩,⟨Z3124,(R (R Z6779 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z579,Z4224,(R (R Z7839 u110 110) u122 122),Z579⟩,⟨Z1530,Z5177,Z1530,Z1530⟩,⟨(R Z2501 u110 110),(R Z6079 u70 70),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7010 u70 70),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4564 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),(R Z5348 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6276,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3525,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z179,Z3762,(R (R Z7491 u24 24) u88 88),Z179⟩,⟨Z1038,(R Z4909 u76 76),Z1038,Z1038⟩,⟨Z2128,(R (R Z5671 u36 36) u100 100),Z2128,Z2128⟩,⟨(R Z2907 u88 88),(R Z6659 u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z424 1),Z4022,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u1 Z424 1)⟩,⟨Z1356,(R Z5055 u76 76),Z1356,Z1356⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5899 u24 24) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3177,Z6842,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z630 15),(R Z4310 u22 22),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1550,Z5218,Z1550,Z1550⟩,⟨(R u113 Z2527 113),Z6120,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z7044 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),Z4638,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z5378 u22 22) u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,(R Z7248 u82 82),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34169 ok34169)
