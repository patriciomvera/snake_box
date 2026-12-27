import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 9003074068540780544074) (lf 57349)) (node (lf 1368227) (lf 136351656640566) (lf 1368227) (lf 1368227)) (node (lf 62127843434513) (lf 74773166751752) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664576181) (lf 990866690986934280) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 109960357789828) (lf 1135020366734786638) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816619602099) (lf 1116998268757737516) (lf 102816619602099) (lf 102816619602099)) (node (lf 12691900403601495359512) (lf 909832139229970470) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 70926889558125) (lf 990868890010189836) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805715081) (lf 98959536521240) (lf 10805715081) (lf 10805715081)) (node (lf 105565532897460) (lf 963875879145603136) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892515) (lf 1099000917913403462) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 7305739406784581795878) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 136349911810076) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 981897974504915022) (lf 113812943986823) (lf 113812943986823)) (node (lf 110016824881924623227781164) (lf 5460866824533992112136) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359035) (lf 1062947375842721842) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3178869) (lf 115455700959314) (lf 1335443)) (node (lf 1035927981531652258) (lf 136352327729216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438002440724053245970) (lf 891789698409218060) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 9002677717688710758412) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 9664299024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852204085) (lf 15033073708) (lf 7852204085) (lf 7852204085)) (node (lf 51133398294557) (lf 1099000915765919782) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050845) (lf 765693306419363860) (lf 17249050845) (lf 17249050845))) (node (node (lf 1220629) (lf 123157785034776) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 123158724706376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 115455096930384) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 1062940778773151782) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 9298059818845317169180) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933703852041) (lf 9298276019115222040654) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194343) (lf 6789068426640514777096) (lf 16175194343) (lf 16175194343)) (node (lf 3342663) (lf 8707755016679445807160) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 7315234859) (lf 15034073166) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158293) (lf 1098955282677751820) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305946681) (lf 9002776796880513089548) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 79174300680324) (lf 981863889644453904) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730989123407855638) (lf 7600923348458071916596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123160135155868) (lf 97862910935090) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105595) (lf 891794095449096212) (lf 2105595) (lf 2105595))) (node (node (lf 98966516703364) (lf 136347495530520) (lf 98966516703364) (lf 98966516703364)) (node (lf 516155) (lf 9298140907827865796680) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820872) (lf 122609640079442) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473693) (lf 8707755008982864412714) (lf 3473693) (lf 3473693))) (node (node (lf 778263) (lf 1008923974744850460) (lf 778263) (lf 778263)) (node (lf 128657491869899) (lf 9298140915524447191126) (lf 128657491869899) (lf 128657491869899)) (node (lf 13577380161132323209296) (lf 8117333079141820743688) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3227987) (lf 1098979471933505592) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 12215148598) (lf 1122313) (lf 1122313)) (node (lf 16174817455) (lf 16644833400) (lf 16174817455) (lf 16174817455)) (node (lf 999917328870719638) (lf 990873288258060308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 891789697402585100) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 360472) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 9150512902146787754038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668512) (lf 1062972119954849848) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 945837292588253204) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210772) (lf 1135024762163740696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 614467) (lf 138546787287116) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 129757338239064) (lf 16040943819) (lf 16040943819)) (node (lf 3391789) (lf 9003074050948594499626) (lf 3391789) (lf 3391789))) (node (node (lf 1564815) (lf 109962840309806) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 115461539487826) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 7748524298456525225992) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 1062958370959065158) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3178861) (lf 1062964968028782672) (lf 155655)) (node (lf 160535408967724) (lf 12482871354) (lf 160535408967724) (lf 160535408967724)) (node (lf 62127843385361) (lf 74773770788872) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664461493) (lf 1062924286098735112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1812045835) (lf 123159933378650) (lf 1812045835) (lf 1812045835)) (node (lf 133603213631667) (lf 1080973869248479276) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 945860936248999974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 990868890815528972) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5570207763) (lf 5637505048) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261812) (lf 8043744292016778559552) (lf 136352328261812) (lf 136352328261812)) (node (lf 1089999768121016482) (lf 111063492919370) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3227907) (lf 828753596807315494) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 123155771654172) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865450695) (lf 1135020364117213262) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1135039063399416036) (lf 6789032397843495747592) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375425) (lf 9002956961756329164850) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3342709) (lf 1098993765584797778) (lf 1409359877)) (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 76972189941772) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 747674509326467084) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 123154966347792) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622771) (lf 131956428636204) (lf 12416622771) (lf 12416622771)) (node (lf 68725718556749) (lf 105014769680426) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980484317) (lf 6789203541226405904404) (lf 16980484317) (lf 16980484317))) (node (node (lf 46731190542357) (lf 123158187737112) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840477) (lf 927851480038883400) (lf 12550840477) (lf 12550840477)) (node (lf 7986798631) (lf 14965997648) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 8707664936990316838954) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 1080949679992700956) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490503816) (lf 1117010363385823316) (lf 13490503816) (lf 13490503816)) (node (lf 16040943791) (lf 666607518621007880) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 8707773031077955321912) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 14630469716) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1004396185324437524) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445145505848) (lf 801717704855011340) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3154255887) (lf 9150548910053085855760) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 98961684267060) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 1062972119552196658) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 909808493958610964) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 123159127375896) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 9298276015816687157320) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044872) (lf 122609640210514) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 8707773023381373927466) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 12214255660) (lf 1319067) (lf 1319067)) (node (lf 1053962173398212746) (lf 9150666042126304673878) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140753663541484) (lf 7453286321284087955464) (lf 140753663541484) (lf 140753663541484)) (node (lf 3424597) (lf 909835981749305414) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852274697) (lf 688195) (lf 40133852274697) (lf 40133852274697)) (node (lf 16107700398) (lf 138555109113976) (lf 16107700398) (lf 16107700398)) (node (lf 66526426882133) (lf 1062930883168428052) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599027) (lf 9002902897670079692812) (lf 16980599027) (lf 16980599027))) (node (node (lf 18143082815497) (lf 12482723864) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136309) (lf 1116994970223018042) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 108858027147334) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 1098959680724205588) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 138553498501144) (lf 1269787) (lf 1269787)) (node (lf 1638532) (lf 1117010363385823308) (lf 1638532) (lf 1638532)) (node (lf 15772246187) (lf 120953259155548) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 828760194950823986) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 100067638165556) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 666607518017028104) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 9002902895471056437256) (lf 68727597867123) (lf 68727597867123)) (node (lf 3195229) (lf 9003074066341757288518) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 129749620555856) (lf 1138821)) (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540220432) (lf 1098953083654496264) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1117027414004498612) (lf 6567707499954620760076) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9597722763) (lf 927820693310210064) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 5637767212) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 990896932522786854) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 9003074034455920082956) (lf 16980599029) (lf 16980599029))) (node (node (lf 10403094675) (lf 98961147199512) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 1008926176184057920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 860261) (lf 1004423676739420234) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 909818391173873702) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875817996) (lf 7896071240443822080028) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575865442438) (lf 1008926177123582030) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554573168868) (lf 630578720528236552) (lf 138554573168868) (lf 138554573168868)) (node (lf 3506497) (lf 9003001997752602951730) (lf 3506497) (lf 3506497)))) (node (node (node (lf 172037) (lf 3449251) (lf 129749620686936) (lf 172037)) (node (lf 102816082649227) (lf 13825065036) (lf 102816082649227) (lf 102816082649227)) (node (lf 133055269986450) (lf 105012756414476) (lf 133055269986450) (lf 133055269986450)) (node (lf 9150697582724241866934) (lf 9002758782482003574796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000833945388945089052676) (lf 927820693310636048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443154611) (lf 1135043453861691436) (lf 16443154611) (lf 16443154611)) (node (lf 12839492372788973043788) (lf 93465468461098) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1056879) (lf 9002812830075578630164) (lf 1056879) (lf 1056879))) (node (node (lf 83418980732527781374738436) (lf 109956800512024) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16980123829) (lf 963880277192114248) (lf 16980123829) (lf 16980123829)) (node (lf 16577781959) (lf 12818645072) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 828755795293700138) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 1008919576698273820) (lf 270363) (lf 270363)) (node (lf 58829174300683) (lf 1117012562409111636) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 747672310303211528) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178833) (lf 101162049732664) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 89619862028304) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 16912449620) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 1004413777510744084) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 7305739392490930634764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956875) (lf 1117015862554853392) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 8043744285419708792884) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 1004411580903374904) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 945837291111841812) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 119852807913496) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047669792) (lf 1080977167783411788) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8255283307) (lf 1099000918718709842) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 1062942977796210730) (lf 3260709) (lf 3260709))) (node (node (lf 1826977) (lf 13825065004) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 1117015867520909402) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 8707664918298619166728) (lf 7852679219) (lf 7852679219)) (node (lf 3490135) (lf 945864778902536262) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143286557491204) (lf 123158725419080) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16107700368) (lf 1080962874132037676) (lf 16107700368) (lf 16107700368)) (node (lf 66526426882073) (lf 1099000914557960212) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 945832893065330700) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389081661512728588) (lf 13825064984) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953542169) (lf 963875879145537600) (lf 35737953542169) (lf 35737953542169)) (node (lf 942147) (lf 108858027212870) (lf 942147) (lf 942147)) (node (lf 17249050849) (lf 6789167522324991524902) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107389979) (lf 98966515908636) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1117012562409111628) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1098999263142862940) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 8707755013380910923826) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 12080283700) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998050958) (lf 860288693024784392) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389332) (lf 9002920909869565952008) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3342685) (lf 945866978328461386) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 129749620686928) (lf 1204359)) (node (lf 1324114369164140550) (lf 117660629778496) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 50033618231379) (lf 860278797688422412) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 666609716033650700) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476787339) (lf 7895909104260166680592) (lf 11476787339) (lf 11476787339)) (node (lf 3557187605) (lf 136347495530540) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956382669815962) (lf 1062954526560845862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 9002758786880050085908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 123157516566552) (lf 14161207443) (lf 14161207443)) (node (lf 16845856947) (lf 9150666030031676768320) (lf 16845856947) (lf 16845856947)) (node (lf 16443613413) (lf 1062960569982378058) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 91266445082662) (lf 3211529) (lf 3211529))) (node (node (lf 10537361557) (lf 900805693018800156) (lf 10537361557) (lf 10537361557)) (node (lf 57730333745223) (lf 1080987069696573518) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211023) (lf 9002641686692668473352) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 7453376419664914595896) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 1098999263142936668) (lf 10000375941)) (node (lf 1053937981793255562) (lf 16107044940) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610195) (lf 1004423672578670604) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440295481) (lf 765688907835981836) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321394720907) (lf 1008919575892967440) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443154581) (lf 1008906384169156660) (lf 16443154581) (lf 16443154581)) (node (lf 123709890977949) (lf 1004411580500721714) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 828743701202665492) (lf 974959) (lf 974959))) (node (node (lf 85771907383428) (lf 5637767192) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551351525556) (lf 1008923977697640520) (lf 138551351525556) (lf 138551351525556)) (node (lf 66528037642343) (lf 129757338239056) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522841) (lf 9002839863767970807850) (lf 3522841) (lf 3522841))) (node (node (lf 221207) (lf 963856087936303132) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 1135039055815114836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926084153425) (lf 7305676339897124077576) (lf 70926084153425) (lf 70926084153425)) (node (lf 3293521) (lf 945857083797553208) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355835527) (lf 963859940924637212) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 15034171482) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 1004418175557320724) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200461496) (lf 8117396131735627300876) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11745222795) (lf 927827290380009496) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 1008911881861595190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345474209) (lf 122607895248952) (lf 141302345474209) (lf 141302345474209)) (node (lf 1958111) (lf 1062930883168305172) (lf 1958111) (lf 1958111))) (node (node (lf 48929945329673) (lf 981902372551442456) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581241) (lf 119852807913548) (lf 1581241) (lf 1581241)) (node (lf 16040960235) (lf 6980100184) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 1062942977796276266) (lf 3211559) (lf 3211559))) (node (node (lf 1826971) (lf 16107044908) (lf 1826971) (lf 1826971)) (node (lf 51132727140365) (lf 1135043460572610680) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662547) (lf 828737103596027912) (lf 16443662547) (lf 16443662547)) (node (lf 3277145) (lf 1062958370958999622) (lf 3277145) (lf 3277145)))) (node (node (node (lf 110510650499205) (lf 15033720908) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439150206995) (lf 900825483422728236) (lf 32439150206995) (lf 32439150206995)) (node (lf 66526426767385) (lf 1004400584578973734) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846119099) (lf 1062926485121794060) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956873) (lf 1835032) (lf 9731956873) (lf 9731956873)) (node (lf 11511308769138242387992) (lf 8043708263219759530048) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1990885) (lf 122608834904134) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 765703203097755686) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 10469670940) (lf 14698127515) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 138553498501196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623630630956) (lf 134148204068959) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359031) (lf 945853783786258482) (lf 3359031) (lf 3359031))) (node (node (lf 12953329809) (lf 138550545711156) (lf 12953329809) (lf 12953329809)) (node (lf 62127843434573) (lf 74773166686216) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434676543674628493180980) (lf 74773770665992) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3228003) (lf 1098989367538155594) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90117) (lf 3260777) (lf 115454627168336) (lf 90117)) (node (lf 1400995) (lf 138550679928886) (lf 1400995) (lf 1400995)) (node (lf 62127843418185) (lf 122604674023432) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104933028069) (lf 74773770731528) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 109960827576454) (lf 15033720916) (lf 109960827576454) (lf 109960827576454)) (node (lf 100617462112403) (lf 109956263641132) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 1004413778718703654) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 76972793987084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 720655664502898824) (lf 100059182366744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1116998273120780468) (lf 123158187900992) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 111057050402890) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 7453313359374526644262) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 138548935098396) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 123159127425102) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091627) (lf 6124949611188743929864) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 1098976173398556722) (lf 3391803) (lf 3391803)))) (node (node (node (lf 729663413244969092) (lf 3195253) (lf 1062964968028831826) (lf 729663413244969092)) (node (lf 1035923583015338118) (lf 138551351017536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020455122562727954) (lf 1004411577950584844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 6272640659568023879692) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 123159664312364) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605901) (lf 1004411579963850794) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104664527069) (lf 765693307493105684) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 46730922074131) (lf 1116994970222805016) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953542837) (lf 1080973869248512072) (lf 12953542837) (lf 12953542837)) (node (lf 7986815079) (lf 122609640030288) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 1098969576328986662) (lf 3293453) (lf 3293453))) (node (node (lf 10805813397) (lf 927827290380402716) (lf 10805813397) (lf 10805813397)) (node (lf 57729796874249) (lf 981902372551442516) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194319) (lf 7453151213295266594824) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 909828285167910968) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964941) (lf 136353267253326) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672078421) (lf 1099000914021089292) (lf 64327672078421) (lf 64327672078421)) (node (lf 66527500640313) (lf 6789203536828359393292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85771571798154) (lf 123154966675472) (lf 85771571798154) (lf 85771571798154)) (node (lf 93696104730989123407757334) (lf 1008911881727377460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 1004423675128807474) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 891794097059708948) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 113255335444504) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1080987069293920328) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 990907373118521426) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 909820588586516522) (lf 3490077) (lf 3490077))) (node (node (lf 516111) (lf 8855401011470265925660) (lf 516111) (lf 516111)) (node (lf 119860593516682) (lf 1080987070233444438) (lf 119860593516682) (lf 119860593516682)) (node (lf 13577380161132188991568) (lf 765686710423339016) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3277139) (lf 1062950674377801784) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271623) (lf 12886237248) (lf 13745036271623) (lf 13745036271623)) (node (lf 16174669969) (lf 16913268860) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553951382) (lf 1004423673115541524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 891789697939456012) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 11677319192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 1117015865104990262) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 1098983324787834936) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 990873288056700948) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252196339615170568) (lf 123159932780568) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 680003) (lf 981902372551442508) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 134153237332056) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 7305739413381651562546) (lf 3457325) (lf 3457325))) (node (node (lf 1826959) (lf 11677630510) (lf 1826959) (lf 1826959)) (node (lf 44535523139655) (lf 122610311200831) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 891787498916200456) (lf 16846315699) (lf 16846315699)) (node (lf 3490139) (lf 1098987168514900038) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3195245) (lf 1098993765584617552) (lf 155659)) (node (lf 160535408902148) (lf 15033909306) (lf 160535408902148) (lf 160535408902148)) (node (lf 12396716465226540220488) (lf 122604674154504) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135043461982863588) (lf 1098953083654569992) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2885787659) (lf 131956429054064) (lf 2885787659) (lf 2885787659)) (node (lf 6863008549520194945170) (lf 1117002666804314156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439179) (lf 1004418176765280294) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050675347548) (lf 8707854071681992327180) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5570256915) (lf 117653515894808) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 1008923977160769600) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 111057050468426) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 828753597881057318) (lf 3252619) (lf 3252619))) (node (node (lf 10477894764999764770828) (lf 1008901984511967260) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 963883583378350214) (lf 1008923978100293710) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 131957302051044) (lf 7305541231908302716936) (lf 131957302051044) (lf 131957302051044)) (node (lf 3408193) (lf 97863514914866) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73733) (lf 3252619) (lf 120953259130968) (lf 73733)) (node (lf 32438747504683) (lf 15034024008) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361344659) (lf 122604942393356) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 747674509863337996) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217707533) (lf 7084360451406527102992) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740181) (lf 136354475212844) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995575837) (lf 93464864423978) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872513900345131228) (lf 801722102901522452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46732801155093) (lf 1080969471201902616) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980074677) (lf 8043708267617806041160) (lf 16980074677) (lf 16980074677)) (node (lf 6912794663) (lf 120952655151184) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 9002812842170206535722) (lf 3490065) (lf 3490065))) (node (node (lf 14832345237) (lf 927827290783072284) (lf 14832345237) (lf 14832345237)) (node (lf 1663051) (lf 1135024762163740756) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 8707529810309797806088) (lf 16040911055) (lf 16040911055)) (node (lf 3490125) (lf 945857082321141816) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810471) (lf 1835092) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308438262711230546) (lf 1004400583371014164) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775554745) (lf 801717706465624076) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301739535) (lf 9298122862643030704144) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 1008919578308886580) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1098976173398417458) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 909808495569223700) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 1117005965339246616) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 113255335444556) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860028488) (lf 1062964968028889170) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178789) (lf 93464394596394) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 12885426220) (lf 1319063) (lf 1319063)) (node (lf 51132727140427) (lf 9298239994716249522262) (lf 51132727140427) (lf 51132727140427)) (node (lf 1990771) (lf 801715505831755784) (lf 1990771) (lf 1990771)) (node (lf 3490133) (lf 909835983359918150) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 1835171) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16107552912) (lf 819754091852234796) (lf 16107552912) (lf 16107552912)) (node (lf 48934106603545) (lf 1062972117538930708) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599019) (lf 909804096448970764) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 12885426200) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 9150548933142830039098) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 122608834707526) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 1062930883168501780) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378251) (lf 1135043453861691416) (lf 1946378251) (lf 1946378251)) (node (lf 15302459524) (lf 1135024762163740748) (lf 15302459524) (lf 15302459524)) (node (lf 9224444023324234301610) (lf 122610311299164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522863) (lf 8707691962986127622194) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 105565196386356) (lf 4362346525) (lf 4362346525)) (node (lf 131405532684431) (lf 1004384089891045384) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 909801896888844296) (lf 68727597867093) (lf 68727597867093)) (node (lf 3244381) (lf 111056580640842) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 134148203937872) (lf 1204357)) (node (lf 56628540137479) (lf 12885524544) (lf 56628540137479) (lf 56628540137479)) (node (lf 12396716465226540187664) (lf 1099000913752653832) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1135041812513980596) (lf 6789068428839538032652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403029131) (lf 963849490866044944) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 117653516156972) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 1004423674323501094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 6789149498030877360148) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013707411) (lf 123157382332440) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 9150566950839874437184) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852630117) (lf 111063493050442) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 945847186716491814) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 1008911880116764700) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1646665) (lf 8855419053356566134862) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8117197971152999383048) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 1062947375842918450) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 134148204068952) (lf 9463472261)) (node (lf 129204361715851) (lf 688204) (lf 129204361715851) (lf 129204361715851)) (node (lf 133055538421906) (lf 76972190007308) (lf 133055538421906) (lf 133055538421906)) (node (lf 2039929) (lf 6789167508031340363788) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017446539126980612) (lf 123154966609936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573461) (lf 6715425586424339398702) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839352759550854397980) (lf 122606955855914) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1056863) (lf 7305739396888977145876) (lf 1056863) (lf 1056863))) (node (node (lf 83418980840614172431630340) (lf 123158724673560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16980123805) (lf 981894675970031688) (lf 16980123805) (lf 16980123805)) (node (lf 16577781927) (lf 6980100176) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 828755795830571050) (lf 3408153) (lf 3408153))) (node (node (lf 270359) (lf 8855364982673246896156) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 131956428636244) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974385) (lf 747672311913824264) (lf 1974385) (lf 1974385)) (node (lf 3211601) (lf 1062950674377605176) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208302727) (lf 123156242235408) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 119861129461846) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 81370236452884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 7453313345080875483148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956871) (lf 1135030261064368144) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 1008923976355463220) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 1004413779926663224) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 81369766690836) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 15033073688) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253865320504) (lf 1117005965339246668) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315742795) (lf 120959097602136) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 1098971775352045610) (lf 3309861) (lf 3309861))) (node (node (lf 1269911) (lf 688172) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 1135030266030424154) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 9002812823478508863496) (lf 7718199347) (lf 7718199347)) (node (lf 3178841) (lf 108857557385286) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205143287027277830) (lf 1135017068199903304) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 864791188308672556) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 860280998456541222) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315707) (lf 76971720179724) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512712200) (lf 688152) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524816023605) (lf 123158187835456) (lf 66524816023605) (lf 66524816023605)) (node (lf 13060808272824844976194) (lf 122608834773062) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050817) (lf 7305676356389798494246) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361555) (lf 105563585773596) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 1135026961187029068) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722466349) (lf 1099000919389798492) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309875) (lf 9002902918560800620594) (lf 3309875) (lf 3309875))) (node (node (lf 10805813393) (lf 15033860148) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998018190) (lf 1004411577682149384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676557187077582389300) (lf 945830694042075144) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3318163) (lf 990902974870650954) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 134148204068944) (lf 1335431)) (node (lf 100617059360903) (lf 119859653066816) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227757764691) (lf 1004393985764278284) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 666609716570521612) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 9664036880) (lf 11476885643) (lf 11476885643)) (node (lf 7852171315) (lf 138546787221548) (lf 7852171315) (lf 7852171315)) (node (lf 1810525) (lf 1062940778773078054) (lf 1810525) (lf 1810525)) (node (lf 17249050869) (lf 6789167512429386874900) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013756563) (lf 1080963973643681816) (lf 12013756563) (lf 12013756563)) (node (lf 12550758555) (lf 927851479636213832) (lf 12550758555) (lf 12550758555)) (node (lf 1941733) (lf 1062972121162809418) (lf 1941733) (lf 1941733)) (node (lf 3293449) (lf 1062940778772955174) (lf 3293449) (lf 3293449))) (node (node (lf 10537361549) (lf 8043681221830785957916) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964745) (lf 1117015866715603022) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584210991) (lf 6124985639985762959368) (lf 7584210991) (lf 7584210991)) (node (lf 3227975) (lf 891813886658396216) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155205) (lf 3375485) (lf 1099008059235991656) (lf 1155205)) (node (lf 1053944578863022218) (lf 16643981388) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972369429) (lf 76972794044428) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621122649) (lf 765688908372852748) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 86321394720901) (lf 9150512881256066826256) (lf 86321394720901) (lf 86321394720901)) (node (lf 1098979476296319124) (lf 8855256909476329340980) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766813) (lf 909824987639660594) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 828743702276407316) (lf 974943) (lf 974943))) (node (node (lf 98966516703378) (lf 117653516156952) (lf 98966516703378) (lf 98966516703378)) (node (lf 138551351525532) (lf 9298122893429356281928) (lf 138551351525532) (lf 138551351525532)) (node (lf 62129454243913) (lf 134148203995216) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375389) (lf 7453376411968333201450) (lf 3375389) (lf 3375389))) (node (node (lf 221199) (lf 123155771981852) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 1135043453861691476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 7453250292487068925960) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342673) (lf 990893079266000952) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208417415) (lf 123156242333724) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 131956025983066) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164759) (lf 105013293285396) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 828739304229896204) (lf 2056315) (lf 2056315))) (node (node (lf 13892706443) (lf 963856087935844376) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 8855301946572114755638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668572) (lf 105015709335608) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958079) (lf 1098959680724140052) (lf 1958079) (lf 1958079))) (node (node (lf 48932092846101) (lf 123159664312344) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581217) (lf 15033073740) (lf 1581217) (lf 1581217)) (node (lf 16846266603) (lf 14966128728) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 8707854088174666743850) (lf 3326247) (lf 3326247))) (node (node (lf 1237135) (lf 16643981356) (lf 1237135) (lf 1237135)) (node (lf 59928820162573) (lf 9298276037806919712880) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 828737104132898824) (lf 16443662515) (lf 16443662515)) (node (lf 3293529) (lf 1098987168514834502) (lf 3293529) (lf 3293529)))) (node (node (node (lf 79174032212100) (lf 131948912148547) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878454323) (lf 105558217064492) (lf 63225878454323) (lf 63225878454323)) (node (lf 12691900403601495457864) (lf 860288695038050342) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9298289549712696230074) (lf 1098955282677628940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88520417976457) (lf 16107044888) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614297269) (lf 1008919579114192960) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 1062958370959122502) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 8707628905994274553894) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627475) (lf 119857237147676) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 1117024657037197388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016382146554406048989228) (lf 134155384815720) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424567) (lf 97862441107506) (lf 3424567) (lf 3424567))) (node (node (lf 15100813457) (lf 105565330604086) (lf 15100813457) (lf 15100813457)) (node (lf 44535523155985) (lf 122604673957896) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434676557187076642734132) (lf 1062924286098538504) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3260771) (lf 990902975675990090) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 990907372917112912) (lf 548869)) (node (lf 1466531) (lf 105565599039546) (lf 1466531) (lf 1466531)) (node (lf 44535388905489) (lf 990866691188293640) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104933028021) (lf 1062924286098604040) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 109960827576452) (lf 123159664943190) (lf 109960827576452) (lf 109960827576452)) (node (lf 133602945179827) (lf 927851479636181036) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278219) (lf 105014501179430) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619436) (lf 1062926485121859596) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1204243) (lf 109955994976280) (lf 1204243) (lf 1204243)) (node (lf 136351858475188) (lf 1080969471202066496) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 122609103142986) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 828753596270444582) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 810733698323677212) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1080977167783460942) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091621) (lf 6272523563778688778248) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506491) (lf 945853784188928050) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3277173) (lf 1098993765584666706) (lf 1089541)) (node (lf 1035927981061849222) (lf 13422395464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222074355730) (lf 909804096918732812) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 6789149493632830849036) (lf 16712130743) (lf 16712130743))) (node (node (lf 42333143932939) (lf 15033565200) (lf 42333143932939) (lf 42333143932939)) (node (lf 7852171285) (lf 1117010363385823276) (lf 7852171285) (lf 7852171285)) (node (lf 51133398229021) (lf 909832139498405930) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980549869) (lf 8707628896098669903892) (lf 16980549869) (lf 16980549869))) (node (node (lf 46732801122323) (lf 105558217064472) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953542813) (lf 1117002666804346952) (lf 12953542813) (lf 12953542813)) (node (lf 7047274567) (lf 12818514000) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 9003074048749571244070) (lf 3326221) (lf 3326221))) (node (node (lf 10805813389) (lf 963856087936237596) (lf 10805813389) (lf 10805813389)) (node (lf 57730333745161) (lf 123159664312404) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194287) (lf 666607517010395144) (lf 16175194287) (lf 16175194287)) (node (lf 3195211) (lf 909828285704781880) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 138552290541646) (lf 7315234829) (lf 7315234829)) (node (lf 51133264076821) (lf 860278798225293332) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950943288) (lf 7305712370893166362636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85771370446980) (lf 8043744265628499492880) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107957927) (lf 8855301945472603127860) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553297944732) (lf 122607492726834) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 8707754996888236507156) (lf 2105583) (lf 2105583))) (node (node (lf 3691192343) (lf 963883575726948376) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 1117015866312949832) (lf 516143) (lf 516143)) (node (lf 13282160193960349040712) (lf 1004423677276291154) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522845) (lf 909820589123387434) (lf 3522845) (lf 3522845))) (node (node (lf 778255) (lf 9150548916650155622428) (lf 778255) (lf 778255)) (node (lf 128656686538890) (lf 1117015867252473942) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175194349) (lf 8707628889501600137224) (lf 16175194349) (lf 16175194349)) (node (lf 3293523) (lf 1098979471933636664) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40133315338247) (lf 13423108168) (lf 40133315338247) (lf 40133315338247)) (node (lf 16174817425) (lf 136355548954736) (lf 16174817425) (lf 16174817425)) (node (lf 1108007568553853078) (lf 81370840555540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255266907) (lf 891789699013197836) (lf 8255266907) (lf 8255266907))) (node (node (lf 1187857) (lf 12080021528) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 1008911882130030650) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 1098979471933562936) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 81370840498196) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210760) (lf 131956428636184) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 15369576581) (lf 123159664312396) (lf 15369576581) (lf 15369576581)) (node (lf 16846250187) (lf 134148203995224) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 828760193340211250) (lf 3359023) (lf 3359023))) (node (node (lf 8191210140627507527822) (lf 15033810990) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 630578720997998600) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 891787499989942280) (lf 16309182643) (lf 16309182643)) (node (lf 3539291) (lf 1062958370959196230) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 9518817189505810874372) (lf 3244397) (lf 120952453791824) (lf 9518817189505810874372)) (node (lf 160535408967684) (lf 131953878499386) (lf 160535408967684) (lf 160535408967684)) (node (lf 12396576851988690042896) (lf 1062924286098661384) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9298276040563618513076) (lf 9003074032256896827400) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5033271307) (lf 136354475565176) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 1135017065582231596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139091) (lf 105014501244966) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498824900700) (lf 1062926485121990668) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5570453523) (lf 15032746008) (lf 5570453523) (lf 5570453523)) (node (lf 11584834533905444192282) (lf 8855401031261475225664) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315726437) (lf 122609103208522) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 8707691956389057855526) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 7896017197248293535772) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035941177416278150) (lf 9150548944137946316878) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 138554573168874) (lf 7453115184498247565320) (lf 138554573168874) (lf 138554573168874)) (node (lf 3440961) (lf 1062947375842787378) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1062970465587003480) (lf 1409392645)) (node (lf 10994736874783114616842) (lf 136352864600136) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 133055538446547) (lf 945832893937762316) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577781943) (lf 747674510937079820) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217805837) (lf 1008905282241593360) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025331) (lf 138553498501164) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718556701) (lf 122606955724842) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 801722104512135188) (lf 1056891) (lf 1056891))) (node (node (lf 46732801187861) (lf 1116998268757737496) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980074653) (lf 9150512912042392404040) (lf 16980074653) (lf 16980074653)) (node (lf 16040911047) (lf 122610311200848) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 7305739408983605051434) (lf 3277077) (lf 3277077))) (node (node (lf 14832345229) (lf 7896134290838605381660) (lf 14832345229) (lf 14832345229)) (node (lf 50033081294923) (lf 123159932780628) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 9002677715489687502856) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 101160975990840) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 16107044948) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544200349672429731860) (lf 1004411578487455764) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 141303956283577) (lf 8707664920497642422284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154239495) (lf 1008926172962832400) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669479) (lf 123157382594612) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1098983324385181746) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 8707773011286746021908) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 1135020364117164056) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 981897974504865868) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 1062972121699680338) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 990885382684540970) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 13422362668) (lf 1319055) (lf 1319055)) (node (lf 59928820162635) (lf 9298276023513268551766) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986913395) (lf 7748434226463977652232) (lf 7986913395) (lf 7986913395)) (node (lf 3408215) (lf 8707773038774536716358) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760533807327459983364) (lf 16644333688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131954281660560) (lf 98961684070444) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526426882121) (lf 1098983322371915796) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599003) (lf 909804097522712588) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 13422362648) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 9150566947541339553850) (lf 66524816023607) (lf 66524816023607)) (node (lf 843843) (lf 1004418178912763974) (lf 843843) (lf 843843)) (node (lf 17249050873) (lf 1098959680724336660) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959660571) (lf 10469343260) (lf 3959660571) (lf 3959660571)) (node (lf 15302459524) (lf 123159932780620) (lf 15302459524) (lf 15302459524)) (node (lf 1941613) (lf 1062970465587028060) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 9002839868166017318962) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 109963242962996) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998051014) (lf 860278797419986952) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 909801898499457032) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277149) (lf 111057654382666) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 120953259130960) (lf 1335429)) (node (lf 1324114369164197927) (lf 113262583201856) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12396716465226405969936) (lf 666609717040283660) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1135043461982748852) (lf 7305577262904345001996) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11476770955) (lf 123154966183952) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 15033008172) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 105014501376038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 747678907372978196) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161191059) (lf 1080962874132037656) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 1080987068757049408) (lf 12550824107) (lf 12550824107)) (node (lf 893029) (lf 111057654505546) (lf 893029) (lf 893029)) (node (lf 3350935) (lf 91265371340838) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 900805692481929244) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57729796874311) (lf 9150566958536455831630) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584211051) (lf 630578721601978376) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 1098976173398753330) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 1099008059235991640) (lf 10000343173)) (node (lf 837765199679471754) (lf 14362001484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089990970954113170) (lf 122604942458892) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528440393833) (lf 7305676342096147333132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 81000834017453136196747268) (lf 927820693713305616) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622741) (lf 1008911881324724270) (lf 12416622741) (lf 12416622741)) (node (lf 12839492372788972978204) (lf 1062942977796333610) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007727) (lf 7453313349478921994260) (lf 1007727) (lf 1007727))) (node (node (lf 83418980840616371454885892) (lf 1135017065582231576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980025501) (lf 123158724771912) (lf 16980025501) (lf 16980025501)) (node (lf 15503777959) (lf 14966128720) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 828755796904312874) (lf 3424537) (lf 3424537))) (node (node (lf 270351) (lf 9150512887853136592924) (lf 270351) (lf 270351)) (node (lf 99739700883462732043010058) (lf 136354475212884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 70926084186217) (lf 8707610875103090622472) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244369) (lf 1098979471933440056) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 1335320) (lf 13355786375) (lf 13355786375)) (node (lf 16040452267) (lf 15034138710) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 122605479264276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905708437688) (lf 828739302619283468) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11745239183) (lf 10469212184) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418967) (lf 1080987067951743028) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 101161445752888) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 990873288056635412) (lf 2023647) (lf 2023647))) (node (node (lf 963870385950048390) (lf 136347495596056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 1135020364117164108) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 120952655151192) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 990885382684606506) (lf 3326245) (lf 3326245))) (node (node (lf 1269903) (lf 14362001452) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 1117024664016584816) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 7305739390291907379208) (lf 16577896691) (lf 16577896691)) (node (lf 3211609) (lf 990900775847329862) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740205143287027277828) (lf 113260637044812) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 32439284441139) (lf 123157516566572) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972287513) (lf 1004396186532397094) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250203) (lf 990868890010124300) (lf 16846250203) (lf 16846250203))) (node (node (lf 79724190736521) (lf 14362001432) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279119897) (lf 1116998268757835840) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892581) (lf 1004423676470984774) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 7453250308979743342630) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 109961632350236) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 131956428636236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792233005) (lf 129749620686943) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326259) (lf 909824986633027634) (lf 3326259) (lf 3326259))) (node (node (lf 12953329821) (lf 131953475846196) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 909801897895477256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582258228) (lf 74772696924168) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3514795) (lf 111057654448202) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1099008059235991632) (lf 1204363)) (node (lf 127005875364007) (lf 15033958464) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 801717705861644300) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 666609717644263436) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 105562780467216) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 123159127375916) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398294605) (lf 1062972118746890278) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224653533) (lf 7453250299084138692628) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161240211) (lf 1116992771199516696) (lf 14161240211) (lf 14161240211)) (node (lf 16845856939) (lf 109956800544840) (lf 16845856939) (lf 16845856939)) (node (lf 2007269) (lf 1098989367538212938) (lf 2007269) (lf 2007269)) (node (lf 3326217) (lf 1098969576328790054) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 1008916278163341340) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 9150666037728258162766) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 6272559592575707807752) (lf 7449731119) (lf 7449731119)) (node (lf 3260743) (lf 891813887195267128) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 8633913991695749628042) (lf 16912449612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 122604942589964) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077785) (lf 8117333081340843999244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 702640716170477700) (lf 9298086833846011674640) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 7379562419573154644020) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 97862910869554) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 8707691946493453205524) (lf 909407) (lf 909407))) (node (node (lf 98966046916740) (lf 119852807847960) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551351476380) (lf 1008926176720928840) (lf 138551351476380) (lf 138551351476380)) (node (lf 66528037642341) (lf 134155384815696) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 891806190077001770) (lf 3391773) (lf 3391773))) (node (node (lf 778267) (lf 1080949679992766492) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 1008926177660452950) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488510992464) (lf 765686708812726280) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3162451) (lf 101162049798200) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355901063) (lf 1335340) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 136354072559706) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 81370236518420) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 8707691942095406694412) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745222791) (lf 123155771523096) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095008) (lf 122607895380024) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445859000902036996286) (lf 945837291514511380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846089) (lf 1080981565829988376) (lf 48932092846089) (lf 48932092846089)) (node (lf 2105537) (lf 131948912214092) (lf 2105537) (lf 2105537)) (node (lf 15906726091) (lf 129755190755416) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 1062942977796407338) (lf 3162411) (lf 3162411))) (node (node (lf 1564823) (lf 16912449580) (lf 1564823) (lf 1564823)) (node (lf 59929625468941) (lf 105015306608690) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 828737105206640648) (lf 16577880275) (lf 16577880275)) (node (lf 3342681) (lf 945864780378947654) (lf 3342681) (lf 3342681)))) (node (node (node (lf 900799099506311300) (lf 138546787221571) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920813158069854226) (lf 123158187737132) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12691760790363645214744) (lf 1004403883113906214) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072701) (lf 945832893468000268) (lf 2072701) (lf 2072701))) (node (node (lf 9731940489) (lf 16643981336) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 9150512907644345892928) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 1062972120894373958) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 801731998506172454) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 15033663516) (lf 14698111123) (lf 14698111123)) (node (lf 118211393167559) (lf 1135039055815114828) (lf 118211393167559) (lf 118211393167559)) (node (lf 110016824881924623630434348) (lf 1099008059235991647) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3506487) (lf 990889780731052082) (lf 3506487) (lf 3506487))) (node (node (lf 15101075617) (lf 109963377180726) (lf 15101075617) (lf 15101075617)) (node (lf 62127843434569) (lf 1004418174752014344) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104933028083) (lf 1098953083654373384) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342691) (lf 1062960569982451786) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 115455700910160) (lf 90119)) (node (lf 160532187676676) (lf 109963645616186) (lf 160532187676676) (lf 160532187676676)) (node (lf 62127843418129) (lf 1004423672310235144) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641205941) (lf 8707854069482969071624) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1138699) (lf 1135024764781297750) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 123158724673580) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 122606687223846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 1098955282677694476) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3422724115) (lf 5100634136) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 1116998268757901376) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 7748461264554416341030) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 85767544471580) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 1117005965339295822) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 6567671468958578475016) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 945853785262669874) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3309941) (lf 9003002015344788996178) (lf 872488965)) (node (lf 8486322024707295297670) (lf 13422461000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 1004413776973873164) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 7305658327697637818380) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957921293) (lf 136349106503696) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716797751741530132) (lf 1117012562409111596) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605853) (lf 93464864358442) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549853) (lf 9002776801278559600660) (lf 16980549853) (lf 16980549853))) (node (node (lf 29139004497941) (lf 105558753935384) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980123835) (lf 1135017065582264392) (lf 16980123835) (lf 16980123835)) (node (lf 7047274535) (lf 6376063056) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 7453286339975785627690) (lf 3375377) (lf 3375377))) (node (node (lf 10537312397) (lf 123155771916316) (lf 10537312397) (lf 10537312397)) (node (lf 13490512009) (lf 1080981565829988436) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 8117233999950018412552) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 909828286778523704) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 1351139264859291660) (lf 14362001492) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 64327403610133) (lf 1004393986301149204) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 7453286323483111211020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85771571798148) (lf 1008923973939544080) (lf 85771571798148) (lf 85771571798148)) (node (lf 101717107957911) (lf 1008916279773954100) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553499295900) (lf 1062947375842844722) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105567) (lf 9002902902068126203924) (lf 2105567) (lf 2105567))) (node (node (lf 5838675991) (lf 981897974504865816) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 9298239987019668127816) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004680) (lf 115455701016658) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408159) (lf 909820590197129258) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614215221262) (lf 12080021548) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128657491845258) (lf 1135030265761988694) (lf 128657491845258) (lf 128657491845258)) (node (lf 17248952557) (lf 9002776794681489833992) (lf 17248952557) (lf 17248952557)) (node (lf 3342675) (lf 9003074058645175894072) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852209159) (lf 1335372) (lf 40133852209159) (lf 40133852209159)) (node (lf 12886327440) (lf 138554572243056) (lf 12886327440) (lf 12886327440)) (node (lf 9076798001593970114710) (lf 122605479460884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 8707754992490189996044) (lf 8255135803) (lf 8255135803))) (node (node (lf 9346855575561) (lf 12214255640) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813337) (lf 1008919578711539770) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 1004413780866187334) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 1062930883168370708) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107194376) (lf 136354475212824) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1867976) (lf 1080981565829988428) (lf 1867976) (lf 1867976)) (node (lf 16846250155) (lf 134155384815704) (lf 16846250155) (lf 16846250155)) (node (lf 3408175) (lf 828760193877082162) (lf 3408175) (lf 3408175))) (node (node (lf 2214830105) (lf 131953073193006) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717255) (lf 1004379691844468744) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157)) (node (lf 3178845) (lf 1098987168515031110) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 6980042832) (lf 1106053)) (node (lf 1315106070263595012) (lf 136351925076026) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 101553901283135817486237712) (lf 1062972116733624328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1135043461982863540) (lf 6272559594774731063308) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5033517067) (lf 9663873040) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 113254932774956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439131) (lf 122606687289382) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 1098955282677825548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10134659219) (lf 136347495268376) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 9150548936441364922432) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852597349) (lf 990902975072010314) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 8707755006783841157158) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875818004) (lf 8855247889082935050268) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035945575462789254) (lf 9298122896727891165262) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 138554371817700) (lf 630578719991365640) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473729) (lf 1098976173398622258) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106501) (lf 3424633) (lf 1098999263142838360) (lf 106501)) (node (lf 10994736881380184383498) (lf 138551887888456) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 119861130453138) (lf 1004418175020449804) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577650871) (lf 8707610877302113878028) (lf 16577650871) (lf 16577650871))) (node (node (lf 80999653353768227677749252) (lf 1008916277358034960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170901) (lf 1117024657037197356) (lf 12148170901) (lf 12148170901)) (node (lf 68725718491165) (lf 1004423674591936554) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056887) (lf 8707664924895688933396) (lf 1056887) (lf 1056887))) (node (node (lf 83417800140907063963435012) (lf 927851479636181016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953493661) (lf 9298086864632337252424) (lf 12953493661) (lf 12953493661)) (node (lf 16040911015) (lf 6979977279) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 7453313361573549899818) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 8043708243428550230044) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829174317131) (lf 1080983764853276756) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040714415) (lf 6789149491433807593480) (lf 16040714415) (lf 16040714415)) (node (lf 3490127) (lf 990893079265935416) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 16643981396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 909808494965243924) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 9002812825677532119052) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5301985295) (lf 1080987065535823888) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669463) (lf 1080962874132299828) (lf 135802102669463) (lf 135802102669463)) (node (lf 778319) (lf 1098976173398679602) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 9002920916466635718676) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 117653516222488) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 123159127375948) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 1098993765584724050) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 93465468338218) (lf 3227941) (lf 3227941))) (node (node (lf 1564833) (lf 622636) (lf 1564833) (lf 1564833)) (node (lf 44535388921869) (lf 1080987070501879898) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679251) (lf 8117369107938839773192) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 9002920943954426413126) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 5100822572) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 123157382332460) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106505241) (lf 1098959680724262932) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980598971) (lf 9002920912068589207564) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389073414974177288) (lf 622616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136281) (lf 900825484228100160) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 108864469663814) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 9003074038853966594068) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 95667980976156) (lf 6107144219) (lf 6107144219)) (node (lf 1867908) (lf 1080983764853276748) (lf 1867908) (lf 1867908)) (node (lf 68727060930637) (lf 1062972122370768988) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195187) (lf 891810588123512882) (lf 3195187) (lf 3195187))) (node (node (lf 4362346521) (lf 12080218164) (lf 4362346521) (lf 4362346521)) (node (lf 999912930287337614) (lf 1004393985495842824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329169461) (lf 8707773004689676255240) (lf 68727329169461) (lf 68727329169461)) (node (lf 3293533) (lf 1098989367538090058) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1098999263142838352) (lf 1138823)) (node (lf 1324114368627269638) (lf 12885590080) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1728595) (lf 1004384090159480844) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (node (lf 3825639475) (lf 131948912148524) (lf 3825639475) (lf 3825639475)) (node (lf 9224371956933029609626) (lf 91266445205542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 8707610881700160389140) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013723795) (lf 864791188308672536) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 1117015865776078912) (lf 12550824091) (lf 12550824091)) (node (lf 958565) (lf 122609103339594) (lf 958565) (lf 958565)) (node (lf 3178761) (lf 990883183661285414) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 7600959364060951412764) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 9298140911126400680014) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211047) (lf 8707493781512778776584) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 9003074055346641010738) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122437) (lf 3187075) (lf 1062970465587101788) (lf 1122437)) (node (lf 1053944579064422562) (lf 1835084) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076883) (lf 990868890211549196) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528440393817) (lf 7453250294686092181516) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 81000834017453136398098436) (lf 8043708236831480463376) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16443187381) (lf 6863008549512073887796) (lf 16443187381) (lf 16443187381)) (node (lf 139103322218715) (lf 1098971775352168490) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 828743700665794580) (lf 1007711) (lf 1007711))) (node (node (lf 810733704834072708) (lf 113254932774936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565599989916) (lf 1135017065582329928) (lf 105565599989916) (lf 105565599989916)) (node (lf 1108016365720617126) (lf 129749620613200) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490073) (lf 8707691958588081111082) (lf 3490073) (lf 3490073))) (node (node (lf 778273) (lf 9298086840443081441308) (lf 778273) (lf 778273)) (node (lf 99740291179273090748661770) (lf 1117024657037197396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722695761) (lf 6789167505832317108232) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260753) (lf 945857082723811384) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208351879) (lf 15033720856) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 136353804124246) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 945837291984273428) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200477880) (lf 828739303156154380) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892722831) (lf 900805692213133336) (lf 13892722831) (lf 13892722831)) (node (lf 135801968320663) (lf 864791189114060854) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 105015709204536) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 81370840432660) (lf 2023615) (lf 2023615))) (node (node (lf 31337759285257) (lf 138546787287064) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865320480) (lf 117653516222540) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7181262891) (lf 122610311200856) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 93465468403754) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 1835052) (lf 1564827) (lf 1564827)) (node (lf 59929625501773) (lf 1135039062526099568) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846332147) (lf 7453313342881852227592) (lf 16846332147) (lf 16846332147)) (node (lf 3227993) (lf 108858631127110) (lf 3227993) (lf 3227993)))) (node (node (node (lf 110510650499207) (lf 10939433036) (lf 110510650499207) (lf 110510650499207)) (node (lf 30240126951443) (lf 1116992771199516716) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526426865689) (lf 860285396503117862) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250171) (lf 76972793921548) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 14630469656) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023577) (lf 927847081992372288) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 108858631249990) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 765703202024013862) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 10469605404) (lf 12550643867) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 136354475212876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016824881924623630630988) (lf 129757338239080) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522869) (lf 9002920932959310135346) (lf 3522869) (lf 3522869))) (node (node (lf 15100813469) (lf 136351522422836) (lf 15100813469) (lf 15100813469)) (node (lf 44535523156041) (lf 1004413776705437704) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434528969722038816768052) (lf 990866690986868744) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3162467) (lf 1062960569982320714) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 990907372917162066) (lf 1335435)) (node (lf 819750800901554310) (lf 131954281152576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102157552558725185994768402) (lf 860288693293219852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 8707529812508821061644) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 109960827043856) (lf 13624500363) (lf 13624500363)) (node (lf 3825639445) (lf 117653516222508) (lf 3825639445) (lf 3825639445)) (node (lf 68725718605909) (lf 1098983323579875366) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050861) (lf 765693305882492948) (lf 17249050861) (lf 17249050861))) (node (node (lf 14161436819) (lf 102260219002904) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 981894675969966152) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 1099000918181838922) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 1062940778773020710) (lf 3178765) (lf 3178765))) (node (node (lf 14832345243) (lf 8855337961075482624028) (lf 14832345243) (lf 14832345243)) (node (lf 57730333810761) (lf 9298239990318203011150) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194347) (lf 6567707497755597504520) (lf 16175194347) (lf 16175194347)) (node (lf 3293511) (lf 891813888269008952) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 3020251149) (lf 13825114190) (lf 3020251149) (lf 3020251149)) (node (lf 51132995624981) (lf 1062926485121916940) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 765688909446594572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702640716170477700) (lf 963849490866536464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772796967) (lf 864790089602433076) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295962) (lf 105015306551346) (lf 138553499295962) (lf 138553499295962)) (node (lf 115457138689183988937637950) (lf 9002839851673342902292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 810733704834072708) (lf 15033008152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532543) (lf 9150566955237920948296) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 115455096979538) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 891806191687614506) (lf 3440925) (lf 3440925))) (node (node (lf 188431) (lf 8043744272225569259548) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 9150566962934502342742) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242064) (lf 765686709349597192) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3195219) (lf 1062950674377670712) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13356032135) (lf 548908) (lf 13356032135) (lf 13356032135)) (node (lf 12953444497) (lf 16107962480) (lf 12953444497) (lf 12953444497)) (node (lf 1108007568553951430) (lf 122605479329812) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615723) (lf 9002839847275296391180) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892706439) (lf 1116978477548142616) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 8043708257722201391158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 1062950674377728056) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 8117513229723985657876) (lf 2105473) (lf 2105473))) (node (node (lf 84628054144109948558278664) (lf 1117010363385823256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 581699) (lf 136347495596108) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 129749620613208) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 1098971775352242218) (lf 3326251) (lf 3326251))) (node (node (lf 1826967) (lf 98967723868206) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601153036) (lf 105015709261880) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 108858631192646) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 1117005968225271886) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920815357093109778) (lf 1080969471201902636) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12691900403601495457816) (lf 1004411579695415334) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 68727732084845) (lf 945832894541742092) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805715085) (lf 16912449560) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184565) (lf 9298086860234290741312) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 1098987168514957382) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 9002812839971183280166) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550627467) (lf 131951865233436) (lf 12550627467) (lf 12550627467)) (node (lf 127007486189767) (lf 963883575726997582) (lf 127007486189767) (lf 127007486189767)) (node (lf 110016824868412175078228012) (lf 1099008066416705644) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3211577) (lf 97863514849330) (lf 3211577) (lf 3211577))) (node (node (lf 1008911880453062800) (lf 15033876534) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535523123217) (lf 105012487979016) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641320629) (lf 945830695518486536) (lf 136905641320629) (lf 136905641320629)) (node (lf 3178857) (lf 1098989367538286666) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p29917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec105874f0e162034390874b0e061e8c3838fa50aa60d8428e8fc109f613dc8418e57011a0f5438680b5077215fc7dd818510fb120c33e84c490f713ec27b8241213a420479946598072069c09b46558cb21b0c32a4801835a0312383d0590a3a3f0427b870706c63edc28d8fbf078e122c2488fbb1f5a1a0c1eb85b710fa21ec38ac6ef0d551c1e82c80f51bb614747e0850b09ee146c7df83c5215e395c01d88010eaa1c543e387071f59200610682a5018a069c75c47078b6e03d46ed83a309ee41641e283e1078e120c28e8fc10a1613ec3a687070f6620042a284eb0a4a149c7ce8f0900be008c08290c307ae3eec2458fb70846110475c81a90189430e20790bd81ca0302857c3e1048a082c3a687070f663eb4853c3a307b6429a855d0b10e9d429e075909b8b6e103a82cc0f51bb6025c72b8027013e3ccc11f80870a16146c7df820b0e9e1c2c39084f11f591f0e27c90a28e1b1a0c1ee857e89e3009c1ed80eb016503d628e8fc109f613e427a8cd701ea005c00e80870e1a13ac27785cf0ba23edc7b3851b1f7e42742788fa5013e025c7998e57005e429c3a587030eae1d7411787c306163c2414982bd043201347ce83a7071e116422b82de89e303d428d8fbf213a14747e0870d0b9e3edc27884ef010e007428584f908663eb424183cd0b6e0ee482c857a8e1b1c3428d8fbe8e1b03d4285909d0e1a0d842a9909b074e3eb47ce83cd0b6e14942bd909f89e6202441b87f6a137154c84d83cd1f591c3607a909d1f4a025c72b802f0e1a3c243e1875d0e061d2c85347c381ea3e9404f8f330aaa4274043801709f613d4116824904451c3607a80971cae00bc04f8f330aaa4274008850b0a4e082c3a587030fee13cc1af90bc81eb14747e0850b09f613dc85590af0a3600dc7df802301ea3ae401890bf213e3c2429390a90e961d44381870d0fee1f0c860c3610aa613ca84fc51d1f8242ac27d8037004642fc84f47c38f863e9285fc5cf0ba23edc08f8f66a1731a0c22485f8a13f03d475c80310a3a3f0485590af0a1608343a587030fee1d4438680370a363efc84f8f330aaa42e47d2836109e6149485e50b98a1613dc3e1c7c3078d427e85584fb09ea427a07ad0ab09f614747e090af006e008c082851b1f7e142c27b81131ece174407a874b0e061db413f830b21723ccc11e90bf04a23c2285fc4f70a3a3f0485590af09f600dc01181131ece04142e8850b0a363efc07a874b0e061db413f830b21723ccc11e82490eae149c10b804d217b3e7485dc3a706d142e628e8fc1215613ec85780370046044c7b385d1020a142c28d8fbf01ea1d2c381876d04fa0af408a8fb70fee0d8c27a855509e6149c1128f0881eb335c66c90b701ea395a85bc02f048a083a85ac5530af542be27d82a505363ae47b380350226008a856c033215903ee2aa82430af503d607d81a7021e03d405e50aba15600bc8578e56a16702f40cb81a103c942c6415880ca15742ac85450af80a2013c0078cd719b242ba07dc1a501f602f2857c0fd017a06940cd81e4a15314747e0850b09f613dc28d8fbf04160834120829b21523cca855c019007e01547ce851b1f7e1d2c38187f70eba1d5c0298f090a4a0d7c007851d1f82142c27d84f904320af48558f330aaa090427985d11ece0a4c185822f0116395c856c0fd018142ae02a8f9d0a4a014c784874b0e061d5c01f8217049213ec27b8238a15308ec18a8f66a1231d4c10547c38f8611242208fbb09163eda3e1c7c3104a42442fc86831f75429e285820aa14b18bc0a982dca147122c21950a18b6e3eb284fc2510445426e28d8fbf213a3ef428584f5010e0d847d685b7213615ec82c83b6a13b09041228f33012a395a84dc01707c20f8c1c68f9ca13313e41b750978882042409a50958a2e0a9410750938c5e054c23150918906122c7db83630b9e0424211508f8ea21cb640a872ca11b00ec1b5508b8e6e1fd441947798ef2212441641418cda125209dc141002604ea042c0950179020e042800f0105160626884e080070f34001457d8b0213942be5089821e04da843c569013e0f12388c50f0e321c6c3838711104620142fb84eb0a8d42162748544a1070254840c2510471044609b801d021e03fc05e410f8222043c0f2507f8eda20dc4105071a0e21d5a82ec5af07e1001602e802280070014001905ca0fb174413e507b89ae0fc23adc7150eb51e7e3f9879ea0f31afc2e088471092205a83bc8370f451e5e3818796a0eb00042938216a0e71e5c838c8370ffd41be41b875ca0db1e643d2506b86b20c22834c70d0f85419e002800120cb14941bc50638a8e41863838800a0bf151c27585f08f331c1c3cc505d8aa60eda3acc75910721dba82dc57f20b31e8c41b8808a0af1b8c2e0505590721d62829c51d06dd4146089813ea09f0d6419b504d906e1d5a825c5270a8d1ca608a813e8b23206c3944151829a0544011458d8b2213dc2c65049829e052c0114add8cda05e424a492d80be08920e1c1c30376198c1898689123b1e04424883a86af0cfc1ab46158556044c147460f8c2a13e43074917923a24b417a82e9122d24b648e8add05ce24b248ec2f305ca0bc448e504782ea05e41e3504587fa2d3a45cc40507ee22e2821c05700b60792820c03b06dd40fe01c813ea07b00ac018802f1b01) (ReplayFast.packedGroup 6 0x417e0078019027d044601c81109f7700e4859484f8a1e417a426c39d21ed212e10091008f4700ac3d1484980524332423c6e321b520fe28990b88e1b144c386483d89a644721a2c201221d03261a280c890734454882483789a24372418c33f21b120ae12290d49037155c86547f58486435a3f9c4cb1f751f8e1af90648f2b00c484a43bb8406420a126c34504990dee1b083ba86eb0d7c1ba434386be0dea161c3430585093e1a2824e876f0d841db430f86820c3a1aac33f06a90d4e19f835286a30cfc1a8442186c610821bbc35f06ed0de61af8378883b0d8c20e442586c6109220fc363083d1226265848887cb133c1f247938f2a1e4a3bbc7950eed1dae3ca876a8e731e5439c41c78fea071a3e5c7f50f951d0e3fa87428f571fd43d547af8fea1eba3c3c7f50fc51cae3fa872a8e6f1fd439b400d8f0e00323aac7870ea91c963c387248e3b1e1c38e47758f0e1dd2387c7f30e1d1fbe3f987ee8fb71fcc3ed47b98fe61ee2391c7f30e451f163f987c49033206c40c476390361d8a3e4c8310f911f3e41887ce904b20fc41e47e1907e1f823c1c83f0f051d8641f87608ff321243fc47df90921f7a3d6c8490f591e064248780902b205441247ed902a1fb23ecc8150fb11fae41587ea8f6b20ac3da47a790561e9a390c82b0e411f5641c87d48f6720e43d9477f90721dfa3a4c8370e911c0641b87008f7b20dc3de46bf909e1afa3fec84b0d7d1fee42686be8ff3211c35f44f38ff613ca3fbc7f909e51d263fb84f28e271ff427941c78e92071a006c71300191c3e387800c8e131c2400647058e0a0032380c701001944ce01e836e861b0d04186431186820c42189c3410625121e265848688a713342294455899a1152822c40320890ed61b083b487730d841dc43b386c20eca211c36308450506269814089c3134427050fd840243f2883c203220d430629a90c0a1cb155c87250c58bca431285bc515216d20361af880ca13300ec84c4add89762b7212ec34d04b90fd626b83f4846b080c11a4239840608e211bc203046d124e26984928c2b081430a43ef89ae0fba1f6c4d707d90fce26b83f285b70d2c16d42df86960b7a170c34b05c10c861a48320844b0804112422184020882113c201044d08ee101823a85170814145428f840a0a3a10fc201043d119e26a846688cb1354232446389aa118a16cc34b05b10b761a582dc85270814149428d840a0a32148c205052108f6101823c88bf135422f446189aa118224cc4d3093112562698494892f134c24b44dd89a2137226dc4d109b5137e26884dea1e3080c878509389aa424a852c34b214944c601e9052a25f06ac09d473590621cd2111c53504451d1e3a381c68fa31fd43e8477b90621dea83fd07f04f944b63978826a257146c1b751298b061614284414183020502893c05f0a6a0e4206ec0dd01b2008a892d1170b91448e50888ed05d627f2890c1eb223f05b40c7511d830203440f247458f2a1d1288dc03706d9446623b846912b5445e2d0859f0a1120be418882ea22b445447582ed11cd445617b82ef13f5444e0299111806a01ea887c251046d443636186cb0d5544262f29108a20b441447e510b89aa18ac1c18464a213047c21851078ad214223afc7870ebd441651082eb1401440e08a8432a2032a9c87e50ff803201ea87ec053044943ee26984d508592a9e299852f0db92a965528419154d43e608a8430a1ef1494023854700e243d6402871b8fe61c6a879c03501010326064824ea1e315a404f823aa1d343a411750ef8b5a16a4284422f811608ba270c6fb09c143b623c8b3888df11c42378b44a1d743ac0ae81591c2543ae72b81571c3543a6837871ea1cf1b2c3608656a1cb023c11750e3821200c41528441212a438684781328e5f1fcc39750df8d4e183a398c7870e6119ee27e84ff0cf524b629a892c87e3134406b83f0a1bb1bfc26f50db8b3615c42df50d98dca0d5286bc08b09e1435628a8555011642dc11690d3a0de1d2a868c66b0dda1b72867c4d709aa0e42864c6ff219143360ac84470265432e047822c8edb20dc3b64aad955a15c42b98b78955b2a542b78aaca19313440fe84e0a18f035c08150c5823e10d2160c3430581430e02c80e10721088e100805f04b2088a860c2c5125942fe04b83c2a15f05e40ba83c2a15313540a8802302e60792850c7890ecb21243b2509d839e0784081473d907e1cf2335c66b018f19a428440c38186004406350818402088a82ec097078924b6100892ca0b306ec0784fbb82de12227dbc4d701c241727d2c097078d3e7601c810f004521ee288820c901b14ac026837a8f47082c3aec06f0eaf1d3438cc8390e3103d607a8fbc8e1703f403d47078226196207ac51b1f7e1c1c28d8fbf01ea376c3858f09008a149c01584fb09ee090484e8f33215208e43a582490e071c0c3ab82168e0f03d46ed870b1e120114293851d0caa00ac3838fa51f82142c27d84f904161d2c38187570fee086486082bd0ba242fc7b3828f05260cac4ed85e913b91c2e07a8ddb0056142c28d8fbf10f6082c3a7870b101a1c843a587030eba1c1c7d285530a3a3f043d18f33011e08bc1858f9d0cfa1a0c7dd8fb71cae0f5405980eb1f593ede01d81ad098e031c19d81fb0dfe16027cec553214215e23d1c0f51bb600ac285851b1f7e)) (q (ReplayFast.packedGroup 6 0xf3460c8c811f4a122c6448c8d0c9e10e431e8bb6902732145f68c45007a44ac64c8c950b6e48ac899850b18e629ac14a857b10261d5410452538e961d4c3a790770e4642c41db80b3080215ea928c08d0ea61c8c05a52458a4a0dd263bc48b1f492fb65f68c77193e111c646520f81d601ba63bd245006229ac14a8c77241e324428e92530ea61cbc097818920823062923c055071d483e5358bed0d921b5c646843b191214742ec82b70d4e195c3054c7794d60adc63b4c7b811a02d263bcc7b02b63232639c349068e483c6398241047e326460c86a9035a0cea5f6c03114d60a545f68c9f0a2e08345f68c9f18ee145c922803114d60a543a987510e5e20549234beda48a00c45358295249e2fb492987530e5e04cc0ab9250a4a700c492985111929494e53582950419494615b8c7aa49f1474926c03706dd491e09a85f90cfa491a925c63d088e17da924c51d208117ce3a888150be5483e91a9233241d491e0c28349068e0cea91fc5d90c1531de2e8923f18ed49160848107191231dc1a4834b2487047c2f28292a48315742c3523f86920d2c2e585cf0526047c644522b8aaa48ac639523da16215e291dc207247348a405952378916131291ac349069a487a53bca8105d629da919c349069a45f2918c133225a17da917c5db051948b604580b4a4570d241a6854d0aa608f404f8c80a4531c843a75227a0f60e4281fc1a9207d48962ec86a30c25488e1a483470671488631e89f6a43f025411a521d8266423c43d521b8c660c0a90cc4e90a85485e1ce8525008e0d0a90ac51d2235484e01881332423423c10652058ba604342104ab3822a04f2535cab318ee48145355209841e481e2fb8ab7902a1d42559c34b068e481c535c34b069a48245598349156e29ac1158c73046e08d42af8095241f32641228c18a4130d2c1a38301241148363528338a41348241a38c7b2417239417589eaa413481463b834b068e481e14b830118f548161a4834b051a46d42ed8c45054a327a901c34b069a4806029821ea3c711c48f1513b8682198c3fc45e383e244ea2efc5e30bbd47fe3318688a3fb3adc1528fb4a3f702a40f48190a3f3147484651f78df644528fac6c308c947ce0fd84e0a3e3074c24c459d819e16728afd07b07e60ef48af51ef80e247b63ab820c800b079408e8004a3d7060c33c8494a3d31bdc32951e781a2034c011416b814a05ac0c8483782da198c18841fd83fa20da8f2c1fb0b0146061159180a3c7051c30d8452a3c31d5438951dfa092008c14182dca3bb20643a04f9d812a080c7ce4bd797ae2ab455442c385de051430e82c297af2ab45eb857516e943b68768fc30c8240ea876c63d0c863f1a237c47108ee2e92236c46f12ce24cc236895a88df11bc8768bc4a3b715c434651d982a6119a8ebc61b0c8d047608e811903c92ac62b9856f156147560f786e505e20d528e9c8d107f62e6a8e8c6e50cc2128c8bc51cf869205dc0f2519981be168c8cc519d8472169c8ce51cd97aa23442008b9aa39716bc07083f2a39308ac8b151c78346043a8e2c03d0279470e18991c18f061e2a89cd139048d46fe2af8238a2c3199c8b050598bb61842395c1e90e561d0c82c51bd806602f28ddc045043146e62b3823aa36f19843445165a2ca06523bbc777108946d6089828aa367054c23241c38456070a8d8c17d03c92bb6331866115d946be3a281908f0b1d0c3c247f38cc21fcc8a78688a35b1d14343517f83ee45fa8d5c5a306fa0fca8d4c03b2255469e087813ca34b00d48668022a347433403d51a1806e0da28cfc7350f1a0d528cec56920f5466e49683a8a1ef13dc281861087cb166406590f707c946661c083f2831b04a40c644898f0e12228cbc357232b06448c9c7430f2112f637884bca32302ec854417382e605d4011518f83ca0b4412e518d8a3a18428c5c0b50afe1c9440947ad8f5a0f928c4c6270db916762ce83e48bbf177c36e424d8b3a09328c3c547230b41843a650f7a1ee03c28c1c6d304b946060b68663062545fe37d84dea2fb157c11b517b8dca45e61ab868922ef20943c5517583e202ac89d517380760da28b4c6eb22d145c60dd913aa2df199c1d68488a2db0d5439b8164a2d7412416f513b86ae44ec0785169a28a459e40f85bea2cb1cfc39a81608e8b1d144224e39848a38e28b1c1710cce0c4a71dce3b048a3d6286dd0db01e145860b88488a2bf0dfc284515d80a6420282cd0590321456e28d8366a2b3051c0b251578dca0d5a8aac179092d454e29a838ea2a30754081514f8f0e210a8a6c515048a42dc8a5d0ab0afd211e33188470b3608ac882c8170eca1e04882824c8387198c34481c310761d941265149830619e424b514786fa0fba3f2c129031d1ce61be83f30da611922e1c15f0e721f922dec5c30d6216f2865d0cb0d1145160f591438dd60d5a8a0c4b909bd44fe34486b50b7d44f62d285c8a2771cac3c844bd897a443a89cc7630f1d44de40c85c0a26b05b40c8511d812e031240fc793103d44560fd84dea21f07dc26f47378e6e1e42882c1bb0625440620c8486a1ef1eb439350dd86b20cf286dc5910e8143663308486a1af07dc2c0475f8ebe1c4a86ac099013e41ea866c04f00a20792865c49b09bd42e62d183f2a167005c03d50958b461722841c37d08c9419608f85e50521) (ReplayFast.packedGroup 6 0x3b62564c20b10f608fc14a8ea50a770c5414840a589ee142c27a8c191db60914105874f21621d2c1b185cf014a2b242a983d50e9215ec29d8b1c9593306476440a58b9e0914105874b0f7a1e5c60c83c7078a120c1f08423083a0024227838f014a3b02424c29b1d551d7e046855315911cb6241841c8e0b13e427b850b06c636ac6d68d81048a173c03390b70e961d4c3a8906f0f7a1c8c40a85f90bee19f4341863f1b4e36843828d9f255e120c1e384c51b46061404683d501691c16154829106160c541178d9c80cf13e4285829505360a846cf8da1051e0a44162830b062a366c6ce85270aaa1d7c117406589ee142c27a80250022003c03380650b9e04241b182a51092365c38284210846113c241838f078e362c6c685250aa612142798d93102a1cb42fc90971c0319f40c284c48e0b0a943824849854a1c1442485cf02121084227838f1bce11447024849854a173c08490b70e961d4c3a887bd0e5e205421190970bf2492c41f8483030a19f42628e0080cb173c08484f70a1613d41b18fc5054a08343a587530ea21ef43978723102a108c42490970bf2120c0c281890cfa0f1c262902d1fe6091403250e38a4a0e740238378845f1554121822ea1c30b1411250d385520a3a7e3c52723753f1615285cf0212289c1ce83a30e0a1084227838f1cc11c163e3875510f5019e03387051b313c96292839d0a8d29ae1d185b70a891c1651383a31cf5019e08484f90a1613d4012801306c63f147068a6b1f8e434c7cb8067052a0a3c14882bd058a0c547928f610a4e0114045821920aa1c12033ce0d00ce0832869c109004a003c2e98299041a1d2c3a9874d0f2e1ef438d90610842113c1c78fe9251a40727e2c24513a53ab612282950532374c148830b062a434c6e34065811a0f5438080b300ca2c7260cc3db07462c72564c3d5076d1e7e162828e814b0e743f140678ea61cbc09980a500ce289a052c0a514650fd627c84f70a1613d401280130022003c1b1879f02120fd460c903b1d1e382c1228b31216e31145644b31804a004c14a8299053e2cc47ca8fc5058a0a447918315008a3d7c934820a959304240128011001e42dc3a9872f0266055c7e28ead089e108420f85d309063e541e382a91ffe0f545644ead871e3f9c756901a9833042428580250b9e40c47418245054a30643ca84230ea61d44241872f102a425c2fc883f030a19f4262902a98330a9460c87c68f3f3bac7768da91c3a3a8c3cf844f071e3b0c76b8ead87b60e5c58e4ea3848a0a5414d8ead05220c2c18a8ea321a7155410590d3045d1e7e12285cf216e1d2c3a987bd0e461084005873189e23b5a1fac41707ea0e3c227909321c21e7c7048731207543867478d950e630564398479f821243840ac879f1c15438608487311662379687090b696630a5414c828f1f291cc608485cf08421f1c39882a502650fd61fa8e651fca3f9c6f28931848a056487143f5821211441fa839b1c12382c6ca879f8b9e09142108c450f290fd62288417163a2cc449881591c12382c6ca83d5048a0fd43a9879487eb114422f84610da6076c1fa83c512623b2c0ac8dec87eb1f143cf83e107ea0ddc1ba83c7001213ac2418424a3b318bc8ec505b811a154c1ea905b076d41661599058a573007406247598eb2083295bd0550e994ad62459102a537145c2e8820d04fa1d663b6874a842b4a6c3a5820d09ce138c13e875904294a6e826876d25354ace15b860ea56307ac8cb5211a42204d2957c10d0ba6108a956c5190c254aae2ae858ea44b146491248358f2620d2954c6e9254f191c41a879306a94a963748354a547061419b52a180724a7e08a8138a53b1a9c15c860ea5370854275827ca53315542bd529780264a5600e80bea52713e4281858ea5230914105528f8aaa1c32946c3a30a4a011c2a2806f08020de2945d0ab0af54a1e29285b7250d4a261d184f101d6001c0375287872a1512942c06f21ea1512941c6430a8d41b60ad813280070f8c001906d20cd4a062928544a4ff1764218527d857204f293dc5d90a1149e6150820c94e70bbc17b8a72a4ef13f42c7527589fa161a939c5190c16140c2c3527189ea13f42c5508ba1160582937c55d20b949b628c86a30c15482e90589e8a4d7011c03851ef8062055c8f7460d8a061832934c08b16f9499e0078019027949963528612a41b0d241a3920ca4c7022c059526186920d345f6c569013e08f2368c6d106960d345f684f50441497e6228420a4bb00ac14d887aa4b70f342bd5259a30a151292bc5550e91326664c8b64a4ab003c1b5522b86960d1c41c521d8aae0eda8c3c01306dd327e3a5820c99332ddc238893e992b003c1b74bed97da1b42642c50f053a3212648d0690f393236288918710f532263ab820a990b174492540a58e961d4c380872f014a04d2640c74b0f2e1f8a622c7c50ea52fb61a5834d06de003c10f4b7d8e1e1d4a535c031053e055c90e48138aba3e92368cbed188a204c648803d190a1b441eb912b19311b465f68c45007a0dbc5f68c452262321440986d10db61b2428d8c950b92326435585b714d62df25dbc3a7223529ae4098c9117da31145358683176d31ce00b80be98331d541064bb78572327a409cc8517da311436d86c90dae00f489891332256327c27b8c99192a17242db881307b6))) (q (q (ReplayFast.packedGroup 6 0xf0400884f706dd497e268895292d332cc35484d112d132ce6598d6b09a2134c92f8962a4b745dc3425253862a0ce2659c4d112d235ac9298c671966496c14c8cc52576352421f88f2a577135426990c4a4a732cc929813aa5130c5419b5253a51233140d38c3d1966134492d829b1af61a949298d76a51332cc934c113238944b6089813c996732cc6b59269052a19f415486a5056a33146bd8c67020e17442248517006204cc89685f8a4d31b3c3638cdd856e1aaa659cd6b24d232cc19a84d109a623744b184a112a532ce6598d7b19ba13441508912a4d335ac268926909a2134c4b14cb39ad613442698cb324b64a2495d88dd12c6129c4b452bb89a2180487d8d491ab610dc4a952899966496c6b584d109a60cd44b184d124d325a492fc49f12a5496e268891299673374268829524b60a7c14b8c67198a069c2ed8113187a0a4418a8cb3047e243292dc29519ba0a7c09d8c66a4a70914486424d819e093289bd13706a94866375835292b7134426a895aa26f44dc3c7520fa2ee1a1a8cbcc8900e910d608a8434a2e313542699170a2f3176487d5171822a10ba8a9c6a90356130a611c2a50419306e61191271835454626984d721a715741e050a780aa0e2a84dc4af080e02a40f486e322e2465a848c6e50cc245e27f9c05f22a53f3e37a86569f8b07248a84ecd8a1e492a761c30b04751f1639787c5026611c42104ec1809a085a757c2450f293ab611f8dc49d4702342a992529b53157c6d44e978a0608ea70dc7232121382e3e287729be31bd43278de98da6172211ec245047936a618a823a9b4f18f423d4da38abe163a6cfc55f0b15366e12891be9b271d2c1054c198a22082a598c55d07891d662b785408e630a9443d470589fa42021d7c569078d08f62869287021746141054067807600dc01e80250026004400784f50a1613dc27c851d0a360d9403280670882042c11e8e0d1b323ab412290b70e9e42c41d784ef1bfa13c61ed85b70af50ebe85b874d20c21d3c858874b0f7a09140848dfd014a37c41e38483084a113c1c792871bd108f60078011002600940338441021608f474884410a1613dc1d7820b0e9a418427a84f109d629ac73d44f1875e082c3a587970ea61c6c3a6906109e239a41c7844f0e9e42c43de8109084a120c1e38e6f014a39ea278d28d1cf50ebe08482411c8208ec185831509e2393a11ec00f0022004c01280670882042c27b850b047a1c1410587530e361c8c80e83a301d601d40378007075d1c160848025002208fc7b0823b06160c547cb84f18ba60a643ac827e875f04a403180ae847b003c0088013004a019c21d84410216042428584f506c60914105874b047a0ebc0238701011a3fe21d7c025048a082c3a790b10ea61ee43a59077001e0ebc7e78fef071a0f6c1d180eb0b6e0f8420743af814a1d7c7ed83e1071902de1ed80eb016d08f6012850b048a082c3a987b9088210ec11e80eb202508f627b8011078a0f84220843b20260f6c1d1909a8217042427c84f70a1613d41b1903b1d1e382c1228b31001e42dc3a587bd209a0424012801106c6042c79180450e02022c0468f5f1ffe0f1c241823d0492085c275852b084a3f9c227838e847b004411c410b801e4204124825110563d7a033c4f909ee142c0338eeb1dda36a470e8ea3048a42dc3a587530e361c8c11e8ecb078e120c70e87bd0b9e13d41d78ed681130d8c08580890e010ebe07584f1000e002c0378425072e113c1c78ec2847b0234398406786c608f46d58dad1b0209142e78067216e1d3c3a690b120c20ebc2db8da4875f142c1d783f587b636921d7c57d0af617ac90c423d89f213dc28584f5075e08f41fa87051d9e09141e2820b07c21d4c3dc90a71db51c1627b850b09ea091410587530e361c8c38292891d912b2625f84c70e5b05e424c4705848a082c3a987230e961ef43cb85cf078e0f1424183e121c61c14003800909e21094227838f1d811c16122820b0e961e5c1f090e309061d4c38d87bd0b9e1c14212844f071e3b041d1920e8e0b10e4005824504161d4c39184f11da50fd67778ecd0b9e1c141e383c50e961d4c24183e10f2e1ef438d90e31d8a0e3c2278ed9084a0e8c075800900dd08f61b1808d07ea3bbc2e787050e961db439684e90aae3a945648eaf0536043413f87010616011411e82511d2d2b2677787050e9a41843a5904d15923f1c15e831505252b267778ac91832151a564ce970c7e3af416290d28e5b1c143a590770b9e02341b187490a4a3b141c683e11b360eda382cac924ba3aba1fac3d50aa60234122820b0e961d4c3a790770e4642c41dc84f1016a15fc241849f030a19f42628ed4875f388421c8e1a814b154c2db925a80cb13dc28584f5004a004c008800f06c60fd40328705014a387c71085cf075e1d2c3cb90770f7a1cb470b85530e92149470a838d071e0f84227842100160edc1e68e188e5b0f1c1e2848307c21074871844f071e385229dc527008a085a1d7c4f90a164974105887b1c22090414a853b1c1d029627c84f70a1613d41b180a51dde173c3968ec5073a011c58e83af0e2e1d2c03780ab04150ebe29287970e92438c1d783e1078a3b32396c5cf071e113c6cf8eaf1592364c3a58ecd0f7a1cb41e34d9f8b9e043492f925c9b27364c6cdc3cf1db1364e58e8c198746) (ReplayFast.packedGroup 6 0x4b6663f92d780a64382645ccd109a2322c5665269806204ca645c2b719154886858857699a314942938cd124423282668c5250a4e10e42238cd117e54886292852722f22fcc21d8ced8be6492460d4c8b8a4a149c6478c8b0be6306c6768bf3244210e49248ca0a443149c2928713191e190c36a86c70cae293a676cc8b19a345c460b4c799972449c63c4c8b8a4a149c647871302b61b5436386570c8613444b34bf389aa135c645912719d90e2626a84d70712433c1c9803f00e12fbe26a84d717e6449c5f74659982e044c2f98c1b052a196263ec2c518a30d64180471389aa135c668912718f91b3e2698813182e00e4367926918a21c4c04a90bf834e0312389c9111942143c60b84d509ae488489390bf19ce32e465183610ba2155c389875524ba03f45f952219222328460b86c70daa31e414d864f191e0ad491050bf8a1e135426b912719ce32e465183610ba2155c389875524ba444c5f946cfa4d2314460b85f31222134c28f84ed0a4e14946508c1b10264b3c3678c7f18f2433c01f805517de00ac92e874b0ea61c6c03780e5209e31d40478701021a45c4645504f8072069c04246cfa17e1b3c0ec8321056a069c8274c1b89aa135c60d52d5a09a1c5a934cc1705570aac93452d3812a08e285fc55f0775429e3838cc298e3135426b90a698d7069c09d4c558e3a1e82628d131182d312e07e91129893014c019870a988f146c8464c178be6305c62391a918d5311e2f98c17188e31646284c47a17e244428885f3182e31546248c4718e2312c1b087f721620f342db85770d064b0463152d18a3a4b421e4c4d309ae025c1e44c498aa615546288cb318914b461c9908ca17f17cc9248c1698b3134c26b90be9897135426985cf0ba231648628c4aa4af1ffc2a0525588722ea2903c50d24ad467e0d3833c9aef0bc48cf81609a2f007400881388be74af42f94ce18d0617c23d1c0450f45332614a813a989b0a5409e4b6f89a2135c1ff8a9c92b70f8c6bb45f396de313468b85f31992256c1ea8553011a00bc488850d19c24a428a9c50d1a7a328405283e31b27202483b875e99c3134426987530e9e1c8c6704aa5806a43fc09e495b805e33244ad91711a0e24442868aa50356334e15a813a954b347c2e789110d8e135436a84d319a6194431f82a104162a949034ce1a16202d42bf893d830a24f2664c02f19c2303c68d8cc9122214446c99153011a0d8438081052389338668d8d3922e2353495f8cfd18163582664c08d06c245c46a68911052a33841558cc9005e319c086874b0ea61c04391803f22a6303c01a807b01ca02cc1e78d38a2a7135426b8047008a33f48938c9c99c30ae4670829522e235344888d7f0a1e173c31f8c670ea220542fb84391ac1340616e88388be7345c5b78c4d048a45c46a68911005e134426981ab12b635fc2e784c30cfa04ec2878295056a3384680863f0be5256e0d584d109a6256a6b5c2a113ed000e1ca80029a2f31345b784d109a6454a680c29510f5317e2af823a989b314462f8c4c99f30d641384c5f98aa0f3c1f184d109ae2d3a626cc510146078c26881d1189a4afc5f58c55020603ac1e788b297ef135426b925507152dbe67c8b6f17ee318a623c4d509ae149c2928c47224e31325fbcc7112221b1c26886d518be193c31e8d6a96df33e45b78bf71a0245c436386d509a6193c68b92d1090a10dc5d852d189a235446b5c4431769345e2698d671a8210f46b54d0196de33e45fb917109a2134c68b8d671aa210dc6804d17922218f46a0843d1a2d2fde8b88bf6a59f135426b85270a4a320c8938ce6a0c7418c4114c8f89aa135c647912719e54b3601a92c580a60202680c4851759328626a84d71942449c6804d6b890a2ec221ac4d509a610d26adcc07257e33d25b7cd11251e45c46a289110db21b1c26a84d31ade0f5469685c90b6e2dbc5b3841916b93526649912719e933e68988cf89a6b157c2c44d17890a134c5244bf78146078c26884d503a2341c6868d111a0a10dc5d2845119ce4afc08192cd17ed33e66288c6322f2316424284d109a62eb48bc8c59086e317a633c511005e083a61ec5db02260acc1484c0b88a20f8c605446f88de13445da446f89a213542374c0b89a2135426b8b8a9223356c9628d6b19f2302c4888c671a2e0ae409d81a7187a45e46a481e309a2074421b8d3502064b3607588c2a597134426a8ba499f3345c8bc8d4909a2135495f8d5b19f210dc96549119a2e45e46a4891109a2135421f8d5b02b2302c95f8cf9259711445d252c59a2e35ee26884d30d4e12fa6bbc04d0a560de268bcd351af64b1461e83cf07b6345c8a88d76a58b35ec26984d7217e345c1e691a91aed35ee6bd89110d8e134436a8d5b0c9e4b142388bb4a58b134426a8b649af735ec26a84d3258a319c2208d49259343ec963c42f09f2461a962cd7b22e2352421c8d5aa587015486752c189a2134c0d684c0a57f135426b92bea4ef13d493b52bf80aa0e9c1c5528f8a3644ca662c243251d32ce26984d7013e15a41e449698bb60a424adc6a7098524f633e84c29223244433e8cb309a2134c25f491192d232cc4ad84d109aa134c26084bf257e24f449c84191a9243ec88491710bb233146338d7b053a0cd448852bf89a2134c2608d77257a345c1ea81ad18794af626984d70786)) (q (ReplayFast.packedGroup 6 0xc420d470b8a321c2a1a1c29d068533f62869286814b1434052417182e245ba650c243194133b60158c1899d707dc8a04ce783d6455a668c0d721712b762698adc99730ce40bbc33d02ee0c82651c03b2239328604585550459327624583c6990f0e9c1b64c838c5e46ca160c61d058131fe25c917e98fb05e424a4c7983ee137263acc7507460e546f04c759fba0e5c6ff438b80ba0e2a621c52d0719016602c81e4917322e445983ff169d233e62188cf080622ca621c409080a2dd2064c35121420322617c1f301a60792424c84905320a947c1484990923b6a60dc4d701ae0792605c1ef02c11fae3f587c0978b13345e242a792ce11ac5e2427584ea0a9a5fec5a70a112fde2b886e30b7d2fce2ed860a97df025411d4b6f8dda193a538c4d3236112262518661236e474442181b1091121360f5913490670bb41758966905307ac05380cb21b644d23e5c3cd07c62d42389c4d509a64b220ecc1d103b249243898c350be604840918d7b035e17cc6ab818909a226ea389d1790e261f2c6bd8d448f97077c92487cb024217cc95e8c27181630aa3e5c1df08a2135460b8123148d1e7e8a88d6f07b634b2389c1df0e2610dc22892ca8e27126c924917909a207440ec8c2f0be606240908123035e26ea367c45124090ab6156828e8cb3176c3cf44ed80624842225c29f138d10d615c8c6a88370a7c10643c9856e41aa1d8c01306d90d0e08385d120fe3212092c3f91481048e0ef812309f243ec28e84350a364b0495e834308820ec2091c1df024600dc8959041257a0494223843b068645e41d8cd1f188635fc1229152824b14446868c351a5204946b043438a2230bc6838d231a9a04961f18d9308dd048e0ef84d509a60f248208123230e10ba091c12317fa11046bd8c128247048481e92bd008e0e7424d835f007e1444091926b109a1c5c38e87190c661e5c403874d21c60d0c2a2820d08d2186c3738295054a0a7c09286470e0220cc3e5844b08361d241d890df1a3d048e28881590256048c106874b0e0234340468c34886b10d46b984411a8910d6224843f1aa10f261e49179086a35cc2238d56886b11242228d6687930f24222843f1a810f266a2843b1aad077e21a8c1703be45c45f941df886a17cc60d81df17de00ac288803f06c629c465085cf09da31fc1e487490e96083492e865918f10f262a683c91052339a276ca711942173c1b18435182e17cc60d80390a2200fc26a84d309ae449c276881319061b3c3a4854d0aae31d404a823b0a36163c19680c48d9f17cc60d81df17de00ac288874b041a0a84389851b0d9e0e4c5fb44ed94e232842e78363086a17cc60d8511007e32745b787490ffe13b25b7c54d0aa60f246414a71886a33b2276c1df17de144401f8c9d14d6321a21acc8f03be2fbc0ac84d111f1077e95f81df19d50e2692c820c83bf077c2768c1a83bf4afc63f8cb90db21b1c2f981df071233f42e4824514e20a6414f8c7918fa1c4a1c4c1df086a0e2427f84f524c9077e2f9802d257e10d463f85111972014c1c484fd09ea00fc0ef86d5052a0adc15882dd043e083412482510e9a328c830823f1056151467e870b04c62dbc44d44eda57e13b265cd2bf086a0e2427e84f50b6616dc67e870b8d4a1622237c245014910d6650846f257e10d2237c4d509a6173c2e88bf3218a31e221acc7f1942143c1c484ff09fa00fc237870b0be6305c60d843507922fcc67383630e9220a62ab83bb19451c2e650850f0d8e1b540908031054a1c2c38986510c7e27dc10682bb0ea24aec40a8c4d17e51c2e63f8053194211bc3b682a51972087c287838909fa13d436386d504a2328c647864f0c7a492c4fb88290eaa1c2c11f8241183633f407e858f066a030a237c50f0e9611bc611c031184525561c9836c8e171e5423743898e1631e49618c7f12aa0a541c485f3182e1c1c60d49558e1631e44aa87130d8e1b546688c171d863284328863f055e27da761c6c70daa147432b905899a31c2c63c92bb17e6255438980310a2208343a9872f191e042421d906c989b11042fb470ba58631fc02981df0daa09cc38582dd0449312e3b6874904fe1534761470ba58631fc87e915d08de00c414c8511049231fc2768c1b04a2328c11f808b041e1d2c837876d045a13bc65c44ed806631fc029870a88df31fc2f98c171896306a01fc51f0a4e14942378295007e2fbc96184ed25b9255696192d889db149c292803f17de11bc28f8c7f07130a6414f8c7925ae1c4a01fc5270a4a00fc63c846f052a0a6496e403fa5be334429285270d8e1b5401f87130cae05743218954807f4b7c29285270d8e1b546268159007e3284327863d11f900fe2ed85270a4a4aec5f98c4d02124b7c0ac802908de0a54276851f09aa135c8709127219e0e24967803f00321c5c60d87010522022c18a8c74a1c331fc162828f00324382967c5270a4a4aec5f9810925be0564014846f052a13b428f84d509ae449c8678389007e006438b870105220c5463a808f18b24b3a626c5250a4e17cc60b8c1b022600e4626846e98f3135426b8c78a5bf14942938c8ea5bb17cc60b8c6b183511be292852708de323a96dc037258932e615e82c51972041c13e4c8b956e0832237c46f0a4a149c6458ca10c7a1b54363864f19a22552237c6d50d8e322c3278cd108dd) (ReplayFast.packedGroup 6 0x4e262e2937c80db00ac0368757041d4e1e288903aa6fb4df482053858a5e42029c1c52f04b242029c0c15912a54dfe2938c8ca6fb182427b91730db61b3436c86c50a360cc419a86ab01ee03fc13485af20ba00ec9968a8b03ca47941d484c12672116424c4c8b99164dd2583c307160d4dee78682411de14de62e885f8a6ef0b7c41c52b980264ae29bac5cf0bf14dce1708306a6e3411452f46018c12180488b488b90f2100c445536f860e0aa45674fdf8b4e3e947ef536d91f211e453053598c0a2dba9a9c25926870cc41344d8584823612711d23b0482388a99ec23f1eb93ab67568d96a65701143ae53258ac64caa71dc2411c7548ee0228cdca01314443ae4ef9a06240441d18e0499bb14543aec02b0eba08325dac24522952cd62f293429633022c11f923a962b14541064b1384823be2587c2411b6d2c1e99e82ba95eb4d4c58a49b38d9a1b1466e49a9950a0fe454143f787ee100c1fe89a287ef26a41fb89b294e705b4958490f8dd615cc9ac85be920729cc481890e95c73ecc540ce5d079e3ea253cc2451f8524860948920933b2bd457e8b19160e2c4c53c8b0f07f210648044933968a2cd44ce8b21264a24ca53ccaf5163215cc540483390662b8c17b8918920b29e448248d783de07ac46b49678a22386a239cbb51266254c2398966a6d7041c6a853698dd616fa9b3c1ef02bd4d9608981388ecb1d94127536383ce06329b0c6eb0b754d7e36286d326bb1814328535b8dd616ec9acc81f2285386e11f8e1aa6af0e8c6c849218dd2248417b9210a6ab072c0ed810292431d0c490912111b94d4e0f781eb11b94d4625181708e8b198c0b686898e8a1a2299ed33d0525237e0f781eb11bd2b8e4198ae2a29f3ae414c8f6682e31b940b8914f23fd476683291d8a69f013410c47e5895a1f929a6c56f23fd06560938194a6973ec431e8fb4a6933eb49a3d0130c7e403a9a2c499098107fe0d281fea687047c219524ba4961602644cc8900e12ed65da847908ee2cd29a0c015003e02fa98ccdf526323eb299fd18504114cf636d86d9022e4a6a99dc6eb06a92f565ea896508e22f0a99cc52d07214cde2ed828e9fbf035c1f74de3a66e3f7c1d183951bc53f7e70183971fbd4cde6fa8fd3073a403a98cc1571da52c5649481e71325065698c919303292bee58a8afb07f22bca97fc1eb25fd4cd6049809103c94cce01d80bca663158c11c532f813607920cbc19701894cb6007801701892ed65da847516894bf60a992fd05c14cae1958236a65300e4993c0c5003a04e2992c4770dd20bdc98e5323923a47fa990c01707194c7e2b18236a63b04a42559210a6371f443c8506d825212ac836508ba11619224f8c05102a9187609489f0853b051430e829ca07f044c81f531983d60d52908c1e724220d5298bc12903de12b441892118f1a1e4439a874324214c5617889f6a627072c231531185ba0b6c0a79080a61f1b343698289261b4c3417052f595564bd4550530d83a60c82985c5590b114c26100820505b54c1e2b192d2a42348440b053058ab2162a981c02b0eba33b25fec5ab17f94c0636d86d9021e04e297fc4ab0dce17ac2b7868d22ee0d52800c3ad200146568ca835494ef00e409c4a7394e629da97ec2050bca14220cec19d01894bee14282dca5f314fc4ec52f782a2119297ac47712194bce2ec8610a5b3119496c845ea5e3026411c52ef825625e23a2c745031d47b605691eca5db04a40c952eb89764552974c315046d4b9e1ce8e76959f054c1704a6d8d5207f24c7cacf14da263a567c12702522b3a536c12b1379261e36286d30c9d26165368987130929b6093812914d94b9617e8650a5c7011c90b92e198aa01ba96fce770c7e39ea96ec1c909294b660a68432a5af125c249817d08614b5639b8c0aa59f186c22a52cb906245dc8db51ed824e064a035d1ed00d5431602390c525014b260878154a5870c7c0f251978056465a94dc11b03c94a561fe8a9ca52300ac676839d008e1d72943c15305bd1c0e381874aa4d700ac0178d96a4cb37ec80c839d1fb148f691e874e9d8314ac760524b8396119287dd0fb15553e2e77282991f151dee08d877a9c3700bc70d926283670c5415d4193832606c40ca41678062082a0b1c1670366058a908c1b9031d47be8b8805f0b5e310a8edc1ad067945b6374916ca37b016c112516d83de45b287ac09321e92d8683282e096bb2d742b88b60a36715c42b98b26a363060c190517180be4202870c05b21c145be2b885731479443e867910f018541c6293853b20e215123bdc31705210a7639a877b105e0b040b0829d0c8d459611c91538022005c040514180a601441704c73801e31ca88cc2f5138d43ee2388aa2a1eb066c05e507f807241fa870c2cb04492a2e049819b018929e654582f714f1240e1768902a1b70c6c11d50cf835a030a862d0f500dd428631f9034a0ff069c94a8136a0db079c8b249878256261a82cc09501813f7696a806e9d87276451c857514cd3a8e02a838c9bff041c83e482d905a191a6f2c0170471122637284889bc300bc6f24d93879a3a8a064c1f1019111be28a846e847b00bc11e4ce18a263382535c50d14d5354614d929a816f009c05b44f18a1a13c26a6c29f23dd348e37191da9097480c42542a7a2320a9a68fc0fd2379341e01792908837)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c9e0d28f1af94efe01e80c4a77b069c88e53bb8f66102c2db8d78a77306a488e53b7874635e29dac5d304f94ece32183a50a954ec62a983b8a75f009c03750d58b4643548df53ada63e2fb483d53ab896e07f29d4c34b0c4a1b721d7c09f075d4e9602f93a4a74f188c32850438df6168c26f81cd07e5089e8218226a74b14d41c653a38c5611928dcc31d237148262ef828c923b145c90445e18bc2177436e4313923a0c4a9d0c5d70baa1b72705c5d1021a41f4705842099b319bc1904cd799b2335c0f2418f831e1cf43c58350a73b188430f85088b7f166420085bea6fb186c2388648a6bf188c9acc37d2106302e0ed83f28c8f051c30d86e906aa1e3439a87cf105e302c8f184410c8d4b3e0a38471259d43ce1be83a88cd319b433486cb16de180c96c83830cd51ae637686aa8b831ae42e0442b81ae4d7c668935900aa10ac2d1907b0dde17242c1904721e607cc35481aea6bf03f49acc42b01ae07cc08185a30dde311c2e4442b8b461bbc21585c88a0f17f45b7442b8b4607cc2c2858319a20dfc8cc80d720f6141c28483a7020602e405d8813004610ac56e45078b46334406b907b0b060df400f83c70a0e2b729a9cf6705363f02283c507004210c299ec6ef0b9101d6311846480e701d40008072a5f74bec51353258a621b72980c4f706d94bf628d836ca307460c170508f83e20d5a097c031041a423c0974b7d8b322df293ac4f524e901fe02a807ea5f7293c29f8a4ca5d700f41b4520f8dca483c8ea4b618ab616223d7c6cd0d8217223b4c1531906424c4cf8b608b3b09342ce87af0ed107660ec8910a2cf1bdc2c04b7d8dd6459c1a94207808a2df410352a194b2298c253897ca50f06a495052118c524bea8c7c02b10f5341e28a8d06a2e31bdc8f24fd18cda4baa7acc62f250d267e29a91708f8b04243e24989869a463a300c5af0b4609a2067c0cf2342033c1d386c523ca3f444cf935f066218044c488390656320c90885a5263e3d62908d39d1eb30a9c4c5c92113ad262630080cf133e1b148f28fd100f201dc19880f902024e0c1d3935f13123d644c551ef87b60f347294f598b42167c6418f5921f70a9c07a4989874e4d7c134939d1312262e4c5836e960f43ec486498b89f2182419a832b13162c1a4c4c5ad0b521b343628c831eb2182419a89890d5545b629685089fa317149c54f598da64c2416d82850a112c660178b189ea3395411f8f309c7706a49944e398026006404049b384823cfa4cfc9b323e638e42d29325019e241413282e300c21b4c3009359133e4dbc0a182a712422aac53e916d121938e62e289b28ecb38e43b2823f1cf1388e153892093671b4c067935926a61b148f2938b13660b8c19a833126de03f49ce89898da64d6424d82a7124226222b0c561078136de99e8e8c93132434554898914fa48445504c75a5fa424a572c05518852ad62018a5e932f00dc895498b806a4c02499c51b223505960b2873706a12416029938487ef0fdc4cb412594be049451b460181fa033a22cc97d1496128452c40cf88b2388c9aa80cf04ca47cc36993590b8a16942d0859f052a0394300890505be20e42398f0927263efc91d8dda920b1b4c9ac820123de14bc641832b25f611b498f85091bc603d448289219c763d62300ce2323e617143008e2308b216842d283a922e24d54067826523e61b4c9ac85c501ca0cd436982df10720e4c2d2829506562484353931f1b6e4bd2067ce2304ca1b4c22c8e2326b20c1c55a82b50b4a4c9417191f30b46168436d86d90b264d547e2899f065608448f79385190630bc2368de315ea033c499898a956b1b4c22c8e2326b216942d09355075209948b8899f933e0c1a4c9cc75200e3f441ce8df29243180424d832b26be20e449046018d9a1b14355886b0c01262e5818a7d15e624a455a8ae5015a04a41158e0e819f033c4c947659c723d42067c3511362262c3c480cf0ec9267e369937c924325f457a8a4b143a0d4453088f912421e424cbc997133e0fe44ca539183f6431a297c52f0441207e40f933aa6e3284451682f711d94da62358a54a4231bac9084e2388b20cc49c88e22a687090479a4e2393ae0cc413485af1c4628ac9b8939d08b238e49a18331273a4da271cc2411c714e7e288839d008e1d72908c12924214e6e4e588e105ee276a711d39b06621164072935304d24e7406a810303f60e4c14a89d71c4636129cdc33127364e7612a8268a7370cc413480d52736116408181fb13ad4e6e9a1936988b24e2c9a993990da61164198935f26d14e6672e823f1e6d388e1228e22a6871b4c9a14d85848a36127accf59047e3a129cbc3db079a39aa9cac3f9173541b61ed906ca7273eb46ed83a31f794d0e9ac9342903f207c9b0539183f609a49bbc0d502054da69aa9376a2874da48a1538f94ca287c17b88faa71b0e546e15369903e4da29c4c51b0b150a9e1538a4aa43b023c90e5027887611148134edf888e110c21c8ede828305045984fdd808a3f726dbd3891b1208fc6db5389a7124cac712823f1de14e2e28d9304a713144428b8e8f047e3d7a9a1d34308b24d4c9aa86d304be0c1c9bec2a905c111669be938901ee03fc92486db0db200ec36686c50d562a2c0f28335265a328c8b9845907514d164778a3b05ee284a22cc5a30d9a4ce48f984592689) (ReplayFast.packedGroup 6 0x16dc28d84cf099a1f0c54d8b6716a22dec4c3935e8f87104405b8377096a0f5c1e687c31a1e1f9e07e90ce8f87025c85646158a360ddc25a85b7180203f430a83d7219e355230ac4cf08162a6c3d883a70f2e413c67844b58a360ddc27c850b1abe00ec31e84b50fa61f743ec87970eaa200c8278cfb0fce31a43e1802b24ba49e42a38cc719be149c30a82c519351f9e01d82a5231e1f0e60680fd00fd1e7600c8138896b12cc2218439088e35b46a5928718d112ce2668da686ef146c27c850b0fce12d42db879d1876132c1bb8b2109722c7a1bbcc3f030a35b41bb84cb0ea61fbc2594377805e0ddc14a82a5053631a4663811305220c5465a823f04151e7625a85b70a3630fc3f3818509961f0c67d904f0f421e743aa87ed185a31bc6b684b39abe110c2594c2d87b231bc6b647c38a3612d42db8c3f005e1f9c0c284cd074e30346af80eb0c7a30b41ec83cf1ada346463787530e361f6c039847b02b210e46348d4b022a1f0a616c0eb099e10343dd871d0e4a4ebc00380b0896b1f9c28d850b099e30b4658840b0f72201425a8d5f0c7a152a25ac4cf08161edc3f68185096a0d946728c20996332c41ed83d7184230dc672c2a503563052658c4cf187e0f646b68c6f0e961d4c3cb87b9209e104c67d80eb074e3032637c377054a06ac6344c2d8a362a6c61d84f707b60f5c1e68c37184a0da40088067193a30b261dc51b187e0f641e78d6d1a3230ec1b444b589960d9461b868309692a6e26793c48fcf146c28587e7187e16dc54d803d006e30545f282a518de463a54dcc3f0b6e2a6c1b48c2198422f940158b1518df1d34830854b0c7a30ca54dc2a515363052610c3a7184230cc292904f0c7a1e5c92b4a9b852a0a6c09f811318391f9e28d850b06ca1f9c1ec83cf1ada346461d8a9b06ee0a54152829b18d241446634a9b8a160d943f3851b07b235b41e78d19153630ee28d84f70022019c64e8d4a9537146c3a987db099a357c31e847b0872111c6a5929f18d11f9e28d850b06ca133c3f3874b0ea61e5c3dc904f081a33ec07280eb181a1fa601b807f874e01fa3f3c50b06ca146c1bb8295054a0a6c6348a9b198d0dde017887a86cb133c2db83db048a102c3dd87b30f721d544058805216e15ec2be84e90bda150205bc4110fce30ec1bb8d690a16146c05b8d7507b61fa401e836518ca112458e47e987b612046a3868309961fa43a987ef0962110c6ac47e9a16e3abc14a872918c90dde285851b016e35d41bb87e8953700f48284377805e146c6ba824507b6142c267874b0ea61d3c6c987970f7a1ee48588d15081a03ac604803706d2146c6ba850b099e132c26683a719ee0dd41bb84e909d600242bf84250cfa48dc6a340b7805e35d412283db099e13340c28a9b1ad231bc3a587530f2e1c8c05a80b7000e30241bb8037217633da637ceaf0356319254dc185005e091426784cb0d06416c25a8d150fe21c949168cb121e20cb454d47e9a16e3abc14a813b18c91f9e01d851b1aea10442658c6f030a33940d68d690d061fa425a8087012e1f9c68a907727611fa626784cb0d0612d43f487b3217a1032672c3d7035a35a2637c03b0a3635d426784cb018a021c04b8d150aa60f341bd87a50f6631bc2064cb783560abc09d4c77802201ea637c0e50185310601c93bc9823025c0604b7580724a5c09c49558d5216321dac4cf09960ed223ec4cb08f9107626584cd0b9e10723f5c2a51629120626584cd0b9e10f424087eb083912062658683087a12c223ec683096110465ba89551822104463784811a9e359420fc4cd02b210ec23e841f146b1ef43e94481890228d427b851b1afa0f6c1eb83cd188235c463b8d1c946b28d48208c40946b12041ed83cf07b235f468e8d710aba3274008836e92ab00dc1b78d790902104463784f70a3635f41ed83d7079a31046b88d1d18ee353c8d083a71aca33fc21d904f1922107a240cd7912aa304465b8ce516ea104463784cd146a0e9c6b28cff02b6190c827848123331f643ce4a3592aa304401b8cb719ca2dd42088c6f099e4bf46be85b70a1a102c3dd8755083525564aa8d788123024404b907a92ab2dd4267895516ea28d265bcb751af232dc51ac7b10f2e413c67f84cf099a2894518837d14690ece26784cb0aa60eca4aac40b081a16dc0758954a20701bc38e87baa09f133c2669244996f2dd4267840b081a16cc0728cf8876b02341da4b7588de4edc608446f8726468220fc4cb099a042420f44119af24efc5ba8d1d196e1ec4267904f1afa16dc208846f0815413e9df8b751a3a32dc3d884cf0996133428d91a908de3104206808d01d60ed460887a5176e1e649228cfe996f133c265907707660ed42a9808d12ab35f48d48c4088df00f44aa441196ea34749df84cf0996146c6be855307661e9483b87b310121044052846f01ca0904620904f196d2dd601e8b75251e35f497593bb0e9a341c9dc8c4096eb4efc01e84cb1ae24a3c6be92eb06de13e427d8d790b6e35945ba8b59220610dc6a74b759ae2133c6b292dd16b62d3c5ba843723320efc6a7811500454b7626d8c7909ba1b0494f92dca78f1bec26d53c596462c6c59093c38df642529ddc393277e133c9dd53c1808e0dda9dfd3c1277e34729e0c3cd27814efe9e193bf18814f0e1ed93c0a77f025c9df81a91ae2)) (q (ReplayFast.packedGroup 6 0x15de23c8d58885f07cc86341c5899613345de8bad0bd62f44311845f12c630ec59e84751a7e110454d8c5c81db132c26680ed085e07145e0442f81da02fc1b280b7082210bc605844d0aee0df4578444da2ce188c989442f81da02fc208842f08c6117c0e591670b021bec2658cb1175e2d641be84030f8510be36184db21ae03b4262418da3f6464c1aa40eda19202fc1b280b7082212f437884db23ca160424d81cb01da424c60584630c4606341be8366831b133c2658af9170226bc4a38adf172a04a4175847717d103b626581bd036e1acc2668b09174626fc4628b6312b202a40c6873d0f16423a05fc4cb099a3104076844d178212f43788ba3085e26fc8f28013003a04544628959017e2d8c3e4c12901523052226cc41099a132c07681c58822063c37b8bbf0bd62e8a0c7d0c9099a132c58490d7137e063c39e878b19cd063e26584cd12b206f40db87e5174503b662087dd21920d9420884cf099606f40db8c0b06fa115c57c8b8101da32c48b386f723d207dc26d894705c626bc24d8129031d03b626584cf0fba10441b28c4118160df45c090c915f2105c0de81b7038a1acc25e86f1135e136c8f2849b116e2d344a380a90252063439f87410e7a1f242c8878b089a03b40ae83549817432426784cb1816072c0e681f708ca01d436983f317022be45ca8947135e300609484771801302e8b385810d861b143788465181632c2663c0a9256132c626784cb0aee2e02260c335098131062658a5895e3351c2208af0986f076c2334c259b2642da610c755162928d626784cd1469307645f8407174d2dce5b48b6b0bd62d5a2bbc4cf099615da5b8cb710bd62dca33acb2d0bd62cba338c6710cea1422602c5a320f5300617b8be98d7606dc0e086b321152cfe06b83f295e3319454dc03d06d928d65bf8b8d0bd62e3a445c8cb0bd623223eec0b706cd1f5e3aa8d068f872ccc5a085eb167d1ede00a802102711c4644588708d132d542f58b528aef2e542f58b96896709444cf4365816e0d94209c36f06ce0ece01b83a886cb104434485b7099e13341b283b30aee0f5c2408d3f073e18f4221840b0fae11ea1d9c365016e0ecc1d1839f0e610ece34485b7016e104426783b3096634fc685913318ba110420e87bf0f66102c20983db01ca30cc0d685418076025c05f44b3816e10442598447087244cc62b44b3882218f434485b70a1e02dc25987d30fb21f543de8803104610742a084eb226617dc1528c568aef35546a1839f08721f721b2c4110d1216dc28780b7099e1c441cf87c308161edc3ec84b308862edc1b2857718090d96208850f0d1216dc388839f099e1f0c20583b30f6e1f6425984430ada02dc8208a3506ca309251ac4cb099a122c54d8b632266331a3e1c68907b60f5c2db8711073e0ecc208850f016e1f0c61b8c2509160d9c59a8c1d053630823e1c0b720811c4634480b70e220f6c8208c328e2302dc3888731976e3002388c4110d12143c1d185768d13104428780b70f861cc4344836f23524a3c0128037186630545f282a50c7a111c0ac871100e2002490946898d1202dc92646898e624a3c34447d78f6a1f5a249c55b0aba124a3eecd551a8612cc51a841c8d131f0c3988c411962028c05b841106de456c0088af1079e1a2467280eb015630045f484b30f2a1d543ee4ce5899a33941be8ba5272222fa672c4cf170622d459891711a16313e31e8b868d130f3c0088ce501d61a245988d0b088e313a344ccb5014613341be8a55099613349c888c5099a12e425b889911961adc0de81b70d66133444981290d113396600844717d12bc620886b7099606dc2668cc716ca2d5c5b190c9196a2bc425b917b16d5331e26784cb06fa2d3c5a58b4d196a12dc5aa85eb16a632ee37b8b7a996b31842238d549963104426784cd07b2456c64d8b5721e62d2a64dc44308923172637c55d0a11310605b83a906cd1036206879b8f6a1e6a398c7c3016e1044266913318d2357c31e844708f61f743aa836f004a1cc261fc5c50db9023e26784cb011e155c1bd4c3b899e132c2668bbd06fa2e42604c58d168b1bc48f247c3816e1eee1c98366816f02dc25ac4b51ab20e842378c088c2b1bc426d44b5873e0e8c1c991a118010dde1c99172816f104405b86150a160ddc25a87bb0b6e0ecc3e1918f24ba0a541528b45178b06b46514b45997640fc62747c3896a16dc1d983770076142c26787530e9a1ee483084130a96039431e8c111a151eee2db83b30f8600ec2678d0f012e1eec3a987b9217a104a3ddd18f054a310463045778b6e133c20587bb0f661ee43aa880b100a463c2a585450bda13a42bb43b3899e0f341d9840b0f4b1ecc3d247c38b6e133c1eb868308161ecc3dc880b100a15dc2748a6a8c2b104405b86150f860ddc5a28b518df647cc8874b45882202dc30a87c30c7a146c5e28b9916a22d125e2c4cf099a2e2c5e28c2d8b462fd637a85c896a3104405b86150f8618f425a83770a3613dc2678b51074e2e645cd85a3217217240ed91f497331bd45bdc6230c9d2d4626783a906fa41745a783cd17e91f0e05b84110c7a12d42db837709ea133c26687c316a22d0c5e190f317312d4601d917307522d444c3917122ce1bdc0e681f70c9e02fc6398623012e489a5a8c4cf099a2e748798bc88f8702dc208863d096a) (ReplayFast.packedGroup 6 0x9f452543758a32161a13ec27d017e1334523427d8b02072c0e68739096a435c864827d09b6126c05f899915de113458e427d817e02dc26584c90b0247940e581cd039e230428e8674817f02fc05b86a709b616aa0c7c4cb099a2c2417b8958817f02dc0c7863306ca182c2ea85d90bae172c5f9860f052a132c26484cd017e1b743688be117ba043421287c70eea09f415f82b717bd02fe2d580bf016e063c31983650c1617642eb8581039212641f383b306e902fe05f84cb099a294a322c0b718d20f6c9248c1488cf119c422879306ad063e0c785ab817e133452a44678d0e12a45b2418f817e02dc2f386b7099606f40db86b3099a0dd42c090c909b6435c8f281cd039e126c1f58467031e256458489bf118a2f043028b6315a202a40cac2f10329119e24d80bf016e179c35b81bd0d66133425b864508ce24ec46d8893235a47ea233c0bf016e179c35b81bd036e1acc266846710b226944c88899080e483c4e1898d0b4642e42ff85aa8c8b02dc26484cd16d6221c46584071796168c85c93a10b5741ec1bf84270b91119e2f3836c87d72efc4af89c5096e0db45e6418d8c46420a05fc18d188202fc1c2c1cd0b01063605f81cd0b0202fc1f583850b56119c1f6848b077a18ac31181e1099202dc9d086450a3a0632322c6890d7a1eda1aac355106a19123dbc0b70a3a1f0a35ec88d08ee215a344c0b71aaa0f649248c328b570fac05f838508ce0fb41de862b0c46078426480b72742035c1b2860b0a122b7443c885310ae216c3db93410f91124659088af080e2d0a233c6cb08ae03b21c2c0d703c2076c26486dd08ce0e141be85ab06ca19c2233c46709220fb22d5c87910e2101442943eb8da602fc0ed83eb08c915de00a84fb06dd1046452840714bd0ed615890a486db12b48d687e4817f02dc26584cd017e104436985a70b4616bc1b685cb0bb6176445b846306fa0f9c0e58581167a2f3c4b1840308ea342c69f8cc1021a10943e087a7011e0ed465592d318650db636985a7016e4b641be851d06da00548b6451f86fa123628e8366884f146463740bf817e10461f9837d06eb0d941b3418d8bb2122c28484db10f102fe05b851d016e06342ec85a70b5602fc28443658a3a02da0c6c6d30aee22da05fc01506dd02de20880b706ca22240c683750d7a16040e781cd039602fc8f2851f016e132433a848d10ee109a33ac851084f140433a86d317fa109c23146758ce21b7483d8627077a1422246c18d06ea1af42c081cd09b6126c86b851f2192101c202848d089a2bbc8d58b04891b26648d589bc889b06f43598cc6831b0dd435e84db0936435c8f290c9099e06f4359818d15ee26ac45a8cc7169506361ba86bd0b02072c05f84db096e126c86b91e50a3e43241b28411099e1134641807511161a240c68aff174226dc600894c831b133c0de81b70d6617ac57e89b512962b84175818c889b22ec20880b7017e0dd435e84db110616040e781cb039212dc8f2851f099e1324226848d1116101433a910b10ea19c424c842708ae22f243ac87f0bd62202246cb990a3d11362c081cf09b612dc26784c90d1221d4311844d091a109c45ed1170db922ee1ba86bd017e136c25b91e50a3e10442678b7b11161a2420388bc9107122c8998af08d7b0dd444186f10df643241b286bd099e06dc45d8af717122e145a5856f26b522ee26783750de2220c52284cf08220dd437b86f111061a2437d88bd21920d9445d48bd973e17ac5ce48bb8d7a133c0db85eb0ade4d6c57e488b917a17ac45d48838a3e02dc1b387dd8d8a1b0c9ac450189fe14041c287c28a3f0dd405f80b70822133c266851f0fba1b1437b86fb0de22e345e68bc916d2101c2b788c903f60fc426e848b2482352c92a8d5e8fbb0dd426d849b21ae479486481bd0d6613345c888bf13722d5c6638b008a3f0dd405f80b70822133c26687dd110617ac28f84db0b0212dc0e68b8f16b241ea28fc411110617ac3ee8375017e02dc26784cd0df61bc45c78b6b0a3e2d641f84883899e13345bf83750fba0d9405b84cd16ae220c37d86f1174e2eac203856f117e0fc49208d74910713348648b01037a06dc35984db23ca435c24d88bf137202a44a782f723291f763198375017e104426686c509b6479425b8b73146a168c60e851f8c6617ac445840717950dd656f87dd017e02dc2668b9106ea147c2668ba5084e220c3e1437595be1f741b28b9108220dd426683a90a3f0df45d243758726133c26683a7239633dc6a3841d0f7e1e641ba880d0a3e457464b4b91882202dc1b2888896b30dbc01e8c9b196a122c578caf1088e110469f4af198ba10e462b43b387660dba56fc4cf016e0d945c1841111133564223913318c905f60be80228f872ff41f683f3077a076c9d185088aef1b341f381c5a3e2118a076c1d507d2126205fc4cf0996133405f80ed177a2e4445b8c3b167a15dc0e280d7119a10145b6457781da132c05f84cd177a133c5c888b718760d9436986c50c9e1f0a0e2c0ed099602fc2668bbd099e2e4445b8c3b167a0e140e2888906ca02dc83d857708c61b0c31385090aba2db420185c9179d15de2658889099a2ef42678b91070a30ec59e84c903ba117486889630aee2f4245bc46108be076c36983f2838b132c07680bf016e10440e28bd28f87132c5e88b3d12c6))) (q (q (ReplayFast.packedGroup 6 0x77c28884d109ae0e8c09a87a30802101c5a7404980923164688830b09a2135c69683e3153904d60248c591a220c2c01f85450ffe201c3cb8755041633b40008c07257e33d43f183e31a59048e2008a9c8097005c63b4049868a301c61c92bf19ea012468891511ade341c3a69061122233f46964049809214444884049987202341a28c07257e33d41af802f0616082c3a985f307ce1c3c026804b086a01246b9404b82462442024c3eb061600bc1058751102a1d4c397874b0f7a41bc046835f17c6134426484d707ce0a943879213026a17e448e804d009601240f381870e8e071c3c1877d058635446618837257643946a28caf08420c541b98ae6886b1d4c95f8cf506be17cc1f3870f009a07621a2cc39068a35cc28b84351a220c2c017820b0ea61c8c6598caf22a235bc3fa8d2c886b0d146b98517187202341b08435005e0c2c105874b0e020f9c2f94345868a10d626a84d7008a011c6a4434598720d143cf8d11079e34b21a2cc39086a34446598caf011614748bc8d4506c60d1408283e7021a119c631443598720d84046834507ce10d2233ccc3007a30f42ed82b3027e0cb43094345805e0c2c3848721068910d62f98c38868b02cc0758d2c86170c2c4888d2d073e355a185cd2d061645e46a283451ade09141208c39195e0254233843518c6301c6ab81590876497a233cc591a2245e46a284d509ae4afc68f8cf51aae069c1f1845118c610ec5bf4345861645e46a28363235230e4017823f195e32cc2af870b1a2216cc48881d90be60234288803f0a8a0f9c3ff84d90e010c2e6b9830b195e090411f8d6f18720d1414a82a50536429c6314345995e134c4098d110aae0d846968d7307d6145c6238345180e00ac25a43459ae61b1c26886d509ae03f41d38cf51222355c32783e30c7a474c5a9430b9ae632cc6888467092230e4122808d1ade157c152803107ce0fac28b8c9f196634441b0876d0e020c2c1a28c9309b301340228d5a86170c2c18a827f198512466b98467054a0f9c6598d1106c20fac28b809509b2330c28084911895140615280310a2e327a26cc095054a00c46598d1106c20fac28b83150476153425ac4910e92327a248c03f1221121e28b8c8a88cf318c2f98c3908bf025401c90be87cf042408383e687d717442e783e799864aec6a243bd821211041b6c5cf08450d9628d924086ab144467691851e490716381820a8383263c47d41bd8c46117a0c0c6af0d5a106422984870fc21f3205bc34d0b5a1b72034c365016e0d5403480bf884a147426e84db03921bdc91f83bc80d30d941aa844d00d2133c26680bf07d626b205fc0b70a3a0d941aa836f002201a405f858103021b0c36085030bb20f140e240bf816e14741b2835506de00dc00a8011091a492424d9131089a109403485e70d6e133c26481bd036e1acc0e481cb039e07ec26c910b017e0db40e083e686db19c459884990bb249b428486230ab21b7205fc8d91122253449b80a9017d0d5605b851d00d2133c265835524922d341b79131006e0db435181c1128d0db605b851d0d6606dc0de84cb099e1adc034836506de00dc8988b4d2492179c5cb836d22ce13844a3927303810db64a381f7135e0db45c04355899e01a4265836521922be405b85e70d6e06dc35984db128e1bdc37d86f1172a2e4c1aa8b9687d70d942128069016e179c35b84cf037a06dc35984cd07d5113625c8c7887cf0f9c4d144258de212dc26d43eb96fe2e3c1b6894487cf2d5449b836d16950ef624a86c109b506062c084dd22ce1a64305417d830205f21b2c069099e29020e0c64503820f6c5f28159186507066af8159181902fe8d7868680d302dc28e80bf06ca1f740e083e700d21b1428083eb0e2214241de907b01ae233c24843eb817e01a41f580b686cb0d9426681c1110a0f9c03480bf0d8a02dc5b283eb1786101c20188c71672035c8af43eb8dea1bbc305435585ee0d5492d92a4838302fc37886f703810f9e26583e714b10d5605b85e70d7606dc35985b706a90f9e05f86f107ce18cc0e0c069038202da1f3c0bf07d602fc1f386c509962f4437a935f179e2cf42018b6c87d7132c37b8a5c87cf132c2668bbd0dee2efa0e0c3650c15063e0fd84dc80d302fc03486ff0dee07041f3818e84fb1a1c8bb92a4831f13342658bbf161225640c784cd099609f423b8ba284fb02dc2f386bb036e1acc9534069838202dc2ec84f9017e1b1436184cb099a2ef413e837d167a118c4b1806909962eb423a873080d3132c0308069119a41049aa41c1816e176405f86c10d8613340e0849518fa074c1f5842508c61a245d289c10956350c21d913118c110961f580bf0d8202dc2ec81c1092a074c36184cd08c62d921f5c0bf0d8202dc2ec81c1092a072426e41c1817e02dc34c86b7036e1acc26683e703820fac5e38ba50bce1bf42338b0a81db0fb4076907a87d713345e18bc7174a176427c850316ca161c2b7844c838302fc05b86990df61bdc37f83e70a0613e42c384b9016e17642f386b7099606f40db81c10d66133421283eb089a12d44ae8b0d16ce270c23b82f720d912d605b85b70bb244c46328d590876351a226cd5f1a9644c421d8c68884b183c2668bab17522e9c5808b57129e15bc17b82b719bd0f9e05f80b70bb21b14361851f04fb30dc1f940bf817e) (ReplayFast.packedGroup 6 0xbf23beca6505ea27d23bac91505ca24aa3acd01d06863e023a3cabb12360bc456d4731a0c20b0a390c1ab027d1c46298862307211c3e31184628e130234059470587f62902068c0d701a20f12381c43b0f891bfe496825c8dbf45c403d43678b464ce2033c36900ce0d9a35dc0d71809194e3178ace8ad3149c94144178c96182a109c09f0ad208e2032c5e1086500b61ed83dd07aa00b40328f7f0a1a0e4c7be8eab1eea44cc89884f91f063dec31e8d070ea21d3440a90610a9615bc4278439256a3de2032d2eb1d5500b61ed83d507ba0194009801d06de13dc01684170d7504c61528de0805b019400983690726084c1ed8f7b1ef23dfc0ac843b00590196329821307b604c403283931ef605640168f7e8d7b1474309406584260184090856d01460d9c246836900ca3e147c381590dfd04c635e813107b60f5436f46ff874a00b235ec3db07ba3df2329c65302620f6c1ea83dd08761af47be86dfa1463dd235ec3db1ef104c61ed83d507ba140c27c836f0022194c098843b0d773df47ba8c9d1ef1194e1ed8f7a82630f6c7bf821302b213e41b38393005b1434016824519da1d4c8cb872f0e3602a403880090261084e09083db07aa0f7410986531b960e4c1ed8037074e3dfc7bd8f6f20a6145429288491f0642dc31e87510e9a205483087590bf5194e6e580371ef6414c2238f828aff1764851421386ce46841b484f71b9e37240088067193a3732103d1d92149078611a80db2759077627b85030c25073e0f08d53039e35741038c31246a32a41208515042607741a48347066e0ce40d3867d18b600c4105874f216215fc1eb8d2483c3081c61881ad03c1081e0e78d5d040e32a404582450ca600bc35d87530e4602d41ed8d248d77073c6838d5c840f073c6ae8245005e1454109865303ba0d241a6834717da342419c808d07aa19f48c541cf83ba48340ee81cf0dbe354a0e7cd63040e077436481cf0936137c5379233195208fc8d48c308ca707741a483472545084e1a4834d0aaa154c6548bed1a11081e0ee834906961aea0f0c1dd068e0d2419b41dd840e32fc0ee81e10d92073c0eb834b0dae0d1c10982a90ca5084e1038cbf06920d2c28e85db230e0a4a103c6d103ba07840e781d7040e0ad466b82bf0426357435e8245048230c491a8ca884271b440e781d703ba078410382b519ae0afc15c8d630a2e0a5435e923319521b4411f8c31034e311c061839301ca03f49958bfe840f1bfc61882131aba146c9198ca9047e081c1b08d090aba163c43786a91a4a0f646a942078dfe30c41098d5d246632a411f808b0a36316c0838031052a1b441038bff006e1c1415b8d630f2a1d2c380804d190e33ba109c6ff1862316c01882950da20d241a690b7048a14543a5870319522fb411b82351a12153404383610e0a084c15b8d628e070a5437f8c31216e1d2c28a824518b600c4368808b0aaa1c1415b8d6310be084a37fcc5b00620a543818705056e358c3ca85170e961d4440a86ff0ba248d4654803b0da220fc2aa8d53035a44740628d09010e0d8410947058da207740f081cf03ae0d2c66b82bf13911c0e91a8ca904821bfe8d48d5c8ca7335c32988388dbf1aa491146bd86962722109c76d0ba2041c3a48701042641f235dc2a50536316c8da8cbe8d3307649d0468989aa4622343c0ad256119262e781092461117612b908087e311741c843bb812e0fc436291e4836b0e9c90a40f384a21c141dd40ef81de06d407945c18dce1e343c7882f10321704324467592ca24fc1fc89488c8b1b940b784a7256117ce31482df05c20a1418445aba28a05b48e145878dc64d322abc4f509fe184a28fc221043e13f46f24501846a026499742fd85fa189432b44918a2a124226cc10d2769119e2ae83c6886b07bc3234421924a2b5c1738abe842b4b240f241f78a0a13ec2c74171889a07dc2c086c3006e08540b841df83be272a1f5ca3b0a7e28e210ad1a106de0e9c27c92d882e347cc25e858d02e102be017820f245202ba0b8d1a1074e468401b81f70b021b2436286c30dbe31e486491f3089a459c25e84d1167e01dc24d83b30a3a142c27b84f909f605cc1e0842d01fa05c4134824901aa0794187934501ea0c2418382cb058e0a5415e83eb1d0a408c78f8f8d021a00bc10a43eb886a119c21084911cfa0fac7434491805e0914612446796ba2a4221ad0131ce6400c12283eb13a50c3e18793971fd60f54739430fa0223a141e78ff682e303e421a846703ca0c3c1718309065205c424884d908d211dc4b044d9975611c44ab44918922291c2388927123e25449a8894289930eb4244449188d211dc2f58959200225120b8c43508ce26740b88491099247fc8bb835289932f34235896a861f09a421a846715c643b441c899d20920284114825104620b6c1398171092229a4576830e89232bac2358922861f4c8c1874171970e2eec5d8817115d1119e2488467096a2a7c2388908896b15cc2ba8bb889232ac4557857517b5119e234847712c215d44854435886a119c5b4846b1281119e2348477127510d649c8b5708e22d7a210cff11ff20fae5b9841916e10f9e12e826886e70d2c0a5929b0c4a0b721a2c28305b10c2e28a928b1a0d0b0e293854483bf0d3c48141878aaa15fa09ac08b0e01012669689110616012467a92bf180e)) (q (ReplayFast.packedGroup 6 0xfc4d64989807e48222acc03f0ab1019601f80648d2700fc34947c1807e1f0210ac03f0429244601f91a68a0300fc28040b7807e02da1b9c03f06e522c601f93348bc300fc2f0484b807e4e82113c03f044d1f2e01f93a88e2700fc61745df807e177a002c03f00091c2e01f91c68dbb00fc8e746d9807e3e7208ec03f02391b5601f91a48d8f00fc4c445f7807e4332278c03f1f75135e01f8aa689ab00fc42544d3807e4342268c03f2111043e01f810e822300fc08844c1807e1b720f2c03f03c90ede47c93691495090e1cb83e3008e440c20740b38a1e418c2fb404989de13ac1db800706f100fe059803722561b1c38586d50c9e2b14488803f048634f431e89f7136e012426884d3098212fa121c03f0d8e1c2c36a864f1222134426b82430b6e35fc31e939516ed090e01f86c70e161b5432786d90b92134426a8bd4807f02cc488803f0db21b1c2e492bf0e16134c26b87131ace33cc6a08d611a520d7c2e785b70f9634346598c59078232b461a854d048613c2404d23918cd14ae01980fd21660302278d207101213c20f1d0b7005e48e20ecc52b0e910746839895a816726dc02481e303a2076405992c1020502ce6948a35180600ac56284d309ae2b3c56d8c3501d622c46868cb322a20f0c4908d61010e02cc91490b6916303ac5678ac5136e012426b8d7b1162359c1f185172656323a56dc9b725820122567c9b700922b3c9608c34959f134c26b83db079e35848698d0c955f1d348309280946b0e4c4888a351a51076656d81d912220e7c5fd41d9959e304c5578ac50c6624440ec803f111a27ac4038beb0eaa2b82567c6c709a2135436a85e7159d2b8656289b700924b049478be7216e303a56dcadb155d2b7e1ac830695b718cc56d8ac5122200fc0158c8c95b70e944884ad78c6641aa568c4ff0c212b3e32782a6958b0a544db8049225e305c562870b0d8e1b543278aae958b1c2c1528d668e1726dc6bd80488c1b18343854abb80560114038472182261c82558c1ab19912abe26884d5054d1c1e15787068be319f42f841878482061a54fc4510fae32449024a9d85ce2b62529c00f044928d61d18395146a300a3ebc45110190db63eb87a080174ec4005836c948b145c14d9378946b31c467949a5934a2e0a4fdc14712a527ae0188c8c9393004400e813c92c707bc4b149b7936e134451b49c596da2de424f8b5a9387140c27c858a93731a942c649b793724af44db83d3079646a461549b7936e34141ec91a9184d26f653185ed14c126e695e89b7936e0f5c1e88d04936f346c1e58d38908312dc88a43b5856e0ed20dcc8430f0e21043e781b8936b0fe45be49ad8b8e30fa4d5ce91047e3d824d2c4011765268e01991a2933b181c2ff8508933323e453084771495264613288388c93069404242b382260acc09e42a38546055c3244785a3021e1489a498f9cbe0a6c721498d854a3aa24b5c20504060a5c795496199da1d2c3a6904d20c23f1c15e896092c7051c6bb48c58b6623124b0d21b0a8d257e956864e80b3017402c495d81521caa3d6d1a5035d1c9e0b981ae875b032c0f880ab22ea0eb4358c0f10d621eb4393490f8b32243a4acc0df0045255e3728575259525464cf8fb72749253e20088a48857025c01d80c11946146c2ae858f0856162a099c001001204ca4a6c1090845065e049819692971b8c2b791b6928f1b4c36286508a9704ac178846b028e4b541a84549807a2aca271c54b09c61522296c52d264915f6341857c815f08fc05748898ba22222010c021002a04f24a2c7a317e91dce3b987b9081d250e77d823f1c5d05960f781649283194c183493f8c463f3a34cc6d10d311fae01887ea850f05ec143493b857244ba1f8c53107e124e6288841a868b052c1a245078c3e141a495c06918a5249e0348bf8924b01a4699492380d234aa48fc06919a924760348c28923701a469b491580d2340a485c0691a4124260348d3a920701a467448db80d2349a06ec57701b90a76174829c919f3f7c59f419583de0652465c39d25c523262239026918f035c83d48c5849209ba460c069194d22fe0348cbc8627198c37291ff062645ea45ec1eb22f522ee66c8336916f033c19b44df8dee137a45ac6e30ae21a1241ac6e3106922be2d4825c8d1b220432a862506011a2e34686ad0d152266115859b220a16ea143c2870641224e1288268911b149c28885469117188429b45d3a016174c7c1488985362472443c7dd21292216375913691073efc1208f3291031bd4327487f961e377a43cc6ed26b91dfe6c28eac88331dfc3a641b98832114c0dc90d88d0f05bc2528686862706c4189487783de4cea3bcc57122f50b068eb8779058121d611f8e5690e33ce411f8e5e906f470441b486f848a395a42dc62505b5216615f84d90ede415442848578a2a154c8f0820e90a700ac28a928b04152146295934e908b0d3c138483f859a089241ac57123fd1a760e6825c8d271a7434986dc8feb181c32a47e585020c223f1c5310c46491a3f0c5a315c91f3617882e713f51c3e1c1927b0e1d15662ac855b0db91f2617a89ea8f8b18bc63a47c38bb2184a3e0c2d125851dd637686568c1b13dc306411f8ca6047c84947478e8e1dd417582e715891ede2ec84328f471b4c36286568f3f17f430185088f27428481842fd8df2) (ReplayFast.packedGroup 6 0xc3c3cd8f1e8eb340645ef87591db130ae61880f90202098c13286c90dea1bec6198c2b09e63e8441c8b4702a60a9c7f04c2b9862098c1328cd10dea1bec11c85b318561d945e78839190630f2615c0f902021b240728b4703a630d40a98c2b187b0a9c7fb8fbf07c623c452182f7142930d641c8b971f662a046144c318df61bd4668826504c616cc61a8c03042630c461dc309056a0aa415b8307057a09147328e151c8a39a41a18e6298071bd437d8c02986303942d9826304ca1b2437a86fb19a208e408080f9186a091418482b505520adc61b8b47180730c45f348658dea1b0c132886517ce4b146014c3995c60cea61bc307057a0b2c0a98c3718720f341878e471cde39b41a18e1698730a9c735879b1c5530de73b8e191c9239ec1a18bde986b08e46198c2f186a09147284c359072091464182a71cc530ce1098bcf107230c65f48920985f0d7c0728c2f17b22a041228e531cb62bb42a983e30a4a0122617c8391906091461582a71cd60f8c5204c2b854e2f7a614cfb31f521e6c7864c278a1a4312612c4f509fe182a611ce2d0f3639b260ad0c51c7d08e611c876509e60e546db8241048a305211cc23917d630769328c1d1fca0e8c6f34c1d872a0e5c7044beb848a2fac60e8d95072a362a60ec3a3072e39925f5cbeb25ce363a60bc2390eca36dc1ca84f284730e4c8a9823909ee446a60ac76509e60e5471f42a380520a8a609cdbb07c636e23d2c3e3081e1e9490e4c0f9b6a379c3cd8dee844f08041134c0d81720cea605c3cd0f352f166dd8bc51b81301e82483068f37256c1f1879a980b0cf419d82a91745300e8a990491711300607e8dc497ff0a8466e4bfb848236f25fcc2411b712fb6175886097d709147304be999060a9a5f3c26517cb26441838bce97c70f8c3af87a5081d2f865b3824516452f7e80882451ce52f766cb83cf1bdd2a068f78a8097b736241228dde97b339545e9c2451f652f4611a81550a010bce47288eb05e623f24fcc9f911fe0bd45344bcfa73209141208e3290df21bc7df4bcd8436008a5e5c237046a13f49904bc98b0616143358b8e978f1a542ad858e962f06b45d444c997b22e6c5e88b170aea13220e8c1d125012dc614f82a11db52d9e5b88b669783026c86d4bbd862a0a342818bee8ce319c424c845709812ea619e8ba906752eee0f9833a977307cc0cd80bb0e262c222f9c2e10be61b2c8948b9c9763282c3318a628cef2ebc19e4673864219cc33b41978072065a5d7c28106752d1e5a3850097574e743274ba985520c823f1c7e307e52e9e05c91909743159c5d04ba38cf246c24d1c03321ea268a458c8b10189055600b815497430c7411b4b9f8bc210c25cec321067526de37c89b6972f2a9c10f41af83e606ba5b4c69716d12e5696b842c9727160c3778b918b0a1a545c7cb5f09812e36365831905b905de19c828902ed22de45b833a96e70d34260862f16e52e2616f82e1170f0aa41844b85930e1e8c4ce830096a72d4c75e4b818dda1f2a59ec5a50aee0d3437a939d09812a7626b822492530b3426046d5821e1b52344cac3153a24a2315c6890c561422585cb03125211ac5854ad995b22cf458b4b7d8a36368a5bdc5a50aee0d342c28afe8f3f1e7c4a346778cee14225b9c34d0a5a430a591cb231b56056c7024793a1da1e4a5b8d0eb1b02056c6c84b6b823a10c25b4c6a109812d9e8758d8896cb395c31e8e5a96c7111c31f902a871b14b41c64b5f8c5a18a42844b5d8482370a5acc1a30bed2d5637685770c9602dc3cf4b5385323daa5a6c64b0c9a13020aac01d02a9058e23b812b02c51ed638581a303321ed25a3c31b03c92d0e34a869f09812cf617789289673033c98540c7818e163a598d39d0ca121e696f8e548d271564349858e817b1b2c43c4093812602f241fc533107d2c8e0ae81571dcd2c866df81571d41177e10886d10bbe0b4c2ac8508963b02448934b0f9b8618fc6e34227812e0f1406284fd215e089a0cec09303392c3631781531162477a215c42b24dd089e10886d103ca41241134b09844a05cc82481e48f631b2c36086508093103c3d8879720ee01243a44b058b664a023cdc79b081d2c0614f92128f6b05540f247718f6a1dc257fd39d09a52bf601d80c095f3212c2844af7808a149c9424af182e60792577c0ff01ee07923e1c51d0f852bb628885151d192bae87492628d5719ac3554ae98a2e308a230c15108c11c2601787089597466423d41e3848a078a3fbd01305363dea38fd263026a1c7a367d0b7188a1b3a3d3d0131da6400c7398ae920210ff65638acb07fa2b52279c4f31cce08fc7a044f38482091471a4485811a078a005c5130aa60d8424285cf0fee13cc3d3906900152ba6084813095cf2b9c14f82971d552b9e75b82991ec92b9614c829f1ecd2b8e0bf817b00452b860f986dc816300d408782b51512008c0c2808701612b6e18a9064959f037412e4ac584a2084a553c05b00ae07922d3c1d5215e411c2d383f2951b143c825414d88c6053409e4a89806a134251ac09b03c926de31292e48ed3175c5448a830ade2a322ebd1b3164615d45a34565878a0f0c2b284948bab146495681dd0baa175c4d68588823f188c32b40598c5e054c3b4811f0046479c0bf81e4807f00fc02c49a3807e268a296c03f0a591eb601f87ac935b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fe1228aed044e04fc11c8c0b1806363211ccc031b1d089e73b822704430f34736413f9806360a058c0030b92167c36d82630b66039408080f9120a04fc60b82211fca399c7ec8f0f09e6149c288802f0406084c99885451f9a005c402880725d20f3c39187551ee221ec14c82971d8a02c47d042218006172411c850b0da6195c11082b70c9d0886369865718a245c4110450b827e08e46db82630006172460b89050b66142c57686dc8a17098c00185c9120a04fc60b82391b6e16cc288823f0a163bea11cc0030b9200dc369823920a6193a11cc2630006172409f8c170472098c00185c904261b6c09f8c1704ca16cc8f98758847316cc131859f120a4cc404387010426168436982650ee608e45404773920a16cc072934518511dc66198e8c8e030d7c73c90191e36144401792e9009a4a047c087ff100e4134380875510a209dc43d46dd9c5e142e94087ff209a214415e8be6827f098c00185c901f204042d0859f0db6099409f84f304064cc404d81e50a1645c45c28153048a0edc731450b8006172409f84f304c6167c2d086d304ca30ec1228e5104734ba49888838827f47cc00185c9027e00dc36990531101089e6118e76827f098c00185c9120a334413285b30472089c3b2813f06120ad415b82ed048a09047078e4119fa46143f542ed8482091471f422781f2040436d80e504264cc4617809b061209140f28307058e0adc15a8c368443248464183b6827f2f3c41c8f591c45000e668826504c616cc36186c10d921bbc37a800301fa04fc11382211bce3f9460e80e50056144457b8f0f14ee2bbc01d8a8a8443089c7d082ed1bce3f9460e80ff01ee0394015851115ee3c3c01d822115162bbc5cb82d120920c846064221a5a6487c27e8220844f307407282270dba142c3b880e504851dc601d80e520323d746098ffd0f4a0f2c5458b17206d142e60e8243008e30747e187710a1641023b8cd4d0eba3bac14a919e8dbb089c60e80e51bf63714704803b0dba21fc6098def0f4a0f2c5458b171c0d1b7628892810ffe201c3cb8755127236ac0d38ca3067a37bc14a83e320ce0832113c0ff01ee080c04a921f044e1dc401d8c070dba03123b8d2d309fa487c04a8c1d01ca00ec5f488391f86090e2888c02844f487c96984fd012a080c07f80f70076245c6ef8be9107104fe00180fd0dea1b243618cd104ca098c2d9813f0ee61dc45fc803b01fe03dc07282410a2a00ac79f8f3d15ee3bcc1138f3b079a2a2c577934514ee3cb209fc5b304c6099466886c30d821b2437786f50df6000c07e87730ee2039409f8c1316ba090428a8c0300563d1c1218f4e96bb2fec5e28b5c982700ec545905d15de14145ee4bc58a4a1434120804907562f141eb8a3680930d7c6dd8c130aa60f340244bff84823d3a5eec1d3175202e4587c0bb180d29de1658306827f1dcc3b880ff01ee039409f4861821e29da176c86310da4c241768860827f090428a813f008e300c79a8bff0eba3d7c14a860e827f14541208bfb10fe370c940880700761d5449c8d9d034e043c09f8ca30572304c5878a428ee71dc407f80f717ba1dca601c02b21892f7604a820301fe03dc01d8917980e2d1a3b9d2d309fa487c04a80e5044200ec5f488390ee63c047cf8dd50a2a1f060158af6844308843e093108ee74b4c27e921f012a039428a803b17d208843b992810ffe1e5c41c89170056309a48bc213122e375c4ad8dae922f20e46ec477384261dcc023891717b92fa610193110f8245aa48bc02b008e337448b82431f4d2f761018fb1168e337482489168ee7084c1018ded1bf22d1c1e6879b209246f46d94771872600ec207930125a5103e20782411b723cfc1d18f3c881f09042078397073a3d3a207d38d17f5000e37a86ef04ca098c2d980e504722fa46018003187e4d5436480e5081e3f946f3851124d62eec1838f71057a0c241e482951fd230ac3ae440f81ca103c7468c351b2d103e10980e5188a0c1c16282bd06120a543b9939f20323ff47c983cf07c60ad415b840f1dd61dc481d4773852a37ec6f78bdd1ba20ad415b83e31b561dcc70647718ee237fa622cc0f186a4064619cffd1e420f3c3cd4c0f9bf62f74607400398062fa413182650dde1bd411c85b301ca000c6194c41856a0c22001d3550472000c36480e5048a362c5dd802b1c8a0c1c15e830907920a547348cdd185700246a8400384720c1c36480028ee71dcc6ff4003848a0af40728309052a000c0238cdc80070c2410993551b1e36546c683c917760ad40018d991b0e4dac6c04c0397d2098c13286c30d921bbc37a82390b6603946018c2b187f36dc2798c3d986a1dfa615c0e5187a4d546154c3d9f42377c7e18c358a2249ac8624c0397d2098c13286c30d921bbc37a82390b6603946018c3389e630563bf824515da3052618c113055e04f25cec2af17393056120802b1829300e9aa80e50426300c615cbbb1a01090e1e6824297770c545dd850098072f6c5ec82451ca6394472d8aed000643125f4c26304ca1bd46188c2b17d2084c6db8be70612248415e834387920ad41548c03047e3a4470f83431c99300e7948f6106863a925f4cc2b1862098c13286c90dea1bec11c85b318061d641838be91fc11d6607c810101ca0c241838c83057a2d1c1e482b505520b2c3ac82a71fee) (ReplayFast.packedGroup 6 0x10bc164850a871f000c28d8bc709920d2c09f836b001e26b4316862f08da0e3c2f9cde31455142e1a58003001e053c2f9442f800649dc0fb8263133e3d6433886770722035c35d871303e610bc05c80bb0a151c4e19e833b05022e8c16c881326a919de1a5800f029e1e9416c87130ced19c686a91bf002e0e4202cc00310d601621e5c33d06762e341e545f38f4a1c4c2f944c984ca47cc09f830700061dc42e385c5132216cc07287c10726146c2c7855d0d761324368922317e2336c02282952011132633891a92526146c2c7855d178e2df40728fc5092e182c183875910e21dcc31e84c9146d19c693b92930a362f1c26086310b1e15740fb91a91f8a0ea433884be8f83456c001477184ca000c35491f710d6000c09f83070d5247dc35289910b6603943b883930f821b445f88cdb19c600ac28b8af68f8304fc00186950d5247dc18385c50dde1dc42c285830d4a26442d980e5135a18ac15387728f4b2a2c7e2477387260ea46ed8fc11f7a24b4287802b15ee3c223b8c30708e628ac4c893928eb33cd411f8e5a8e1f00dc85d470190ea3cca09fc003027e1b7603c912a8db73d5411f8e808a170d2c02c80232092142c0f2452f90c6215417b886c8a1705cc0bd833a869302840b9817f067504fe499800280b30d2c2e385c50b062e42024c34903c9000e024826300b21bd42e493070b42167c84a813f044e000c13286db0a16066c297450b8a161b7419c452f84ca000c1318049027e016437a90950b92167c2d093070a5d1b7632782b70f451b6e01d86cd0a5e06b482986b88a5f00ec45b8a8b0a171b3407f8aef007e0c841c8820502a62e12035c02b00d50d0e0d38b9d067904fe36486db0b910166132813f06120c1c02c8049044e098c001899f26de2e2402e83670b921b0437786fb10d62f7209fc13f0726016402480fd044e098c001899f04ca16cc07283430a5e20e47ac82df00ba0d9c2e486fb054e3814818850b1e3d14be43f937b1f86142e015851115ed0d0e1318003133e089c132834310723d6416f934500ba15d41b385c90dde288c53482f711fd0d0e02480fd04c6000c4cf813f072601642d980e510fe4d0c28687c126f504fe8b9804880b3012407f80f704c6000c91a805900ba2d1a02cc263009248d4101809525a613f407b919d00060e4402c80ff168d016601d81508093000c02486f5212a172402c80490dea172484a8633027e098c001899f0b6603949aa83430eca36dc3bf83a309c6201438d850b008a250a285c02b00dd0d0e2cf82032662005c99c8c430a5e2e6202cc5a10b3e1bd4131899f04ca040402a87e1267201e408f8b9900b213ec3e28239856e314202cc6db133a01645c24049827e0994024830706120af411c8db70686248211cc26500920c1c11382630006267c11c935517110746288932a8093089c1318003133e07447ac82df00ba0d9c2e486fb1c46089c1318003133e074416f804926a9074609f82630006267c13285b301ca2f944c88f0d1cba2f647e18511005e08e40e883a315ed089e3618de8827f098c001899f027e1b4c362859f0b42142c11386dd22e224843d1864f0a3a0adc62887c5076d1b769aa86d30db9089e2859355027e168c2cf86c50da6000c13182032662005c6219339044e193c297c51d0e1d089e2858263027e167c978810303f6000c98f93550da6267c1328227060e14ba285c13f00060e9c3f0413f8b921b0c37a813f26aa142c36ec2630006267c1328b8917c9142e09f93550b921bd437786c90d86098c001899f04ca142c13180030b921b0c37a86fb027e4d544cf82df0a5f26444cc886e8a172eec9b9440f89fa0e4209fc13f0b92000c11c83a7006e21921e5c281064108e60018049874e012209fc13f047236143b283a305d908e69aa83930b921bec37a86c304c6000c4cf826504261aec5e5822713220c1c9b6886e844f0b7c3f282e083a309944c8830717b504fe1c9800300aa02c601b80808093000c13182130d763a8c27e91648007098c2d980030b92168405880fd01ee03fc0248c1d027e3f946f386db01ca00ac2888af71e1e08049c2800f002e016c5dc88b0827f02c407e8049183a000c2e48263260e167c66885b301ca417409f81d10486074402390191ffa00ac3d283cb206e06b499693851e4201bc62a895a83a337ec7048def0a221e941e58e07035a4cb49c281d11b6904fe0728c0104863d72024c0030b92098c05880ff0db604fc00185c904c602c49838049136603f45fc840f0b660394286824100562bdc77940498b66098c66880030b92167c05880fd00921b6c07f813fa70a2a9c0078a8a80934c1c20780e5027e1434292905d048603945fd8241009104fe983840f01ca2ffc589905d0482302c7a340b1816204fc60e80030b92098c2d980e5044e3f947338de709e6009c288933115ee005c9c28f0e844f02c409f8c1d0006172413185b301ca089c9c2801726621dfc61a8db6844f30741138c3d183a089c1098c35181d089e80c8db704261dc209fc0b10006172413185b301ca2fac09f84f32662005c9c282270a1a091471387c11b15089e1228e64827f16cc1318265000617240588beb1f8a4d5436d86cd01ca04fc2979385001e005c38993310efe0bb445b83210502414481e8c26827f16cc13180b117d6039409f82131829)) (q (ReplayFast.packedGroup 6 0x1e403b810101f2421c04e81e5059609743628b3880eb0ad40a2807900ee040407c80fd00061c3c17d8269239615dc0aa8623037a01d497b81d3013e2ecc167816517721c9a167c623019e1bb433484c082cb269c5d44155800609a48e582fb00f201dc08080f90aee421c04e8bb303ca05541e2409d82fa02720a2c07901f203f4001814506120c048b8886b04d205943128b6e82cb202419c8b8d085d05163878baf028a059416780fd02e20c3c51b42cf860e320c0b882a682cb051418382a9175e01e403b810101f203f4001870f02ca09a439682cf099119d673b8245203113265a28bdf061e2a52167cc83168a0a9a0b2c145060e0aa407c807900ee040400182690e5a033c0a28307055203e438783ef175e01e403b800305c60184641871311262d1415382cf0936443457d867505c2050c0b242cf81fa2ebc00180f90e1e0fbc0a2830719062d14153830f00ee01e406787130cfa15dc15a82950202039417184c903ca0b3c8248b69010e3a040f1902c8993320c153830f112615dc1c980611782026c2a6802316ba047434b8b03099227ec5d24713800609a42bb8307020203e407e82e300c210bc12e81e5107e2e2c0c7890712420c3c389472d8aee2e7419d87730462301c0f243e788ee23d20a2c2b5052a03e438783ef175e01e403b810101fa000c1c9863322e20f9c19a857702e6051485480a1112604945eb8f1b2032245c76c414580f20f9c15a807701fa04042bb87270fd60cd417d917101f22ebc171815513e204740a291b90e5a12fa350c76513ad051603083b71242051453e43e780f2000c38783e7040609a4350862325ee08c45b7833a8d430f9c001822922e22bd407c870f07de2ebc07e82e3146e0c3c4d68b0b13ae0d443c587610ae6243c12389b08d2f453481a8ee70882408a1f3c3e703a603e45d780770d2e269c35c8ba88d2f45c400184c70d42033c34b8269153a09721f3c10101f2079403c807707ce080441f8b6f0ee50f9e00180f9130e0f9a5aece851d0639ac7318b5d1c552eee28b903a9773122c1e04bb389fa43f44574baf8e1e2e625cec57706761dcc19081e50d9a0b2c12e4b9b800616325ccc51b0765134e44584d2972f099c89e82709723000c1344b8f858e0c5c0f24b8d846241225c5cb690ee52dee1d78fb696e3180499c4247815a091a5aec5b70f3512660be8498920f241c64c4b39a3ca0a9a0d7c625035d27a630383b2834b06940cd81e4920f2f5433a83f9120e2e6a177c9f713d20bbc4724b318046219608b88648d931b5c36486568c9f189432742e591ce0b9447544d58d361352512cebb05323da2347c5190ab21a3c2c449ad935a2eca445c21d11150a3664e85032145046e99b85db0093046c08b804905190fae1f58a24962f047c1db4a0185ce2802589c9db15e3446447046518dda194224ac7c309292bae2aa8aea8f9328c451c84011141042e446851102150dd60ee837485e70bcc3e482f726291f263e48a2095c32e041804a9d8f962a7256ccfb7129d2b4e2358ad2957345041804a8b8ace158c5a649eb93d6084a53dc6b522f529de3768b3094eb0d2c5c749eba396421a4d9cbaf057526b64b2846b1785269e36586c10c9d1f962bb807b0fca14221e1c6ed0785253e52f894f14811d165fe83f28cf7079c09484ad0e8918a633d84d68c170b6c314860a9323004c87f4957819e2d0a4a9c81519090a8e22082a2875b0fec1d6490f87f2243a4a5c4a312ad06e624f81b88c8f07bc3234243873a090a3f0c55d0fc1251e2c18b7a82c70bd40b1494380062ce20c3c515030d2106251894a855b176c15643f18de2210202ec05d07e124ce24584f7078e007427c843289af084426b464788d2191a185c2450615246698491de922f149c4f5490788e22e2a482cb7123f922ee50e89f305e223e2458c4fd002e4202440ca4f142e0bdc479487f943a298417b88f884fb1b8413e4875a61245aa419c83315b11a26344886d90da244c172891890db0bac1788ab890cb046c0f2485794c623e45258a1d262e25f20c9d19303251b96372925b1061118e0a88462890b0f54242462b8c5613021e1d39d17561a3c260409d813a0f0a409caa72101202619e8ae106711fae0f980f900ee01e457847e580a6222a3f0c51b0b1e0dac336801108cd0d4e37483528f8b00ec0ce47c191760cf23d2c02f101110d64e589db11c2275421a89d28ee705cc61c4003800647cc4eb45a18a4e49622cfc59f0b4226744a344d78da2135a33bc19b15dd051633b890d028a29d235dc36110ad067e0cf86bb03c9152e0f7854a8ee345c44eb46bb82861aea389c9071526051c3894759813a008a389c90702ca29ea35dca7d0cef059448646718dca1a148bb91d4885f074c050904887230bdc53041af8696412401181e502360b8209fcfc5035d01660a28164800710bc00183910a36163c2ae86bb00b21bd409f85c5178e4274260915b0a360ea464a87108a1723e450e82eb13fd13260b2895288db043c09c442fa352000a1c8c0030d5247dc2c280590b061a9437a886b17550e3e5b68b5b0942269a164c23f1e990a2651b8a4b095625f2131ca59094a25f20fbc289067101668f984c900b2132409f838f04c607dc132c99f075107de001851b0b1e157435d8b7d03ee0d2c5e389ad0c5e18b413283a90722) (ReplayFast.packedGroup 6 0xbc40c180dd0bbe00e449081cf0b8a171c0ff86e5145508de6ed93931f5a395c075889e83ff15dc1d4851b0a6a24b44cf83831792449c9558fb68073060c06e85df046e0d9c1338257188e000c178818311064dc441c81ff043616940e7913d1bc61bbc7f98039076a054c3344367846e03741788261133e17ca11bc0dd000615dc11b82670b4a0e2c2e3851b15fa0e0c1b3438b81ba060c11b826704ae177c001857705e2073c441883903fe086c01d90f5161a07941b3904884cb40441208f4a846f098413240dd8b660bc40c180dd046e15841338249071a4e4c41c8f590b4a378c35c825d0b421b0c16f82db07160a0413445a18b4a1ae412e8f590aee168428d855f14ea2d7c3f082df1f6e0e2a1c6d3710719158614a832f0ac21b9613086fd0b420c8c8be86998d321af6739823f1e951a6634c823f1b7e0e8c7ab4699a6ae3a0a2d0c00317be425445c4561800616cc44f8975014e3a0c71585a11b2108de06e82f1046e099c623803b0ac10386070825c8ac3169412485b3044e0e349b888391bc61ae443a809504b90e366ed8f0927263ef42889070846f037400182f1039e060c37e832f18e6311c3d79095071a17ca06ec183052a0bc434c887f03060cbc06e82f1052a1a6411b928f11f22d9c2b08a3681bb0bc40c182950d32000c01d86bd04ce20e42d2834501ba0974364c09515f91af60018183065e030a35ccf5903b6430c31682de846f0bc449085b3030609841978323046e084c11a88f90a9a0c3c008801d02722d9c1858b228d330e4c2d98ddb1e123ef42d0c5110b42463a2efc25104ce0c8c11b88b104690d9e00b83a906ce2c721c1c3a9070624b42ef90a485e30bc44cc450784a2099c191921e85e30bc4283451f84a2147a318c4c10a5a18c234bc00f0f3900e610082af0072043c8528b1d00451a365af82da8ce3099c13880d504b919a60d289b28c9b069c994429390ca0a4a2fdc1a70beb00e45ba813901ee03fc08745bda35208fc5b344e78bf6139c2fa45079332141c0c18655076e188c32b86f9076a142a2b0c0ad12f9141e0c186550bce18141db86230cae1be452f88f91496298c50e857103de4cec3c586e5104a2ec434584ad065225f20c1c18311f10a765b28e5e83070a740c184bb85ea27ca0c1c18314c10a7614e85071bb6000c7d688a513e603ac72b8a4b025641fc75c429d853a275a088c0f702210a764f98183097627cc28385bd0306099c0e78a6111f2297c50e85610dce0d4c0f7878d105e0a744ff864d14aa18bc7ac889304b23ccc5a182411f7d19364b182a523ad16f6283818313e623e42b0833312fa049c09d8eb88ac3297c4f989bd14c63f042b8860d1f7d141e0c1899889a7134c47e82e911cd134e17a8a00873f1c1c5e7418393ae060c4f9437589c646148c74183873e0dd47e786250306134c7e786250c3e16cc1c98fbd1bb614442838267049241c48cd8f088a0f1bd436487a30caa158407a861286eb27cc87387a306ea141c5c084d385ca0d3c269450786ea22ec32a86c90f461be442586bc89a7134c47c43758306195436490e70f460dd437685070eea2e0431085610aee09c407a86a51f7e09047999107086a04947d64561866604ec75c8ae5064e26221bac375069a3efa0c1c9f313ae060c178c93f076d060e2de81830ac20bc447c45bd8dda2c5a0c1c8f90ac219548738182892b15c4528437586ea19520c1c5e714be2874531857103de4cec338878b176219844128a591a46060c24d84948ac31be458b42e58f9a0b92264c09504ab095499844739e6209047d9443597fa231a1d0c43513d90e7e1cf84c914560e7c2399392873f28ac2b093930ac20e7c1d283a11f610e7e6ee839f1bb10b2e1a382ca8acf15c42de44d385ce134c50e456193e623e417382f109a70bf44ff42f185e22872264c9f3097723e417a8a60886b23b417389fc87132194148434da2de3b0a167cbfd07d909be8e5826e80eb01d4165c34d04cf2e441334287926e02a446c4269a1e23eda03ac075234108463378b80813b0a647bf407580ea1c3c108800304ce02741e4421180ea0f24108826884773b9c14c8f8c842301d4387851d0c9a192c2bb821115160954449853715f1084603a851d04e215dc07c8211115e097436685ad21de2e149878b55133a0ce2108c0750c961934387851d04e215dc03b821127061a6411d830109a6184a11dc2b700e9027632580370a3a01ec04e85ff0bb62ae204ec07b00a6264406e857721de2d3412e85670fc901d603a83090d1a02720a2c03318922b3a03ac09d0476089c0a2830700ea012c2bb803700f641240298b88847701d404e82670b8a264402580370a3601ec06e805304ba157c11d832b0b1d06f628885270711067e029803700f505960b2902908763bb20b2c439088e3b820a2c09d0dea01d43878b99172d027613880758e1e000c07c810100ee01e45d7814500ea0c24180917110d6059413491cb013a079416582c704ba22bc0cf86cd0ac20ce419b84bb0d71067e5d1815507821b3459f4165813e224c0d7415586420a1c3ac40758e1e01d41838c83175e051403a870f000609a48e5815500f201dc07e82e302ca0cac87889210869059600182690aee0c1c15a82a9020203e407e82e300c21cb4194872702e243c4490819e82ab000c1348577060e))) (q (q (ReplayFast.packedGroup 6 0x99a21bc4370886402a466c97502da281a461c515176a341a456c8ad146d12162428fec84d309a431048bb84823d4a45cc51d153516c634f8695168609642d848b389ea2b4218fc2591251026e04d831f1d2e0e2218bc249116105ee19b831b02f605fc18b8bcd230522c61ac8266915f29044da8a5e915b2ad451545c18a7e1702454c10301aa099a450c9db25f2273244fc51b1b3d091e2ba824685db0bb46db4897841a2c545dd489597fe4062445c2411c810b3e1be82ce8dcb39ec1528e18826f066409b462b859618aa318c35900e917862f08630816f18b405b438d87ce0e322fcc5f914c51b0e36186e491072c442518af290df0b440f24813919a22cc25188d28e8b0dfc3a244ed821210fc27646478a222582038c71b001201c22d6c511267e151a1a5c34b1025002e1e8800a88d711ac9a345638b5a222a242c2450909037617b864681b3036406e425b8ac6096a1a4c017069121ae1008b0890271bbc5e442eb88922d8a005c43d0015016617580588f270b8c3c945958b2a165c3a44809934a230a400d17d064e34d21c0c3810e09048e554812311511fae12a84c08fcb106416e40e1875e03823f0c0a9139d194e5bd80ec88cf056c0ae8da488672cd421684330ca6095c08e425b84b64bc2070d0d308ce16bc0708017044919a636186688f9b4d243ced34b08d71904321901a88d3253c48243cf9d9e0f3c71043e787ce295c23588fc87cf11a41f34761873a3f520bac175014110262048ac68c4f189c224843d1da11d6680b863d2029037e7db899f01bd1cb6018802f1c311c4e313900508823b52313cedb201610fc80b44619dc640bc220901e829b189c0a64115822a1182383d00d202610f4801470581b60fca204cad5081222b2380c6f12229037e1f783ed01be4e12200c895129210044b24411882228da2d8c5b10981036e06d89588dff2adc27346e58d8a14da0a0c14121a516c626b85b08db718f49bf4223925a088c53a41c58a4e071236cc5c110ed18a631490808d7b4c6c96746b98d7212b42558a3c8d73260c25489768d3b12a425589a08d33345c1e342ff85fe01d2334c6cb0da61b5c315404980920a3a310d1cb125a03b230fcacd15a6244a1dac553076917e6256897c884f109c51b45f38aea17e22dec0991469168612982128b3f48843a742a38c7e143c151456180262e7a283c31705b1134e142868c897f27fc4f982e711f1116e37a85770bfa180c892426384c625dc05388a0885f15dc2cf8bf4884f1014452441983b610ba1e5c0eb11350dae1b58a36876b1454945820e871b291c4798471149d01961b7801300c90bbe26982ee85cb0b94905438ba02239cc1ee900c86d71c14452436787ba395217cd23d041508de04a8800839727644ee856f139d07261ea8fa2832f37640ac8eb683070be420c820c807308dc01c90c9032e099c0d98271278e0d9c0c186a90df616040e490d703960f2c2e281cd04ba146c1b5927714a5060e16580390b8a13840c1869c86cf00e411b8b7d0de21aa426d434389ae204a19dca791cb50bc622d8b6a846f065c01c90c904ce086c13881b383f64dda0cbc039032e43245a88c0904e1065e01c90c904ce086c138818f035a47943608b4501ee07ec165932d0366065c36c8342836700e48648267043609c40c781ad265a2d1419d91db23ca1b1407b8237211a47e427a89b30366089412e42378072432411b8271219e4f1a11bc0392192099c8f280f7168a063c1d486c523b606b401d9249018a345c04a89b30dfd08ce0d480c284371bec89e41ff8dfa42520e8c21b04cd073e15792888307171c0ff40dd8466097201cc9d7039e00e4178818301ba146c32a8605235234d438082b911f216f459040dd839e00e417881830caa181406e886f1242177c15882b910b62f8447388fb11fe15c478f82bf1f1903760c180dd039f0bc411b818303a2177c3808039039e1634198887e83a30bc40e7851b046e00e40c1836701ca250c0e88671066216320e8c51b052a080c2af8d3506621a5434f8a751072376c7de8f09272607421b3c51b04e20cc41b28d350d7a2b6413542659b3e4c1412e4263815a02ac44b4237a352073e178823710de21fc13182f1046e24840e7818304be07e419193550a01098e17882370306248401c826b04e20c8c8788ad917bd08de17881cf0306098c13280f701fe00ec11b82010bbe0d9c1c5826710724dc412c821d04360ea45869127118e02445848ca28717097c4cf83a9145508de0c182f10072098c14a8237271e099c124838b0ae64d1211bc18305e2099412f8323243e0d9c11b8a2a86cf0d9c1208ef886cf36fc7ab83a31e9508de13280e505e2060c14a8393046e40c470281d11e3d09961788039030609ac13883670bbe0cbc6518fb7129e09921b3c03904d60924138818305e20a541b3838ba062381478f8383a31e4adc29d436781860ccc1a64263852a376c7de8fbf1106463c283874d1e1241842938a6b1f5908de1208ef7247636fa076c5af01c100e601c8655091a0bc42bb80391f9e060c3fa939d0caa181431186210c3e439c2cf82370dea0dbc007801324fe1724213855f13d21c447db80ed04ce12fc1978a3704c61b6a11bc039030603763fa90408073000c17881cf030603742ef8039124217142e381ff046e0d9c34c937086cf) (ReplayFast.packedGroup 6 0x43c01181750271022649c81570111040e0748dbb1e863d1c015804501ca149c28883a3265601bc14a87170e3a41344038fc70a8e0af431982e9060a3cba074cf471e861c3c07e8f3b1c6e08f44cb8f4881c701fc7a340898eae01ca03fc3a31e8501f628c8b6126162d343064007800e09aa012c3a30a220184000826b01ca4cac14b8007116221c2003c55f25e2040c0fc82668003001c77f8f831f2a144409b80011ba600ac1d18045004a393c07593af26062bdc38b823f048a16cc8268f2b1f2e14ec28d8249100209b2012c025137a3ac2012cf831f2a001c77f85270002374c1d18045026e14446a68f6d06b2009455d87170e3a4134403853b118a1512012c00106aa374a000c1371f2a3e0c00083950fd23dca000c07d005e393c0f6807d005e393c0188eb10002009409b8577000e3bfc7ca85270a223e0c66685b70a8a1ffc3cb904d20ea092403f8f7312b60de47bb83e1012e150407185a703421b5203ec137000e3bfc7ca85270a223e0c03e8e4f01d23e5c2db8545100e1d5443d8631011103a603e91a91c9d01f67ca80071dfe149c09b851101d215143ff88070f2e1d5401b887b052a18c47b6841b1d6226942a4807d1f120e9c7b987d71f1d03a67c18f950b6616dc7cb80e91eee05262ae938881d33e547c185b71f2e18c47b680e9000e0a542d985770a36052460c823f1e56157c69a868d14ee0bba0a4cf83000e3bfc3a5879712b62edc7b940e98c623db40038eff1f2a149c0748c8c826f001c77f8f950a4e14447c180e5062e3dcc0268395029204dc160887b0e961d3407e879720c2393c1bc895b0a8a0f847bb83f91632421c79542c18582052209bc149026e0b0601780fd1c9d04de14a81491f2a3e0c18b8f73072a001c77f804d01ca144466680f901fa040472786311eda0a7c4ce8eb112b600d4544810f026e3ddc0d58f9107b2386c795896b013e1eb20a4cf951f060c5c7b98395000e3bfc02680e50a4e14446e9831b005601bc9958af711961c5c38e85b9209a201c8dd8f2502920ba416043179f063e5418b83a30e1e374a18bc31d0e1e3ac401880e5000e3bfc7ca85270a22374c022806f1a9a1c5c7b6904d062e085a18ec31d06363e3a18ec3a725d50c6e07280071dfe3e5429385111ba600ac022806f26561c5c38e8295209a201c8dd85470ad20af431983051ed9039e1cb8d4c81130a547b6893920fe3ac2003cf9501ce00e418d82511e5602247278007048207b68d48f96800f02240738dd30056144418d82511e560924676874b0ea61d3483787970e36418440d80071ee60e74948831d21c64a340f683e4800f039c6e9831b04a23cac1248ced0e9641bc40d8f7713d2022472780970a22095c666853521c210ac7cb8555045a001c48b930301ca13c4758835582b23e3a044c0e71ba6144418d82511e5609641248ccd199e332c4da823f12521d2c3a6906f20c226cc1168f9709d227a42a285b3011216347b9892d059a2d0a073c0530a220c6c1288f2b049218c47b680e701020e4c1aa82951892393c4da823f12521d2c3a6906f20c208b42748af10a8d0d56029831b04a23cac3188f6d01ce02041c985110492312472789b5047e24a43a5906f045a13a42d680e98c863e3a073cf6d006600d47278eb1057608fc225408999da1d2c3cb802b0a220d7c292804725220d5418e90e3242e03a407386e70b32186c2388147011220743fd85bf0aa200b43a4865d118502263e881c70112114a1cec51119da0e7455745898a222abc0b3431d8a220e7402389168637162418e8dd32402099c18d89b7162618c47b6431d9f2a267c7b9831b19da4a443a680e513d90c6e13385fb1c9e333411f89f11e560c6c18e835b06ba0d0a2c4c58913bb22c415d4589852a17ec72789b51f2a27746e9915d2226099c27a84fd01ca000c19183310b1227c47cb802d0f49277614a8f9513f603944ee49fb852a3e548c7874d13db41844f649dda73e27724f8c245047e3e5c8be8f2a93db3e54288899f1ee609ac1ce8b048ca3189432849e987463e0a2fdc8b11eda3e546248dd30a2233344cf8f73073a011c6a685fb1d6127764cf8f72937b069c66685f49367092412889b2936b02340458f77158a3caa4d9cca11e5526967b682950032003c666829f1d62417c09b8b5886cb2d0c1b2499d8a4e1e843cb875b0eaa1ffc10c820d05d22232103cf59133e081a06dc0db228d26261848988932b011448b498985e643ea17cc51505f11aae27e84f721ee1aaa4c3c02f24a224a2178c2f103c925d6184864f06011b161d19070870b1b141c2496582de4402430c1a910c1258e001808287e707bc238861b05ee4aa21c2c37d0fba0e141f946d985ee1b62362c37d0d8a1b4c925496194be1b9c5304959a3ca2c1a3f5d1b90fd5253e70782411c3d20de41b8ce68dff1bfc574494386b23afa2fcc5f9149524de0418038925300bc105491780563222071c04f01c5244e4d088e71329241e253917a869b2a9c41f41cb869a072a473c4af0946266a21ac58b0aba10d23acced7054a406a069d03d01a6091477740d395da3a447478e3101a63662389cf1b265637ea313c7592019121673b84852031103e3138712858f40741228e7a833b00ec0ce8aee81a716dc57b409b858e026c0f240d181a6035c20780d091b3091478d48d38666)) (q (ReplayFast.packedGroup 6 0x1df44ef85710b36211c44c80690385040e3708103036225b20e1c63902fd06e64fc832f130506c6050825f000606c40fe849b065e25fc0a1896e83630cbc4be41af8142097c001818503420cc40d789610bf2275c52f89e50286298a0d7d0c90141068605090c9097605d60508155a19229820a1c59b0ae2070a081c32f0141038e142883d086502ce41e8b34814301e403b80f9020203f405080b301c614bc1798003271e20e491582e3020623ac0a188f50c5e42940a9891904e6079441e816902e623dc46a8667228a47041884143800602849c7810311fa1b9c475807900ee03e408080fd0166038c29788392456133430d826704a208749cd8143004641244358a7102aa23520a1c8eb11fa050c46a81750756067447f857102fe166447883bf11ee12249a2419d866a0bca0a1c8fd0dce23ac0f5814311e23edc1df815591ee1a1c9a2414391d6243c9a2410381424e6c05093450142050c510883902aa054c50c861b099a02cc00188930a5e01e407e8419209201dc07c810101c64e3c03085730206286c1df8a15143a16641f8817f1445040e5108471020625cc43f8a210c3612f4511888103722102081c667144211c40814155814214bc03b8079020203e491581e502fa0bcc41c82e32422099c0aa84332125055603c807701f2040407e80a10166038c0a1852f245607940be8a1b0cce05cc4b9806114320e34081c1031101050e03c807701f2040407e80a10166038c1a0852f00064e3c41c82e305ee1bac0a1816903a605f40b98a5d1302132c33391450f1a1e243e78781062209cc85282dd14ae185c31681470ff245742cc8a4323960dc41c6845482870bdc0508003271e050c9cd85731475050e050807900ee02cc9cd8839020203e491581e505a20b5c29781ef00064e3c37582f701fa038c171889306ae1f943c883ab0f0e050c534815509361c0443f415585ee458452e83f10721050e001938f0dd607bc1ab878b104a1e3439a8839020203e491581e502a6050c030866322f622d40d0888081c7038c5078a0505ee23a2071c52f05e6000c9c7883924560b8c1408ae303ca0cac16b939b11262e8c3f283210756196c1948155033a28845118a1b01c625ca0cec2f711be29a452e89810ae2241a0aac8eb11fe23dc46a8571094e22f2071c6e70ae2129c3f940bd8952161a059c0a110720bcc03c82e3068a01dc297802301c602f41c9815514d202cc50740e381c6099a059c8fd144207bc17188391eb2295c266814700064e3c37182f3052a018433183570f1a1e243c587350f9e20949cd8571116a20d40d081af01664d6c2c985990ce2067452140b38dc602cc2cb8523227506be52b88fd028e173c2e885cd08a620dc1538171130106861f3844926cd055603c82e3014220e4179834500ee14bc01180bd02aa288c17188391eb2286430d84cd05e6000c9c78267273615c40d080e302fe2812071c0e304620a0436986cd2619068600185930b3219c450a819d813e231a0bfc6630dce44ec40b883b0b7618fc3424155800602849c786e700f20b8c41c82f3068a01dc2978023017a3d6417b88ff11ea186c133939b0ae2055433880e3045223a41898663093616ac46a8c7910fd05567ac88f5099a0cfc369859305b609cc14088e90cc644ec3fe87890f06455c0d88310817b02841798003019e02f41018670817b0284179883905c602f428184f909a502f605082f3019e000c338826701420bcc067807905c620e41a28077004648ac08080f901b202f4346860905760cd423640bd820201e417180a110720bcc1a28077004648ac2de82d501fa033c7ac8b45054e02f40aa84c0817b028417980cf00f20b8c41c834500ee008c04f80fd0e1e14dc05e866a82ab027c38786c3058202f628d830f268902860ce82e3020203e403b8079034202841b98022814306bc0ce826700ee0b2c07e8101270602f40d0821d0006224c03c82e301f207dc0bf86c701420554339851d0f6102f617186ed03da2a7405e82e483ef067400e807900ee1b7c07e810105d207dc24d85f924fa1c9a174c2e30ca907de00189d7143a23e452f8a63176207bc3bc41af833a01e403b82e3020203e40d0837310b606bc7ac81ed062e0ba414281f6862f099c03b8b710caa038c182c2b112d10ba61718655033a099c03c8077020203e40d081af0ac60b04171885b0596181c1c487a301c50b0628490ef01b107b63128774834301e403b86df0a1506761718201040a2154431885b17d9055e2ab8969262104de2e78c4c8207051c0f384a112ca04a42e140f3a1ce1e8c54e405b84a203cc133805700b60d6c5a340b5a16e1d4c391874b20ee00bc2a9808d0772453405a8483127903a618383310609031e2b0836e80c7156c06340098012018c09740e3803a00441188ace80ff03a46dd80e302063bd409b8f3b0a6a018403f8ca5133e43840ab81b303f6067426e415782063bd406f8f430273000c0924137826e0a54023802b00fe0394037871d100e3d1c2888ad71e4904de072939f1e8d01fe7a38f2f026e3a740818ef501ca144449c874d20c204e46dd807f011104e602980370e1e020479d83930a4a4a0c7a241379e5e3d1c09b8dbb1e8a00ac288803d01ca0e940ae80730e321d341068295052e44b47934137807a040c77a8201194a3124029810101f2) (ReplayFast.packedGroup 6 0x3afc4a183031be209aa08fc74d080e1cc208ec2970001043e1ea8fec81e70fd46c040b3829e0b62057c6331119028613882670b4a097204fc3ed04b60fba045c1d303ae2d1a03cc359007101de0018a37143a21fc4574069800610d2006c63100190136017823f24c5012614d86da801b1b74050804900d203f41c9870f00ee3dac7d0800d1f7e3c3472e8fc30726144407189290c661d2c3cb880d089e0e32006cfa106be3c340268fb31cba3f0c5e78511005e27ac7d4808d12b61e843ad8755001a214413b820c80ef1c3c050804900d203f408080f900ee01e400183930116091472d8e550b6e03cc51c408b815e022c7b28f69047a3d8a045c0af023e03940a180e5021e0d7c04f808b023a3c2c2db850d0a4a1e9401780b304f62baa08ec08b06be013401781e30e3e09e4575410f9f3e3c042db850d0a4e4964683409f81ca055c3688f0b1de23c242db820317c63c0c04f8023021e04747498f07053210ec367415781ca08f466d8f351f7a080c0ab8295122228920abccdb03c642dc043874b00461e5c08e87d71f71050e7828fb11f3614340268173005e386c0e28d07011a1674640411f87b6047c78240af8006039472a8e5101e6396c28685b71c4a307c3cd8e5302864a647198203013e008c08780ae828720443dc84148167155484f929881431c3c03480fd020203e403b8079000602cc0b88143113e02820a1c0b3009201a407e810101f201dc03c80e50726050c0af81571ca9057e07c810102e2057c7d88f0b1f3e3f0c7d3836d12b5057e07c810102e203940af8fa11f663c347d4895b07c610320afc0f9020205c4072815f1f4602340b9c02f048a48e4683415f81f204040af8171840a498404f8b3082bf143401782451a0e08f46c98f9882af081472d8e51183e397471285b710ca1e6c011809f1ca5050e059812d8006227a071c02f021502ce36e804900d203f403c8003072602cc5e780e301e63c1472a811f9f621444494874d20c2414c3e6888c81e70f6c72d85b720a6195414e8a6481c73f0c72e8f0d1f7e1444494874d20a64184876888c816701a407e8bcf139d02be2c48e1281432a047d981c91ca901260508079015e02cc02480e304be457427a836e81c701e407c81012406244407e80772706080400182671126087407181d305a20b5c3e0872716d20ce433981711311038e0f2817302f5012605792030402040407c807700f2087c12f804903ca05cc5718336809301a428f80af01fa000c9018077043e1884112811f179e040407c84ff009202cc05088b30a66097c03c8911270608040e987c10e4e2da465c86c112b24d4c0b88a6e816702bc03b80b3214a089427a807906dd02ce9018201020203e403b807910ca008c059822509fe0122059c10102a602cc84940af8142480c100810101f201dc03c80f304ce02bc195833508da04b40a188650046055c0a980e32125055e11284ff0525050e15d90a50d221352096c0af014201a43878b45054e03d420940af80f2414c08080f9240601e403b80a101e608043b981e504ce177c14a80fd270601a409682250d8e41240a982bb010e11b40c2817101ca0a9c72b8fbd1e661444057412d8a6a13d41d940f3a406080408080f904be0d741988323065e48048ae862908da30940be886f13b9028605092010c4a099c37c8656814303e490180fd00f201dc10080a10dbe01a4128800309ea03cc3a2811f179e275a08fc53309fa16c493a40a184a2040407e825f014201e403b86df2706480c100806901f2000c112862506e607b4011834906de0d945e787f514dd03ce03c807702024e0c901820101f213fc28184f922ba089457f825f04a21dcc3638673067217fc32a40a181e609440808295014201dc9c1920301f201e408f8a9d025a1bb427f81770449047e001807900ee03e408080fd00d20a5405080f304a21b7c90186cb0d821ec4348868f023e244419c8bcf06322b9c5a98a251546243455085b70a9629fa096c201153a1bb43b98cb90d8e0122079c267014301dc90186f901e501a6034807900ee1b7c09680a113ad04b6034807900ee1b7c081c00314bd028617180a100d2097c08080f902060ccc1978325025a26dc312837302ad04b603c807700d21b7c17180a10df2047c08183b701fa0cbc192833304be0d1c0808bd10caa1754490410382060b8c03480a10df2047c03c80770dbe01840968a630dc615c452a814712fa079c1db8a4b0bf204a433d815f14161ccc191882513e617bc691412d820601e403b80690dbe0b8c05086f9023e29540a3897d03ce097c4f2806106620c9c4f98a0b076e050c115816d02be04b4399414382864bbc4b84143824e1872081c06900f201dc36f88f880d303f4050825f068e040407c8079020601a419883331626134419388e311ca2354474816d045604b43b3824d11e2078447780ad053e383a096c783052e0c32034c1030142097c00188e311fa23ec47088ff025a23a4423806902e904b647f88fd04be238c00188fb11c21b9c0a188e50bda15c41a3810101f201e419288d509a223cc307812d0b1a3bba0bac5710dce166c331817f0c7222620a1c32311d2050c24d81fd11f1040e050810303420c8c8648a0a820702840ba82f5035e040c198833312e1040e0d7817505ea028412f80030372198c37081031626)))) (q (q (q (ReplayFast.packedGroup 6 0x446165811080cb0b2c032409b8596026a14ec2cb171d0a4e165831e851b0b2c2f0428585962e4a140c2cb068509ee1658b9e84f30b2c1c44177859605da0d2c2cb034909de1658b4284e70b2c4ab426385960f0a12dc2cb0ced09361658b6884870b2c4d1423185961ed2112c2cb1699088e1658afe84430b2c349421f859621aa10ec2cb15dd08661658a88807f0b2c01f4217859614b210ac2cb0ab1080e165821483ef0b2c28041ed8596212a0f5c2cb18350016165800483cb0b2c38541e3859617da0f0c2cb0981076616581e483af0a8400341d388ce4c620e4c905245e2b9a0b1d1d50e6e058a03ec2cb00f9027e8e58213013d071631e9053000d070e030803881170b2c1288ba104ce0d6c1ae808b068506e60e98506836318fc00341378ea2205409b410b80560e9408541af80a64b34006911083431bd489e417f8cd2118a0bec00311f505d61ea90b482670af4496403380662324224843f204904c6006807a821f0d7c0ec410d8a4a0e642a340e7858a0ab2016c06d07b63f5c02e806d07b6039c8988ed707ba15b480a900f20a6004c01b848d0afe37e433a8393200e056428a8109087637844ca8b0105323c647d890c10059039e03683db07ba01742b6901b01ce3b5c01e9015226624cc33a9007201e10e4087874b0ea21ef440a810c821f144c494410d83564d9401692af10fa2912073c3db07ba0174073810d201e144c03f8eae821b40548038df912664932073c3db201e039c223815907b60f7402e9015200e122c59a8131020e00b2073c3db1262403a036c05d1cee0f5c744806d1cfe01c6499836f0022004c146406d80da387428a805d0ada04240388e8f0a3a12348298393002600dc6ca8e83082610ec0ac8b011cb6043417689951c5a039c14a82990cb2392a073cd950062039c58a410d8062421c1d7837f0906441c2e585db129a392c3e382991841039e08487530e5e49a40ac8e8280e301b470e80311cee0f5c744851500ba15b415280c50882120c1d782ed0f2a1d4c3a8872f102a425c700937480db3a0c0738e65007a44c473b83d71d124bac899805d126630c47258e7f09ea0e4c747806d087201c454f83a91c1638b415e90fc81cf39dc1eb8e8900ba4bac8988e8f007a01b489989331cfe30c40d58e4b021a173c27b83a71b2a3a0c015843901ce108c241869881cf14543e387bd0eaa2084073820e80e3113c2288e7f21f213e4899405d80ba043a036c29505361c84725405d80ba0f34807805d079a01b4924901b0a2a45cc1c981331dae1d6422381751bf205640188ae9242601c43a941758fce01b2099c1a91a6217d2073c57526e901b602e83cd07a2405202ecfed021e0f5c7fd803b035a01749938eca80bb043c9248fff0a2601747fa844702fa039400184b522e60e4c00682a50062083c6f6875302b21cbc099806c818b0a9428985cf08820ef43e387bd0eaa20842f9879480ff1d4440a875300620a942e78703026d01761e683d71ff638ec1e68ecb07ae3fec3e2817d00fe231c07292491ffe144c68980fd01fe2bbc5b48ded00ba3f2c0238397054a039c9958fa702ea3c4203fd2491ffe00ec06781ad02763b2c15280c5012a01fc1208985120105f61e683d7219e3fea087c10f07b60882087c10f1ced007e00f82c081170754045417b894225920bac6d70699006e00d817480af015c22e40d98b5203620bbc1f3174d05d6007838082e700f4394417184c625b43f0889a82bf01e413341578a3610d20a7d2951551040e0068a2b208a040a0a1c51b2555047e1648e74816322ec80e40a5805600c46d24083874a37aa02dd0c904d900ce4648460800f00cc00391a11b5900ce003811f1b5900962db83e3079a02940ab880a800f3bb40af80b11dde020c00381491d9d001e776800719da1d4c391802501623bbc02d8e21075600cc76d40079dda00940588eef00b638840308083047e3a9c12880068163016c7108eed048a33b43a690611db60e8c0aa405b80b63bb40a78eda80b73bb4058802500b6050a0afc3a31db502c64ec808381623bbc0418dad0006057c710824507963b6a0afc00302be1b24753415f9db602c47778555010636b400185b30482214c44d83fb13ae4f0c4e840b1816246a471040b19dda020c6d685b3004a3b6c07582431d8e14d405840838006047c04141578f66102a02dcc6d0482016c75340b19dda017c0ab8393074602c46d6415782ae08fc2598ea682af144449487530e46055c019c0a31d9e0f3c019870901d636b20abc51b0402018c2ae81490b8e088a0aac5110b6e0f6c842830a80673b3c08f805301be02044a8801100663b1c6cd8e2107c63a9c11f8a84823f0e9c7748edb001a3bb408f8ebf0caa190c453815504ce472c52183fb1475047e171894300e9034e0198c10804b3a6476d802501a6047c0a7c5b70285047e74c8edb004a047c069803b00560e8c2888af701ca41647538241028746a4777411f8746144401580452606047c60c40d3874614440158e21079e03ac1ed8af71dde16cc0a4402580563b6c1d18e990a4e14440228061028638840758af712ce4c0c03785b31d4e034c38b855f209a085c12492e90049050e0158edb07463a642938511008a46a477785b714d62bdc36287ff100a201c0728249209a1c6c3aa82191576463c15e829505ce) (ReplayFast.packedGroup 6 0x9b488b87cb0d55007e05b801e8393135c84041c784a608d20c4c5db040a036c16f911705ad031633880c504cd05de07b8176817f1a942fe8603038e02fa091c577222d02fe06d86ed0d221f2c30280bf065a180c25e8189034606649338123039243c435041238c0a1a440c481a30332499c37680db0f960cb430181230393188c0108203273a076c2b5825303ed048e25e8333065a1a4405f80db0312068c0cc86ed0c0a089c3e5822521e2072401f88b9075200340918689179d00fe01f8710839306640d1862303920fa401f823083932cfc13741898c0a1bb434887cb044a02fc3538333097a07ac0e4838b03123eb20e4c1c90c0a1a4406d8227044a02fc3538333097a08ec01c800d04e108ee20483fd027e035c3f141eb8392181406d8623097a187a0e4c0bf0d220894376860501b6089c19687cb245e188c19984bd0392275c4d6868915ce0cec2db8b5283930cb4917833303923e2c11d85b70e8e453a05fc691066617f430188d3036e089405f827101fa00e20e3c8d3036f15dc877418990da10820b9d11704d9005600a9078828300540e34119802a1afa070c0150ff1036e34d869103c10316149830680f71714001807b018a036c8e588b1126d036e2c285770aba1a5431586a9078a050400e827a818b01ec2c283b280f7000c2bb855d0d2a0a1410b80c501c20f1c4588011002e01ec01c40c58d521a542c280030aee157413b939d0c560a14146814123d609a445887e9007102fe8d4845a811f1bd432582150a3215dc2fe911704c502361208cec802b005401d905301190056046851d0f76031448e808d1256036c00a848d123a248c0c4808d099e132c0478119017e26ba08cc91d1246062404684cb099a0e1405f89be811f0624046851d099e13344d889c106fa240c46e836f006e249c4dd808f02561e843aa918f12490056046851d1256133c829848d0026005401b88db124e056420f890b0bb201c43db927f122a0b3c08c8425247e45c414388908233023426784c7169e1a8c1ea891a81b7023428e892b099e036c829848d0026005401b88db124e056420f890b0bb201c43db927f089a0b3c4a440db81b624744918335065e046426781b70d66133450983570f1620940b9891b048a2a545478a83070a2a4a0b9c08d0bce1adc359856d0b1a1a148bf8b7882330f4c1ee89150286246a06dc8db1256247404684cb01b6248c08c8927083e242c03892250f86245448d8fd1097a0f545b64119a49e023206dc92b01b6249c49281190e9624e4318891e823302343cb904f036a240a06dc49b18f224ac2229380818b44c4046408f899e13349e0408d92120234047831d1255023e22388da811b05cc047891d011a246c48480db121610743df87990f8e1d5401d84cb06d20c6c1c980c5124a413c495890303520e9c9b2892724ba22fa06dc173011e247401d84cf09961334038836f06d213ec08c8b83175a2e9421480da823305cc047891d124a242426784cd02322dfc65d8c4f11b5046684c803b06d20e141888431062e123c08c81fb03d505ce4918173011a246c4848683011e247401d8369124a236c18c831f12060e9c493431f8c7a13341d2847b0fb21f544018823109d0c76047864d123905ce484808f123a1124326892a811f2424046891b02e6248c46d831d1216110c04787f10fda1fbc3aa880f104e42dc6628313052a230456d88be82e72424046891b063a242c0388915099e1d7c3d487550e4a0f5418e890b005e091475790b718f605cc495431d863a248c46d8439083a1f1c3aa8eaf216e2ac4495431d87ba120218dc4cf099a019c5a58b5b070a2d5a0b9c295030a05ca18cc4cd073218f4565904e811f0f7423e408d91b646a448e851b22b6242418c8915011a0c6c047863d1249023e1c984cf0996133423d87d30faa41dc411808f06f6230427284ef0be2368a18dc447251e24aa18cc8db2352247428d915b1212132c266855d0292050c00186ef0aee24945d5863d06320c6c21283c106fa2efa18dcaab16ee02ac46843198a36104a03fc51700fd0c5e216843109724a5a189c68308862912188d2c708590c3602e901885ef1ebc38a42f18c862f3a0b0c0671325011e124802994960c4c47981ef0006293437589d303f600a451380470f161e3c412881902c22944178840314650bc62b8856717ee4bec35a86f7219505860018a4d0dd612f451989790d0e0fc45244047a2ae451452884bd12f100a618988f303de000c52686eb13c6274c19f834f22e2293c440933b0f1a1e243c787350f9e20bc40c802926fa0c348f285990de212549b04029a2e22204527839311e6000c526886901ca14e429e8311148e0bc41c684cd028e4b3c8f1861b0b9e45640b08047021200a403782f70e2e16643de87490ff219942114311801a06cc8b881fb01aa0c440c783070f8a054c0ec42238f3e088a189ca1704be278a188c00d00710c365238385147d0bde871804725c10bc652388f307e6285a174c5152296082a16bc25904d900ce16b80331dbe001a16ec245129d0b6e43d889685b30b64003829900010b6614d898c85af00cc2308007087a3b7216ac87905aa0b5c31f8f51048a0c5462f8fb285af0b1c11f8da91ea50b5633a823f1b523d3a165c2cb08d90b261658860818f0b2c06342c185960bc2156c2cb0fd5)) (q (ReplayFast.packedGroup 6 0xc1c07a41bf838a1c1a0ddc257133d045600e811483031f34032417b83ba09041228e3c82d740747f7814b1cf50576876879301e9003e0078918817f02fc87b414b87aa052a0abc0110545026601d8236803702640e340198032006a0a7c1d10f4d02d61ea80b4828f03f4121411d8bba0b02078d259127103be2138a2a81970d645e740bd86b204744c7406594c2432405e8981149e23f409480cb00ca02f40ab88fd1302293c0948a2114ca45143c887430656283c51d84ab224102f6510806514ca1bac53084bd11fa29a452781ef06ae1e2c41280ef0652283c05e8a3a81df298452788fd13ee0bcc184812b004a44bc63c406594c201944c084bd14d228ec5108003114e07c44ed857523a231fc52e406580ca276a065c2f30612070a032c1850006229c5108a61014e053c5348a3b0186293c255816b11fa4bb439f873b0e7a1f3c3ef878b211e1ab435780cb07f6290c1c28a57071a051c0bd845514ba0dc403240cb83e212ac05392ed0e7a1e2c1a8908f0e82164453080cb1cea03c40778a43096e06ec0df815d070a29740c08a5682d728840c28a3b149e12ac00180c3029e29a445380a714c228b42028e7504ce1aa410d40cb814e29841d680cb105229741d58a0f096e45220a7c003114e28ec0f891570f1620943c887ab0e86029c3228575029e12bc8bd868b0e5605ac574865f07f61d2c83b837b07bd055e5348a21130229940e48a2d11fa055c0f184031475078e673878f1032159c4ed41c994d226040f18a6114d228844c08ce70f221d0c47e800d03f629a44c08a4f095a07220f1ca651442229c84d8a3a83934bb405188a882af26045108a6914ca28b40f783eb080612bc2b78a7b22d1047e0f1808081d308d40fb8011002e02049aa40d9858a00e2032c4b72085018e28d814922b6018c03280030a3601ec4588fb701420daa032c0630aee171428d815700ca160c5e388b1050a2cf40744065a2b6018c2e3851b0b1e08542ad81430b8a0364031915b02ae146c2c780a10392156c9478da30286047c032915506b23012032c5c70a361714032411f8a36163c207849320822a444e2811e8393018c2e3851b0b1e08540ab9293082d055e28d814986de00dc01c40d98a360dbc01b80a107522b2422b80c680c7018c2c688671386055c07c8a39142628c4477859903de15b435491430e020492031c8670a3649c403181490b16163444f826b04e23edc0e480d904ca2bf40ea89cf0f921aa41998a6d092e0e3c08f42c58e1e0eca158c09526650a8e00e8095159d08fe07e80c283bb3a2c11f8f5a817f04ec05f81dc852714742ed812280f715742c7807b0b15011e02382668523189443a420784c20c94103428d806e0202029c053010104de09b8ae8850f0d9c7d942818562176c00f861283a7056c5804197874a2a32098c57d0c6e18ec2a8854f00290206098808082074c640e9819681f30d640fc8a6d06620ccc352807901f2040c10c890513e509e628284fb0b150726379827904be07e4199869509ae0724140915d265a3f1213cc3590d4a0cc49478a6d08d227ca13bc51b00d1070e09d802481eb070c6ed803701ea0dba137c6190cba17a437080e1105906660cc81a303b1032e0f880cb0d62178a136c2dd129e08fc752406d87b601b2131c0b920920692129c29d04f108f66fb8761202908ee76a8faf200a37dc80a82a3202d08c605b82d8844b28dc53184a91495087e10f8913094e1294593421f963e239c5a0421789063e920aacd07230a0552101cae106110476150811c8143265c101851b0752432410b93c709c21bec2e281cd0442099c02fc5310b8a146c2bb8039043e368c050805f107d087e1a58947060d085e4aa84db0de21632101c0031811071621b90050872405a0c9c03b1821052e28a8245130d04661cd87d681a71dac08c40259d6e034c70991a901a6384c01d802506d1034e75d81c31b42265c75e870f047a3aca012c0391d7a0e4c75b8ebb006e0e9c0068eb3004a384c1ed82450295009682c80d31d363ad4120802482973ae475d8eb71d7a16dc54b82271f9e071454c407b8b8e01ea009c31517de02545de8503038e0a443bd82790026052c10e8648829f12bc0c98ce681b7192c06d85fd0c0643ba068c14f150d030629a805f043d025e01d809700be14d41008ca3018205dc07f80d1043d0746801901308823b4a0cec19d05c602fc3288333066a0b920cec3330339003e007801703a221d20f5c63d00620a945748c8d0ea213ac40a8ecc83af27bc4e3857313e906de1ac82a9128105ce28a8ae90d06167a0afce5901d63eba05bc29f03ad007e0b985db05621a6c35286910a3a007c0af80b7051d057e158800d0bb6184410287cb21de057a0b9c69102e606dc34d87cb0bb6180c10290ef05fa099a0dbc1730c06176c15883b1051d062612f833682e70ac42ed918c81db176c1588610803f0ac42ed801f016e0a4200fc01f016f004c829401f8bb60ac4147801f05620c9c18a851d0bb61dec353869b0d2208140b9818904da02dc07681b70a121f2c2b592f30ac9062628e82b10d4e1a6c34885db040a445c3e586ab14e905ce1938172803f0c9c28e801f02e70b1416982d10311007e193851d0d361a442ed8205003e07ac10b862d02e614da0f5c2050bb6147428486910d36007c15883270d4e) (ReplayFast.packedGroup 6 0x8601e82b50402334c09e802103ca06ec08a83b6802b00540324021835631e200ad1310ca9002e0058021002a3c6478e863d00fa005478c80211e3a18f401f82b51e36152478984390b9e18c46d8802b038238a468382450ea2222440a8efd19c232dc78b40158042005415a8162802b0054026863d005a008402d807d06b2070403a8765010a023401583a500c601244038f810eaa341c724408d8302363a042c3590226073c18a81a30036026c145405b802a013431e802d02161524010807d06b2070403a8d8f1be637ec0178d070872173c44487511b96205465b8ce11bed01360168015004200f402d80850f9a0132042c359032e01d46fe404d807a0084016805b002a01340858dfc80b70b1c05881a702220212026c021005a005463582c71cf6038c1cc870f1fb500b6010803f02c500569478021002a225422f8674802b4064697901b002a3dfc1578549011a401c1ac81c100ea10e42e78e771bf2341c3a587510e9e1e5c40a90b1023200b465b901519c204c43864015a032145c090829b04121d4440a8313202a06ac4b68015265239da00ad0190a2e0a6c1048751102a0c4c80a874b209a174469780a3005e01347a7805b04923b0401680b51fda00540e640b580e2401c21c8a32802b145c14d82090e9617441b085530d76165417485290d0219fc00a405b805e028c80c8213090a3fb402e80e5016a07342d9805a809b00bc05182090e9e42c43a987230e9641bc2aa882b045e043c125802d01f60134174905703d2477488f408da0363ec432a87cd1ad5008615c85490a3a00f409d893b017e00844e48c7902fe0eda005c00b011a00f48078f1501ea404c45c82b90a920acc8018f7b052e0afc42c84d91fa61dbc1d390551f8e37d2046c2b5007e04ec8e28185034e0794898808d0b4205aa046c2ab056a152401f8631226237f478e901d1ea6155480d900b0ba61454293808d06c64782005c1d105560ad42a4803f0bce403c78a8f7b20221fdc2878527225e400c1b185d10bce40340df8683001629142438feb104200bc3de87491ce64abc2a6821683a3179c0b141cd876a40620e1c26701d31bf40744053806e014a069c0d3049d070615a8c6a837b15e41378542832f149c1d28646830300fc03a817d848a37ea0b1c6550301050e15d83232485005e7308fd907aa3f22008c0170022020209fcfb308e6091404a8e54823b2fcc30540c7a156083a050c0d703f60b2416580352721023e74181bd1c5501ee78e901b070637f2031c63d032d00fe050803e80bf42444cd403f807e04fa023d015047a4a047ea403f807e011c02f900d023a018a02fc05f00f60bfc3198295008e16cc01f8063023a37dc80a83a506e901ee01f804700ca01ec313811d146d01ee15b805fa0d617142e3805f03da192c047895e80bf193c62840478b8a01ec35485c70286146c02382210ab6188c02f407b8d52171c56f81430a36011c110855b0c5e017e0638ac8808f146c2c7403f916204fc318835901de0ea42e385a50a36011c03d8bc71f6e078402f81d5039a2dcc01f8306827f0d64023827081df03bc00188ac81d309542e440ad85ea03d2030c0612192297a030c27100c2287c4ec825f13ce05f4074897f03ce04fc5338a390b1a072c08e80ad02c60c8c3c28a0c82c7047409f8a6701d225fc0308a1f02fa27d40e091ed0e821d0c3b18843048e1a2c114829b05420d647b5839f004903a60308a1f064a28344ec813f04be279c11580e9035a163490f8a39039604747ad40e980c2287c1928a0d13b2097c4f3822b027e0d6419789f503f203a451c858d0396047479b8f5b03560a7c752413f94be018450f833113ea27640be84bd03fa25fc51c825f2756126c4f38a5b23da1cec193878123922832030ca4d02fa0d3c52f917100ca4e3c09f84bd14ce070c4fa83090256058c0128061034e07120e1c13f03860ca450641c394be45c4032813f097a299c2f5817d069e4e3c0f7866304fa047451c413f82fa297c8b8806508ee1ba41a7938f12fe4c7451c40f983de1af495240cf848a222a062c15d00fb195403240778a2a4e1a034c069000626e2034c00304f2163402386a90e02270c03b86ed274e1ec403e84f70aba01a496b8b95018a116494780470d521c040068003024a08ea062c0030b1a1aa400691a9251e04fa03ec0470006163413c807724e2146c11140778006270c2c686a90e0209dc2b680f900ed011e1ac8b9b0d2a1a7c096800303a2033c062800313862e6c0e882730386334c354869500fa188c28d858b0aba2e54019804683a32e6c34a820300064e2a0e1cb9b00fa070c19a869f12e9070e1998b9a80fb1a9400182b700f906760a8821c833312bc4ae4153833204ea078c5250a2203c208ec1d103ba0ccc0e881dd097a292c0e881dd097a127450e8a590cda05e456e819d000607cc52f88f913ae099c2b981ef01aa076408e81530dda07842c98601024a450a0a9c8f9143a01944cc80dd14aa054c0e1419d95ba12f40ce81f1132201d413882670dde169413d893f133203d20f8c66d04e2099c2d28335040600e20f1c2f500c90776112849b18f207460e886b912f212bc52841d183ba12ac0e88a4a83bb25f40e8c6f10936136a049c03b0562024c19040a18142456a0e4c7c501322ea20e3c00d038b07ec45441c39072))) (q (q (ReplayFast.packedGroup 6 0x37ec04382a515d21d4440a80590ae2008404680991bee11242738a450c662e1c6e5405995d21d2c3b682a5007e37ec28a82e3010e217c4e588e1138e07bc1548dcb020e41f42e880590b2a07ac442409b939a021c1d0809b224502a603f8bd3025a3d4204dc25f06460cc44f08a07108e28ba04acfdd1f8d02365fd8dfa810f000c030406d81ca1c4a02ec0bb04c50156036819300b9012e02a808d010e0bcc05f8087044e0154046804700061bf40fa804b16260bbc1568147040e388a043c08d008e02fc00180f5010e09840fa83250096051c11a80cb25e9021e023800301ea015404680bf25ea27cc13385a513222a94043933d0c1e494c118408d817e2512043c145179d01560018577011a012c05f80370102054402a8086811b258c04a808d065e011c05f8003054e03d4004822710660b7c0ed836b074e42e204ac0bf085d0236001819e811303d45e78b06810f089c2324083817e089a023c6fb2192011a033c6fb002f02fc84a40098012019c0418017017e40640e08ed7112a13245fa933d0a2a000c2d990cf03260ac480a830d1fda06142a98173203603b428e923f09da401a041c11100cf005c00480bf0cea019c00b8009017e089c44a8fb1099202545fa80e9107200ec43a4067802e002405f808b1129011e00180bf172d005e00b90c913ad005e13380bf008d002600b80bf0012011e10d89d6802f00240858089000609040c9801704a2492405440178006002408585a502ae2bf2004c00b010e01fc05f851101061d94494874d20c2044c04485b3015600240798ed3276604440134009810e01fc04480ab07ba16cc05f851101061d94494874f216205d43a690610e9641bc0178113011a0be4064822f19420d0433180091bd637dc0388df306c6042409a80cd00ce0e4c161854509c6148429186e101a50026044808700fe02fc28880830eca24a43a5906f015603241178341194202343a690610e9e42c42d9839d00120e9407d82e3002e0464187838b0a4e092c038811506c6400a00bc393010e01fc04483dd017e1444041876512521d3483081130b66005c04d804681f70e4c04380ab017e044c187838b020601c4246814e8013021c00440c9810e020c0898dbd1e960e94004408d810e01fc04483dd017e1444041876512521d3483081130b6613a42aa85451b7a3d341c9808c8157021c03f80bf0a22020c3b289290e9a41843a790b1022602242d9830b01f613a46de8545074a3d2a043d2490a56021a054c089000616cc00590cf0155021e1bb80830152002c05280bf05ee022428887af000616cc01d8193015609042aa820b05f21d2c3a6906f20c243d4161854509c6125c2908afd010e189c9e3807908d608b444180c9102502ae74f8f531e9a3d0c2a983d102e5020e05f8083012a070a041c0890a2216cc03f8113048a24a43a7874d216241840ba80830a8a002c274857b04263b246f5800982220022041c2130b661444044807f048a24a43a790b102ea044c0418fea8153000c8674089817e404405581131bf602a403f85110b664ecc4038755011224a2055c0bf2022089c0558fb3023a01940d088b0823b02fc808863d24924072055c2e30c863f3c0324089817e01fc1228089015304447d94089817e19d405f81130042002c03f82451db216cc28889390e9a41849d99010804f002c012400982260484081807f004e002440288070e361d5403980ab1831002605f85b309c618cc288807f00122f4c05580888013048403f8917232e02a40048295053e241414390df02bd04664cf8f1481db02fc04e901b052614745fa80ec822704440894115837a1d22089c0bf044e3f3c032924f0f990446458810b817e0984085821b0b4a4cf4088807f0226275c03286750c7e0b1c3b282510a3a0474419411397a6275a088c5a5017e4cf410d810b13ae02fc0328a6314964acc2f582c6821702fc0d0407f9ce6002c70c807f02b6056472a86311b1d01fe739810b1cf601fc31e8e7680ff002c70c810b1cf62ba43a9872f0dca39cc2239269020e39243ed807f1ce24424227847e8217123473b8511001638640858e73022200fc05f80691caa190c0ad829f108a060a088c3931cf239dc288851d001638640858e73050239240838299022221ec21d84450e961d347388e750eda41842ec86a7247e184c31982b70a8e138c72a84eb0b6a056c0c1827f14e604ba088c113022a363c739815b1caa00fc5768110822b044c0ac8e728227044c90941119ce6074c08841138a2239da088c6311ca9043e05f858c8217048439640bf932e02fc1d4803f0e1e00e2071c51b007e052206cc809239a11dc20040bf800600fc49b40b58a3600fc06c40b18a2e04da03bc51700ed027604e8ed6814300dc08f408d874a023204dc07102c10236187807100ce400a042c47900c745c4032405b80ea4e4202bc47511f101362228443000d0126193832b040500b629f8064802b00f489981a909ee131c262823323ca028494386970d82417424c400ba5d6002c00a81af075214d415a805721c2054a010c17d1b1d00560058015074e008200ac00b002a058c28e82b905023dec00a854920060ea46fa80f5201e00ac14b887b0e961db409984d8804306bc1d44015802a18cc01e802105724a74307918d156618540a682a6804300843ce8015802a) (ReplayFast.packedGroup 6 0x19f42fc805906b2017457a802f0452000c030801501460164171867d143a275c5569139106100be017803f84be01aa017c67d002a028c02e805905c62bd450e897d10621e443a1884d0322282c0b4816f14b219e45d4401580b20d6400a82b7005e0cf200ac01500b6016401783591162092402e82e30052015c42b401580b222c402e8015000600fc7db8124807f003402c804106b200bc7e289a71752421c0068041005e4d540c6805d00b200fc0018225098e072c1db902c80830104045805906b200bc02e803f180a275c95084c302f5010602e8015000622b400683a900b201040db835900ba0b8c1b8806514aa287407c88f88083016486e802f809200bc02c88b121e23edc034402f80b222c40248189056e0ad406a824906b222dc12e8041060e0b34126802900b200fc036817b04da1124017406d80ba275a020c059116203540248359116e09740c4805d05f609a44968041001a0ea2020c059007e0054001805b00820342024c0590cde0c9c13380490b5e01a6010805d968a01641ac805c80b7000c02d806080c70034454405d80ba063a02fc00300c20054201805a80bb01740e3800d22e6071202ec05923ca1b040e4405b80ba000c02d876900d1016e02f806300ba28ac02c835905c60054593893500da21dc02d83bb0f221d0c0378b49166e24d443980dd167601cc0bc80bb033901ce05189a10d3a4bb2037c0a3126a07ec37b84df19d62cdc24d92ed134101a6515917100d228ac02c835900de45cc02d406f9456017c226801507f2018c02c82e300062cb41fb92ff165101a602f8063145601641ac82e311de21dc3c8874300d2016c051818f089a126c4bb92ed146501a6515806322e223bc0f7805905c6000c58d859907d6207a02fc0630dd60cfc02e8a2b03f60164171801500be01b4034806f11de2c7c58d81ef10ee19842cc87890f16207c070882513521de445a849b0c6a137c592406f802a017402f806d00c6016417183f9125e2cac0f7894b150901b659783f9164d01a602e80030ed1017e02e800300d21da402f4069945601748b8805906b2016c46783710146018c1718873126a2d045a4887701f21e4459d8743070e05dc10f89a102de4d8c59b405f80d2017c58f849f146501a602f84a309522cca02fca2b00b20d6402d88cf0776028c06b806303f601a402f80bb0182194c133405f91ae017a034c6451451018e02c8359142101765a28a2a808b0a94058404381ee0172020c015001a13cc1cb877e805f033c4d5402d847e00e2015c0bf2679008609c801580b20b8c043800301ca00bc05180690a2a011414a802d07260084015820d0ea61c6c3f78073002a15cc2b8824100820194031835303de010c0e5406380d601a400a825f010e15c45118b4514390106035825f22e228740169171008a016401780a30726008414a80690a2a00ac10680150482021c2b8857301ca1d4c38d80730fde0b8c0f7887700862ab200ac06b04be0052016c06b04be00b400ac771002900b6035825f00d2021c2b98a1300d2021c2b988ef00d201641718087243200bc051802d0056011414a8515041a09042b885730ea61fbc02081ef00862ab404285c100c5010e3c487810f221d0c19583351412458c021897b07e225f2021c16d226a062c09484b0808300b4035825f008a0a54034851500b20b8c043800301ca28444e688ed0eba0cfc0f788770bae01040218791066a050419588cc805b00840068df900d609240228295005e016401f802d011a177c0e082b7055201ec0528da505b6372c6fa89530ea100b6043800d1bf21dc4016406b91620162022c02f008a03dc100805906b222c4628805d20d6096419e8211066d01160178c6b00b203dc07f804500d621241ac8c51040a0a7402e833680d701a400181d6808b01b478c800d1bf201140178c6b1dae01a428a805901ca03dc07f806f00d60564807406f812a0272036c02f00da4b44010406d805e003402c806901fe03dc63580a50a2a03940378e9500da026410687530e3601cc0ac8f1481330a6477e80958bb6094c08d406f805e4b44022802f001a31ac052805901ca025403782bd0e3a201c4468359243501b6968802e80d3016401f800d1bf640640348f1b00da0262034c059007e01a4017829518d63b64152901d05323e042ed877b01ce045c10e409980b200fc034802f052a31ac76c82991f020a9480e9019001a37ec01580e5012a03dc15e80ff023501a60178059007e01a43268ed880d3016401f800d1bf600ac80c8511041a1d4c38d80e5202205641d28072805f016401f800d00fe01a40be8675048a00bc036c3a5202100be006807f00b200fc034817d0eca022c46c80450cea14441228359005e03940368095275e0a5415e871d0606201c0574069801a016445881b313ad0166006803880270a540098ae6802b4e6c00189d900ca275c4e588e1002a07ec0f786d9110a11e423885990b0227344ea87dd13a1005600a80031142275c0348003168a072c80840158006228403489d9005a2174133800d0042275c470818f03662d140ac81cb002a3b62006c00d23410086010800d0c6203f40808037002238e496d8081139a0284054809b052202cc0dc8065060a0b52010c03906b200840058da48043099c2bb803f1bf6000c0108dfd0792036c0e54021807e)) (q (ReplayFast.packedGroup 5 0x3c02a8a32802b18fc2db80f11fc5003e00c903309220f342f58e83002a015c7ab4001801601f405a815d08d6001c0ad8001001e0f344774001801601f432180b5074e19047f38007006201dc05b81d305b6041408481070e9640a4000904d0bca014c7918ec110a2092415e828f0286099a00cd0331fea0bac22080712041003e320864302ca01347ff80712071001e0128007001e19047724005800a0182009c005008500468648009806600160048011000a019c07740118012011c02d400b8072008c00580130c6603d48d0828d00a2013c0088019054e1ce40314011808e020c0084013802600e2008c70f006e004402482a6802700dc829807c8017009c00580370026414c3e640139f62009401889971f46004c0c2802918321d34830850d01ea04343878f9a8053091409f8d1f00fd004e07a802b004a3ec40098fb508de07aa009c14b00fe00940188fb10a1a265c0148167041a004c239402b829601fc92487cc804f00dc01390531f6900a63a690611f6204340da8f9a804f3ec407a863d004e3ebc34184430016179c01289050dfd009e0388fab008a009a011c039132e00dc82980c4804300cc561802f00422af400483ff00ce2b02010c02f000a2b0400483fb157d0076927803906b200cc2fe8603024600aa00cd0c90065005e0878017017e006402c807e803302fc019833300bd005e01f8333017e00ca007c1b10049001600280bf110e07fc9e182270b464cf46168017006e012c1d3833d00ba4ae404f801d0112003c71181de802f00e4002c0bf03fe01d41d48c2d05c64f0c44385a3002e0064004839306120c1c14a8023207a0dc405f85b3054e00ec032808f000a03ac70181551c090016002802101f200a201dc2a7017e12cc4c54023817e089c2d180910076008c020828305c2025c06f40178b46006401e80810072005c37e80bf185a310200ac0310029000e001809280ab000c02a40638006036202fc00302e101762bb870480b7000c1b540598006104202bc00320b101262bb92f68087000c67c40418aee412201fc003018500ce0018270805f000c45540238aee008a014c00311450086001889c801b000c4524005911e000e001805f0041000e00181f300b2003401f802f0176069c05c81ad0336096c07b8267049215dc014904904720ea40028032804300848b8803f008200be0178002808300fc2bb80f70006069405c8b0f00b100be0f9806280430084433805906b2000c0f9800d218e0164133804306020ca413440158482031c0c3400380ba0a2401f802f0006018400a80a300ba287447c897d14c61bac0ca8a7313e60cac505402f80ba) (q (ReplayFast.packedGroup 3 0x280a001c011001a000c4eb400180120ccc008800d12fa00044eb40038002001400a8a62800300240018023014e061403c835900020cc40038019006a414405e40038026002401c800b014e000c00b801f003a0c9c198835b004a006c00381850432003c09382971c210096490802500c9000e348801f030a00b41ac82b700060cda013c32f06b202b400340158ae2003400a8a36804b038c17882ec804700248d080788043078c003401998d60cbc9944015880e1b8c2578199103a210c89f400f8012432447c400793e6001c8648020800f0d3c0044001801602dc05a807d02ba001c1c9846b00020e9c00a8077006e) (ReplayFast.packedGroup 2 0x300220024007897d000201944cc802680030034008800500022ab4001897d00161b8c004800f065e001c17e85ef025627fc25f832514162ec413a87770d0900360088a4a8017000400189830012003c197800706b2002c01082e705fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29917 : (runProg 6 (evenMask 217) (s29917,get4 s29917 0) p29917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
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
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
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
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z7817,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5245 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2040,(R Z6011 u108 108),Z2040,Z2040⟩,⟨Z2998,(R Z6874 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4646,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1262,(R Z5371 u86 86),Z1262,Z1262⟩,⟨(R Z2267 u48 48),Z6262,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3188,(R Z7027 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4938 u76 76) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5732 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),Z6600,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z7334,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5071 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,(R Z5818 u106 106),Z1798,Z1798⟩,⟨Z2779,Z6713,Z2779,Z2779⟩,⟨Z3589,(R Z7616 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R (R Z7834 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R Z965 u84 84),(R (R Z5266 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2107,Z6067,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z6900,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z244,(R (R (R Z4775 u20 20) u84 84) u102 102),Z244,Z244⟩,⟨(R u18 Z1303 18),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2355,Z6292,Z2355,Z2355⟩,⟨(R u94 Z3219 94),(R Z7077 u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z459,(R (R Z4998 u48 48) u76 76),Z459,Z459⟩,⟨Z1499,(R (R Z5757 u48 48) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2595 49),(R Z6631 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z7395 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z708,Z5156,Z708,Z708⟩,⟨Z1836,Z5837,Z1836,Z1836⟩,⟨(R u127 Z2837 127),Z6736,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3651,Z7658,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1083 18),(R (R (R Z5288 u20 20) u48 48) u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2146,Z6099,Z2146,Z2146⟩,⟨Z3087,Z6945,Z3087,Z3087⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4884 u106 106),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1364,Z5534,Z1364,Z1364⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6431 u108 108),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z7138 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5027 u76 76) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5782,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2668,(R Z6656 u108 108),Z2668,Z2668⟩,⟨Z3455,Z7459,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z737 15),(R Z5179 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5856,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2884 u24 24),Z6789,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3701,(R Z7681 u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4202 u20 20) u84 84),Z141,Z141⟩,⟨(R u88 Z1217 88),(R (R (R Z5308 u20 20) u48 48) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2237 u108 108),Z6155,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7002 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,Z5630,Z1393,Z1393⟩,⟨(R (R Z2505 u104 104) u108 108),Z6488,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),(R Z7160 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z588,(R Z5046 u76 76),Z588,Z588⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5801 u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6684 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3528,Z7488,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5212 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,Z5931,Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z6850,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,(R Z7789 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R Z7821 u104 104),(R u1 Z9 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R (R Z5249 u20 20) u84 84) u102 102),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z2049,(R Z6019 u116 116),Z2049,Z2049⟩,⟨Z3009,(R Z6881 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z199 1),(R Z4694 u48 48),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1274,(R Z5379 u86 86),Z1274,Z1274⟩,⟨Z2319,Z6270,Z2319,Z2319⟩,⟨(R Z3201 u30 30),(R Z7031 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5738,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6610 u108 108),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3321,(R Z7338 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z689,(R (R Z5084 u48 48) u86 86),Z689,Z689⟩,⟨(R Z1812 u97 97),(R Z5822 u106 106),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2801 u86 86),Z6719,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3614,Z7622,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R Z7841 u116 116),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5272 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2122,(R Z6075 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z6925 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,(R (R Z4795 u48 48) u86 86),Z262,Z262⟩,⟨(R u94 Z1315 94),(R (R Z5412 u48 48) u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2365,(R Z6330 u108 108),Z2365,Z2365⟩,⟨(R u94 Z3223 94),Z7095,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z472,(R (R Z5008 u48 48) u76 76),Z472,Z472⟩,⟨(R u94 Z1532 94),(R Z5761 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2609 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3395,Z7421,Z3395,Z3395⟩⟩,⟨⟨Z715,(R Z5162 u102 102),Z715,Z715⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5841 u106 106),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R Z6745 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,Z7665,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1129,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨Z2155,Z6112,Z2155,Z2155⟩,⟨Z3096,(R Z6964 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z308 15),Z4892,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R (R Z5552 u102 102) u106 106),Z1371,Z1371⟩,⟨Z2401,Z6444,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z7145 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5032 u48 48) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5788,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2672 u20 20),(R Z6664 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,Z7466,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1923 u97 97),Z5860,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6810,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3710,(R Z7769 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4227 u20 20) u84 84) u106 106),Z159,Z159⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5312 u20 20) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2245,Z6163,Z2245,Z2245⟩,⟨(R u127 Z3151 127),Z7008,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z364,(R (R (R Z4925 u20 20) u76 76) u84 84),Z364,Z364⟩,⟨Z1398,(R Z5691 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2514 49),(R Z6575 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R Z7166 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,(R (R Z5053 u48 48) u76 76),Z618,Z618⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R Z5805 u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,⟨(R u113 Z2745 113),(R Z6691 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R Z7575 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5222 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,Z5959,Z2016,Z2016⟩,⟨Z2966,Z6855,Z2966,Z2966⟩,⟨Z3743,Z7796,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R (R Z7825 u104 104) u108 108),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5258 u20 20) u84 84),Z917,Z917⟩,⟨(R Z2054 u48 48),Z6027,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z3015 u106 106),Z6888,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4743 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1286,Z1286⟩,⟨Z2338,Z6278,Z2338,Z2338⟩,⟨(R u94 Z3210 94),Z7036,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4970 u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u30 30),(R Z5743 u48 48),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6616,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3326,(R Z7374 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z695 u30 30),Z5142,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1817 u97 97),(R Z5828 u48 48),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6726 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3618,Z7629,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3861,(R (R Z7846 u108 108) u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1063,(R (R (R Z5277 u20 20) u84 84) u102 102),Z1063,Z1063⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6082 u108 108),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3068,Z6931,Z3068,Z3068⟩⟩,⟨⟨Z269,(R Z4868 u102 102),Z269,Z269⟩,⟨(R u94 Z1321 94),(R Z5417 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2369 u48 48),(R Z6339 u116 116),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3234 63),Z7106,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z481,(R (R Z5014 u76 76) u106 106),Z481,Z481⟩,⟨(R u94 Z1539 94),(R Z5768 u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2634 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7427 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R Z5168 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1887,(R Z5845 u106 106),Z1887,Z1887⟩,⟨Z2855,(R Z6772 u104 104),Z2855,Z2855⟩,⟨Z3689,(R (R Z7670 u104 104) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4022 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2191,Z6140,Z2191,Z2191⟩,⟨(R Z3119 u116 116),Z6973,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4899 u48 48),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,Z5572,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6460,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7152 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5037 u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5793 u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2705 49),Z6672,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3493,(R Z7472 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,(R Z5864 u48 48),Z1932,Z1932⟩,⟨(R u49 Z2921 49),Z6816,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3722,(R Z7776 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4574 u48 48),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5337 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2252,Z6168,Z2252,Z2252⟩,⟨(R u127 Z3162 127),(R Z7016 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1406,(R Z5719 u102 102),Z1406,Z1406⟩,⟨(R u49 Z2521 49),(R Z6583 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3293 127),Z7295,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5059 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R Z5809 u102 102),Z1765,Z1765⟩,⟨Z2768,Z6699,Z2768,Z2768⟩,⟨Z3557,Z7603,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2027 u104 104),Z5982,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2986,Z6862,Z2986,Z2986⟩,⟨Z3749,(R Z7803 u108 108),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R (R Z7830 u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5262 u20 20) u84 84),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2084,Z6038,Z2084,Z2084⟩,⟨(R u63 Z3019 63),(R Z6894 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1296 18),(R (R Z5388 u86 86) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2347,Z6286,Z2347,Z2347⟩,⟨Z3215,Z7067,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4987 u48 48) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1480 94),Z5750,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2572 113),Z6623,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R (R Z7380 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z703 94),(R Z5150 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1826,(R Z5832 u48 48),Z1826,Z1826⟩,⟨(R u63 Z2814 63),Z6730,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,Z7652,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7850 u116 116),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5282 u20 20) u84 84) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2139,Z6088,Z2139,Z2139⟩,⟨Z3080,(R Z6939 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z275,(R Z4879 u48 48),Z275,Z275⟩,⟨(R u94 Z1333 94),(R Z5517 u48 48),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2378,Z6416,Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R Z7113 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5022 u76 76) u102 102) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5775 u48 48),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2652,(R Z6648 u104 104),Z2652,Z2652⟩,⟨Z3439,Z7433,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z731 15),(R Z5172 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,(R Z5851 u106 106),Z1896,Z1896⟩,⟨Z2876,Z6784,Z2876,Z2876⟩,⟨Z3694,(R Z7675 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5303 u20 20) u48 48) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨(R (R Z3123 u108 108) u116 116),Z6978,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4913 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,(R Z5604 u48 48),Z1388,Z1388⟩,⟨Z2496,(R Z6476 u108 108),Z2496,Z2496⟩,⟨(R u127 Z3260 127),(R Z7156 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z580,(R Z5042 u76 76),Z580,Z580⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5797 u102 102) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2727 113),(R (R Z6679 u108 108) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,(R Z7481 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1939,(R Z5871 u48 48),Z1939,Z1939⟩,⟨(R u113 Z2946 113),(R Z6822 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3729,(R Z7780 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4606 u48 48) u102 102),Z180,Z180⟩,⟨Z1241,(R Z5363 u86 86),Z1241,Z1241⟩,⟨Z2262,Z6244,Z2262,Z2262⟩,⟨(R u127 Z3166 127),(R Z7020 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R (R Z4933 u20 20) u48 48) u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1420 u20 20),Z5727,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2527 113),(R Z6592 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z7304 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1788,(R (R Z5813 u48 48) u102 102),Z1788,Z1788⟩,⟨Z2775,(R Z6707 u116 116),Z2775,Z2775⟩,⟨Z3572,(R Z7612 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5234 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2033,(R Z6003 u104 104),Z2033,Z2033⟩,⟨Z2990,(R (R Z6866 u104 104) u116 116),Z2990,Z2990⟩,⟨Z3769,(R Z7811 u108 108),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,(R (R Z7818 u104 104) u108 108),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5246 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2042,(R Z6012 u108 108),Z2042,Z2042⟩,⟨Z3002,(R (R Z6875 u108 108) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4658 u48 48) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1264,(R (R Z5373 u86 86) u102 102),Z1264,Z1264⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨Z3194,(R (R Z7028 u108 108) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4939 u76 76) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1443 u76 76),(R (R Z5734 u48 48) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2534 113),(R Z6603 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7335,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5072 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,(R (R Z5819 u48 48) u106 106),Z1799,Z1799⟩,⟨Z2781,Z6715,Z2781,Z2781⟩,⟨Z3591,(R Z7617 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3843,(R Z7835 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z966 u84 84),(R (R Z5267 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2108,Z6068,Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z6917,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,(R (R Z4778 u20 20) u84 84),Z247,Z247⟩,⟨Z1304,(R (R Z5404 u48 48) u86 86),Z1304,Z1304⟩,⟨Z2356,Z6316,Z2356,Z2356⟩,⟨Z3220,(R Z7079 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z463,(R Z5000 u76 76),Z463,Z463⟩,⟨(R u94 Z1527 94),(R Z5758 u102 102),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2596 49),(R Z6632 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z7396 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u94 Z709 94),(R Z5157 u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1837,(R Z5838 u106 106),Z1837,Z1837⟩,⟨(R u127 Z2840 127),Z6740,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R Z7660 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1086,(R (R Z5290 u20 20) u84 84),Z1086,Z1086⟩,⟨Z2148,Z6100,Z2148,Z2148⟩,⟨Z3091,Z6959,Z3091,Z3091⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4885 u48 48) u106 106),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1366,(R Z5538 u48 48),Z1366,Z1366⟩,⟨(R Z2397 u106 106),Z6436,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),(R Z7142 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z512,(R (R Z5029 u76 76) u106 106),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5783 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z6659,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,(R Z7461 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z738 15),Z5180,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5857 u48 48),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2885 u24 24),(R Z6790 u116 116),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3703,(R Z7685 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4210 u20 20) u84 84),Z146,Z146⟩,⟨(R u88 Z1218 88),(R (R (R Z5309 u20 20) u48 48) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2238 u108 108),Z6156,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7004 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,(R (R (R Z4922 u20 20) u76 76) u84 84),Z349,Z349⟩,⟨Z1394,(R Z5648 u48 48),Z1394,Z1394⟩,⟨(R u49 Z2509 49),Z6490,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7163 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z589,(R (R Z5047 u48 48) u76 76),Z589,Z589⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6686 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3531,Z7569,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1978,Z5938,Z1978,Z1978⟩,⟨(R u113 Z2956 113),(R Z6851 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3739,(R Z7790 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R Z7822 u104 104),(R u1 Z12 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R (R Z5254 u20 20) u48 48) u84 84),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R Z2051 u48 48),(R Z6020 u116 116),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3012 u106 106),(R Z6882 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4710 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1282,(R Z5380 u86 86),Z1282,Z1282⟩,⟨Z2326,Z6272,Z2326,Z2326⟩,⟨(R Z3202 u30 30),Z7032,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4946 u76 76) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R Z5739 u48 48),Z1447,Z1447⟩,⟨Z2541,(R Z6611 u108 108),Z2541,Z2541⟩,⟨Z3322,(R Z7340 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z692 u30 30),(R Z5098 u48 48),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1813 u97 97),(R Z5824 u48 48),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6722,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3615,(R (R Z7624 u108 108) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3854,(R (R Z7843 u108 108) u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1025,(R (R (R Z5273 u20 20) u48 48) u84 84),Z1025,Z1025⟩,⟨Z2128,(R Z6076 u104 104),Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R Z6927 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z263,Z4815,Z263,Z263⟩,⟨Z1317,(R (R Z5413 u48 48) u86 86),Z1317,Z1317⟩,⟨Z2366,(R Z6331 u108 108),Z2366,Z2366⟩,⟨Z3224,(R Z7100 u104 104),Z3224,Z3224⟩⟩,⟨⟨Z475,(R Z5009 u76 76),Z475,Z475⟩,⟨(R u94 Z1533 94),Z5763,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2610 49),(R Z6639 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,Z7422,Z3397,Z3397⟩⟩,⟨⟨(R u94 Z716 94),(R Z5165 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1871,(R Z5842 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6746,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3677,(R Z7667 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1142,(R (R (R (R Z5294 u20 20) u48 48) u84 84) u106 106),Z1142,Z1142⟩,⟨(R Z2157 u34 34),Z6120,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3101,(R Z6968 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z309 15),Z4893,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,(R Z5562 u48 48),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6445,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7149 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5034 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5789 u102 102) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2673 u20 20),Z6667,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3488,(R (R Z7469 u104 104) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1926,Z5861,Z1926,Z1926⟩,⟨Z2912,(R Z6811 u104 104),Z2912,Z2912⟩,⟨Z3713,(R Z7773 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4238 u20 20) u48 48) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5327 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2246,Z6164,Z2246,Z2246⟩,⟨(R u127 Z3152 127),(R Z7011 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z366,(R (R (R Z4926 u20 20) u76 76) u84 84),Z366,Z366⟩,⟨Z1400,Z5696,Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R Z6576 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z7170 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5056 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5806 u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2750,(R Z6692 u116 116),Z2750,Z2750⟩,⟨Z3543,Z7576,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5224 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2022,Z5960,Z2022,Z2022⟩,⟨Z2977,(R Z6856 u104 104),Z2977,Z2977⟩,⟨Z3745,(R (R Z7798 u104 104) u108 108),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R (R Z7826 u104 104) u108 108),(R u65 Z21 65)⟩,⟨Z937,(R (R (R Z5259 u20 20) u84 84) u102 102),Z937,Z937⟩,⟨(R Z2055 u48 48),Z6028,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3016 u106 106),Z6889,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4745 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R (R Z5384 u86 86) u102 102),Z1287,Z1287⟩,⟨Z2342,Z6280,Z2342,Z2342⟩,⟨Z3211,Z7056,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4975 u48 48) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u30 30),Z5745,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2546 49),(R Z6618 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R Z7377 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z696 u30 30),(R Z5144 u48 48),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1818,Z5829,Z1818,Z1818⟩,⟨Z2806,Z6727,Z2806,Z2806⟩,⟨Z3619,(R Z7630 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R (R Z7847 u108 108) u116 116),(R u65 Z62 65)⟩,⟨Z1065,(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),Z1065,Z1065⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6083 u108 108),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨Z270,(R (R Z4872 u48 48) u102 102),Z270,Z270⟩,⟨Z1324,Z5418,Z1324,Z1324⟩,⟨(R Z2370 u48 48),(R Z6340 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3235 63),Z7109,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z483,(R (R Z5017 u48 48) u76 76),Z483,Z483⟩,⟨(R u94 Z1542 94),(R Z5769 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2635 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3433,(R Z7429 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z727 15),Z5169,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,(R (R Z5847 u48 48) u106 106),Z1892,Z1892⟩,⟨Z2859,(R Z6776 u116 116),Z2859,Z2859⟩,⟨Z3690,(R Z7671 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4034 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R (R Z5298 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2212,(R Z6143 u104 104),Z2212,Z2212⟩,⟨(R Z3120 u108 108),Z6974,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4900 u48 48),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R Z5573 u48 48),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6464,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7153 u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5038 u48 48) u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5794 u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),(R Z6674 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R Z7473 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R Z5865 u48 48),Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z6817,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3725,(R (R Z7777 u104 104) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4586,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1235,(R Z5341 u86 86),Z1235,Z1235⟩,⟨Z2256,Z6234,Z2256,Z2256⟩,⟨(R u127 Z3163 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1407,(R (R Z5721 u48 48) u102 102),Z1407,Z1407⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6584 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3294 127),Z7298,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5062 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R Z5810 u102 102),Z1783,Z1783⟩,⟨Z2769,Z6700,Z2769,Z2769⟩,⟨Z3560,Z7604,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5231 u20 20) u48 48) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2028 u104 104),Z5996,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2987,(R Z6863 u104 104),Z2987,Z2987⟩,⟨Z3756,(R Z7808 u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R (R Z7831 u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z960,(R (R Z5263 u20 20) u84 84),Z960,Z960⟩,⟨Z2086,Z6040,Z2086,Z2086⟩,⟨(R u63 Z3024 63),(R Z6896 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1297 18),(R (R Z5389 u86 86) u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2348,Z6287,Z2348,Z2348⟩,⟨(R u94 Z3216 94),Z7070,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4988 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1481 94),(R Z5753 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6624,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3357,(R Z7381 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u94 Z705 94),Z5152,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1827,(R Z5833 u48 48),Z1827,Z1827⟩,⟨(R u63 Z2815 63),Z6732,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3645,(R Z7653 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3873,(R Z7852 u116 116),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1074 u86 86),(R (R (R Z5283 u20 20) u84 84) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2140,(R Z6091 u116 116),Z2140,Z2140⟩,⟨Z3083,(R Z6941 u108 108),Z3083,Z3083⟩⟩,⟨⟨Z284,Z4881,Z284,Z284⟩,⟨(R Z1338 u82 82),Z5518,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2384,Z6419,Z2384,Z2384⟩,⟨(R u63 Z3242 63),(R Z7115 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5023 u76 76) u102 102),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5778,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2653,(R Z6651 u104 104),Z2653,Z2653⟩,⟨Z3451,Z7453,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5174 u48 48) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R Z5852 u106 106),Z1897,Z1897⟩,⟨(R Z2881 u24 24),Z6785,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3696,(R Z7678 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4174 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R (R Z5304 u20 20) u84 84),Z1171,Z1171⟩,⟨Z2231,(R Z6150 u108 108),Z2231,Z2231⟩,⟨Z3124,(R Z6979 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z341 79),(R Z4915 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,Z5605,Z1389,Z1389⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6482 u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3261 127),(R Z7157 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z581,(R (R Z5043 u48 48) u76 76),Z581,Z581⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5798 u48 48) u102 102) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2731 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,Z7484,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1940,Z5872,Z1940,Z1940⟩,⟨(R u113 Z2947 113),(R Z6824 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3730,(R Z7781 u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4611 u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1242,(R (R Z5364 u86 86) u102 102),Z1242,Z1242⟩,⟨(R Z2263 u48 48),Z6246,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3175,(R Z7021 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z390,(R (R (R Z4934 u20 20) u76 76) u84 84),Z390,Z390⟩,⟨Z1424,(R Z5728 u48 48),Z1424,Z1424⟩,⟨(R u113 Z2529 113),Z6595,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),Z7305,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5068 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1789,(R Z5814 u102 102),Z1789,Z1789⟩,⟨Z2776,(R Z6708 u116 116),Z2776,Z2776⟩,⟨Z3575,(R (R Z7613 u104 104) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5236 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2034,(R Z6004 u104 104),Z2034,Z2034⟩,⟨Z2991,(R Z6867 u104 104),Z2991,Z2991⟩,⟨Z3771,(R Z7812 u116 116),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R Z7819 u104 104),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5247 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2043,Z6015,Z2043,Z2043⟩,⟨Z3004,(R Z6876 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4678 u48 48),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1265,(R Z5374 u86 86),Z1265,Z1265⟩,⟨Z2300,(R Z6266 u104 104),Z2300,Z2300⟩,⟨(R Z3199 u30 30),(R Z7029 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z406,(R (R Z4942 u76 76) u86 86),Z406,Z406⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5735 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2536 113),(R Z6604 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,(R Z7336 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z5074 u86 86),Z671,Z671⟩,⟨Z1808,(R Z5820 u106 106),Z1808,Z1808⟩,⟨Z2790,Z6716,Z2790,Z2790⟩,⟨Z3595,(R Z7618 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7836 u108 108),Z35⟩,⟨(R Z967 u84 84),(R (R (R Z5268 u20 20) u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2109,Z6071,Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z6920,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z256,(R (R (R Z4780 u20 20) u48 48) u84 84),Z256,Z256⟩,⟨(R u18 Z1308 18),(R Z5406 u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2357,Z6318,Z2357,Z2357⟩,⟨(R u94 Z3221 94),Z7080,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z469,(R (R Z5003 u76 76) u102 102),Z469,Z469⟩,⟨(R u94 Z1529 94),(R Z5759 u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2597 49),(R (R Z6634 u104 104) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z7397,Z3380,Z3380⟩⟩,⟨⟨(R u94 Z711 94),(R Z5159 u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1838,(R (R Z5839 u48 48) u106 106),Z1838,Z1838⟩,⟨(R u127 Z2841 127),(R Z6741 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3663,(R Z7662 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1095 18),(R (R Z5291 u20 20) u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2149,Z6106,Z2149,Z2149⟩,⟨Z3093,Z6962,Z3093,Z3093⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4889,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1369,Z5539,Z1369,Z1369⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6440 u116 116),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),Z7143,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5030 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5784 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u20 20),Z6660,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3458,(R Z7463 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z739 15),Z5181,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z5858 u48 48),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u88 Z2889 88),Z6791,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3704,(R Z7686 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4214 u20 20) u84 84),Z148,Z148⟩,⟨(R u88 Z1228 88),(R (R Z5310 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2240 u108 108),(R Z6159 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3138 63),(R Z7006 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z353,(R (R (R Z4923 u20 20) u76 76) u84 84),Z353,Z353⟩,⟨Z1395,(R Z5659 u48 48),Z1395,Z1395⟩,⟨(R u49 Z2510 49),Z6491,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R (R Z7164 u108 108) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z590,(R (R Z5051 u48 48) u76 76),Z590,Z590⟩,⟨(R u98 Z1754 98),(R (R Z5803 u48 48) u102 102),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2743 113),(R Z6687 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R Z7571 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5218 u20 20) u48 48) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,Z5955,Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z6853 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3741,(R Z7794 u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3813,(R (R Z7823 u104 104) u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z5255 u20 20) u84 84),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R Z2052 u48 48),Z6023,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3013,Z6883,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z201 1),(R Z4714 u48 48),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1283,(R Z5381 u86 86),Z1283,Z1283⟩,⟨Z2327,(R Z6274 u108 108),Z2327,Z2327⟩,⟨(R Z3203 u30 30),(R Z7034 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4948 u48 48) u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1468 u30 30),Z5740,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2542 49),(R Z6612 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z7341,Z3324,Z3324⟩⟩,⟨⟨Z693,Z5109,Z693,Z693⟩,⟨(R Z1814 u97 97),Z5826,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6723,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3616,(R Z7625 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7844 u108 108),(R u1 Z40 1)⟩,⟨(R Z1046 u17 17),(R (R Z5275 u20 20) u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6079,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),(R Z6929 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z267,(R Z4822 u48 48),Z267,Z267⟩,⟨Z1318,(R (R Z5414 u48 48) u86 86),Z1318,Z1318⟩,⟨Z2367,(R Z6332 u108 108),Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z7104 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z478,(R Z5010 u76 76),Z478,Z478⟩,⟨(R u94 Z1536 94),Z5766,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2632 113),(R Z6640 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z7425,Z3417,Z3417⟩⟩,⟨⟨(R u94 Z717 94),Z5166,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1873,(R (R Z5843 u48 48) u106 106),Z1873,Z1873⟩,⟨(R u127 Z2850 127),Z6747,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,(R (R Z7668 u104 104) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2158 u34 34),Z6136,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3110,Z6969,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z317 15),(R Z4894 u48 48),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1376,(R (R Z5568 u48 48) u106 106),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6446,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z7150,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5035 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6668,Z2700,Z2700⟩,⟨Z3489,(R Z7470 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5198 u20 20) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1927,Z5862,Z1927,Z1927⟩,⟨(R u49 Z2914 49),Z6812,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3718,Z7774,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4246 u20 20) u84 84),Z163,Z163⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5333 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2250,Z6166,Z2250,Z2250⟩,⟨(R u127 Z3153 127),(R Z7013 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4927 u20 20) u76 76) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1401,Z5700,Z1401,Z1401⟩,⟨(R u49 Z2516 49),Z6580,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3291 127),(R Z7171 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z5807 u48 48) u102 102),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2753,Z6695,Z2753,Z2753⟩,⟨Z3553,Z7577,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5225 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2024 u104 104),Z5966,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2978,(R Z6860 u116 116),Z2978,Z2978⟩,⟨Z3746,(R (R Z7800 u104 104) u116 116),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7827 u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z5260 u20 20) u84 84),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z2056 u48 48),Z6031,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3017 u106 106),Z6892,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4747 u48 48) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,(R (R (R Z5386 u48 48) u86 86) u102 102),Z1288,Z1288⟩,⟨Z2344,(R Z6282 u116 116),Z2344,Z2344⟩,⟨(R u94 Z3212 94),(R Z7061 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4976 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1478 94),(R Z5747 u48 48),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6619 u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3328,(R (R Z7378 u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z697 u30 30),(R Z5148 u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1824,Z5830,Z1824,Z1824⟩,⟨(R u63 Z2808 63),(R Z6728 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,(R Z7631 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R Z7848 u108 108),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5279 u20 20) u84 84) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2135 u97 97),(R Z6084 u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3073,Z6937,Z3073,Z3073⟩⟩,⟨⟨Z272,(R Z4876 u106 106),Z272,Z272⟩,⟨(R u94 Z1326 94),(R Z5460 u48 48),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2372 u48 48),Z6343,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3238 63),Z7110,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z484,(R Z5020 u76 76),Z484,Z484⟩,⟨(R u94 Z1545 94),(R (R Z5770 u48 48) u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2636 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z7431 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z728 15),Z5170,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1893,(R (R Z5848 u48 48) u106 106),Z1893,Z1893⟩,⟨Z2870,Z6777,Z2870,Z2870⟩,⟨Z3691,(R Z7672 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5299 u20 20) u48 48) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,(R Z6144 u104 104),Z2214,Z2214⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6975 u104 104),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1383,(R Z5581 u48 48),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6467 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7154 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5040 u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1629 u30 30),(R Z5795 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2707 49),(R Z6675 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z7479 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,(R Z5869 u48 48),Z1934,Z1934⟩,⟨(R u113 Z2940 113),Z6820,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3726,(R Z7778 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4590 u102 102),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1236,(R (R Z5348 u48 48) u86 86),Z1236,Z1236⟩,⟨Z2257,Z6236,Z2257,Z2257⟩,⟨(R u127 Z3164 127),(R Z7018 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z380,(R (R (R Z4931 u20 20) u76 76) u84 84),Z380,Z380⟩,⟨Z1410,(R Z5723 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2525 113),Z6588,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z7299,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5063 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1786,(R (R Z5811 u48 48) u102 102),Z1786,Z1786⟩,⟨Z2773,(R Z6703 u116 116),Z2773,Z2773⟩,⟨Z3561,(R Z7605 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5232 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,Z5999,Z2029,Z2029⟩,⟨Z2988,(R (R Z6864 u104 104) u108 108),Z2988,Z2988⟩,⟨Z3763,(R (R Z7809 u108 108) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7832 u104 104),(R u65 Z28 65)⟩,⟨Z961,(R (R (R Z5264 u20 20) u48 48) u84 84),Z961,Z961⟩,⟨Z2104,Z6051,Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6898 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4773 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R (R Z5393 u48 48) u86 86),Z1298,Z1298⟩,⟨Z2353,Z6288,Z2353,Z2353⟩,⟨Z3217,Z7074,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z450 65),(R Z4989 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1482 94),(R (R Z5754 u102 102) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6627,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3359,(R Z7382 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z706,(R Z5153 u48 48),Z706,Z706⟩,⟨Z1828,Z5835,Z1828,Z1828⟩,⟨(R u63 Z2826 63),Z6733,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3647,(R Z7655 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3874,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1075,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1075,Z1075⟩,⟨Z2142,(R Z6092 u116 116),Z2142,Z2142⟩,⟨Z3085,Z6942,Z3085,Z3085⟩⟩,⟨⟨(R Z294 u86 86),Z4882,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1341,Z5532,Z1341,Z1341⟩,⟨Z2390,(R Z6423 u104 104),Z2390,Z2390⟩,⟨(R u63 Z3244 63),Z7116,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5024 u76 76) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5779 u48 48),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2658,(R Z6652 u104 104),Z2658,Z2658⟩,⟨Z3452,(R Z7454 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z734 15),(R Z5175 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R Z5853 u48 48),Z1911,Z1911⟩,⟨(R Z2882 u24 24),(R Z6786 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3697,(R (R Z7679 u108 108) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R (R Z5305 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2235,(R Z6151 u108 108),Z2235,Z2235⟩,⟨(R u63 Z3125 63),Z6980,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4917 u48 48) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6484 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),(R Z7158 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z585,(R Z5044 u76 76),Z585,Z585⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5799 u102 102) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2732 113),(R Z6682 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R Z7486 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1944,Z5903,Z1944,Z1944⟩,⟨(R u113 Z2952 113),(R Z6826 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3732,(R Z7784 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4619 u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1259 u17 17),(R (R Z5369 u48 48) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2264 u48 48),Z6248,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3177,(R Z7022 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1427,Z5730,Z1427,Z1427⟩,⟨(R u113 Z2530 113),Z6596,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z7325 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5069 u20 20) u48 48) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1796,(R Z5815 u102 102),Z1796,Z1796⟩,⟨Z2777,Z6711,Z2777,Z2777⟩,⟨Z3578,(R Z7614 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5237 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2036,Z6008,Z2036,Z2036⟩,⟨Z2992,(R Z6868 u104 104),Z2992,Z2992⟩,⟨Z3774,(R Z7815 u116 116),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R (R Z7820 u104 104) u116 116),(R u1 Z8 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R Z5248 u20 20) u84 84),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨Z2046,Z6016,Z2046,Z2046⟩,⟨Z3006,Z6879,Z3006,Z3006⟩⟩,⟨⟨Z194,Z4690,Z194,Z194⟩,⟨Z1273,(R (R Z5378 u48 48) u86 86),Z1273,Z1273⟩,⟨Z2318,(R Z6268 u104 104),Z2318,Z2318⟩,⟨(R Z3200 u30 30),(R Z7030 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5736 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7337,Z3320,Z3320⟩⟩,⟨⟨Z676,(R (R Z5081 u86 86) u106 106),Z676,Z676⟩,⟨Z1809,(R Z5821 u106 106),Z1809,Z1809⟩,⟨(R Z2800 u102 102),Z6718,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3613,(R Z7620 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,Z7839,(R u1 Z36 1)⟩,⟨Z969,(R (R (R Z5270 u20 20) u84 84) u106 106),Z969,Z969⟩,⟨Z2121,Z6072,Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z6923,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z261,(R (R Z4782 u20 20) u84 84),Z261,Z261⟩,⟨(R Z1311 u30 30),(R Z5410 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2358,(R Z6323 u104 104),Z2358,Z2358⟩,⟨(R u94 Z3222 94),Z7081,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z471,(R (R Z5005 u76 76) u106 106),Z471,Z471⟩,⟨(R u94 Z1530 94),(R Z5760 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2598 49),(R (R Z6635 u104 104) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,Z7415,Z3392,Z3392⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z5161 u48 48) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u98 Z1848 98),(R Z5840 u106 106),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2846 127),Z6744,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7664 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5292 u20 20) u84 84) u106 106),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2152,Z6108,Z2152,Z2152⟩,⟨Z3094,Z6963,Z3094,Z3094⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4890 u48 48),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1370,(R Z5547 u48 48),Z1370,Z1370⟩,⟨(R (R Z2400 u102 102) u106 106),Z6443,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),Z7144,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5031 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5787,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u20 20),(R Z6663 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3462,(R Z7465 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5859 u48 48),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u88 Z2900 88),Z6792,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3706,Z7687,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z150,(R (R (R Z4218 u20 20) u84 84) u102 102),Z150,Z150⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5311 u20 20) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2241,(R Z6160 u116 116),Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7007,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z354,(R (R (R Z4924 u20 20) u76 76) u84 84),Z354,Z354⟩,⟨Z1397,(R Z5683 u48 48),Z1397,Z1397⟩,⟨(R u49 Z2511 49),Z6572,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z7165 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z591,(R (R Z5052 u48 48) u76 76),Z591,Z591⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R Z5804 u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,⟨(R u113 Z2744 113),(R Z6688 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3538,(R Z7573 u108 108),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5219 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2015,Z5956,Z2015,Z2015⟩,⟨Z2965,Z6854,Z2965,Z2965⟩,⟨Z3742,(R Z7795 u116 116),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u65 Z19 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z5256 u20 20) u84 84),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2053,Z6024,Z2053,Z2053⟩,⟨(R Z3014 u106 106),Z6886,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,(R (R Z5382 u86 86) u102 102),Z1285,Z1285⟩,⟨Z2328,(R Z6276 u108 108),Z2328,Z2328⟩,⟨Z3208,(R Z7035 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4950 u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1469 u30 30),Z5741,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2543 49),Z6615,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z7368,Z3325,Z3325⟩⟩,⟨⟨(R Z694 u30 30),Z5112,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1815 u97 97),Z5827,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6724 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3617,(R Z7626 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3860,(R Z7845 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1048 u17 17),(R (R Z5276 u20 20) u84 84),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6080,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),Z6930,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z268,(R Z4864 u48 48),Z268,Z268⟩,⟨(R u94 Z1320 94),(R Z5415 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2368,Z6336,Z2368,Z2368⟩,⟨(R u63 Z3233 63),Z7105,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z480,(R Z5013 u76 76),Z480,Z480⟩,⟨(R u94 Z1538 94),Z5767,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2633 113),(R (R Z6641 u104 104) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z7426,Z3418,Z3418⟩⟩,⟨⟨Z719,Z5167,Z719,Z719⟩,⟨Z1874,(R Z5844 u106 106),Z1874,Z1874⟩,⟨(R u127 Z2852 127),Z6767,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3686,(R Z7669 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,Z6139,Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),Z6970,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4898 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1377,(R Z5569 u106 106),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6447,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z7151,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5036 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R (R Z5792 u48 48) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2701 49),Z6671,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3491,(R (R Z7471 u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5199 u20 20) u84 84) u86 86) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1928,(R Z5863 u48 48),Z1928,Z1928⟩,⟨(R u49 Z2920 49),Z6814,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,Z7775,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4279 u86 86) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5336 u48 48) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2251,Z6167,Z2251,Z2251⟩,⟨(R u127 Z3154 127),Z7015,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1404,(R Z5710 u106 106),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R Z6582 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),Z7172,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5058 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R Z5808 u102 102),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,⟨Z2767,Z6696,Z2767,Z2767⟩,⟨Z3555,(R Z7598 u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5226 u20 20) u84 84) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2025 u104 104),Z5968,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2984,Z6861,Z2984,Z2984⟩,⟨Z3747,(R Z7802 u104 104),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7829 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R (R Z5261 u20 20) u84 84) u106 106),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4751 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1290 18),(R (R Z5387 u86 86) u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2345,(R Z6283 u116 116),Z2345,Z2345⟩,⟨(R u94 Z3213 94),Z7066,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4980 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),(R Z5748 u48 48),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6620 u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3351,(R Z7379 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z702,Z5149,Z702,Z702⟩,⟨Z1825,Z5831,Z1825,Z1825⟩,⟨(R u63 Z2811 63),Z6729,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,Z7632,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3866,(R Z7849 u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1071 u86 86),(R (R (R (R Z5281 u20 20) u48 48) u84 84) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2137,Z6087,Z2137,Z2137⟩,⟨Z3074,Z6938,Z3074,Z3074⟩⟩,⟨⟨Z273,Z4878,Z273,Z273⟩,⟨(R u94 Z1327 94),Z5509,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2377,Z6347,Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R Z7111 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5021 u76 76) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5773 u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R Z2645 u116 116),(R Z6647 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3437,Z7432,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z730 15),Z5171,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1894,(R Z5850 u106 106),Z1894,Z1894⟩,⟨Z2871,Z6781,Z2871,Z2871⟩,⟨Z3692,(R Z7673 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4106 u48 48) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z5301 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,Z6147,Z2229,Z2229⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6977 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4911 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1387,(R Z5599 u102 102),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6474 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z579,(R (R Z5041 u76 76) u106 106),Z579,Z579⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5796 u102 102) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),(R Z6676 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R (R Z7480 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5204 u20 20) u48 48) u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1938,(R Z5870 u48 48),Z1938,Z1938⟩,⟨(R u113 Z2943 113),Z6821,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3727,(R (R Z7779 u104 104) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4594 u102 102) u106 106),Z174,Z174⟩,⟨Z1238,(R Z5350 u86 86),Z1238,Z1238⟩,⟨Z2258,Z6242,Z2258,Z2258⟩,⟨(R u127 Z3165 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1413,(R Z5725 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2526 113),(R Z6591 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z7302 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1787,(R (R Z5812 u48 48) u102 102),Z1787,Z1787⟩,⟨Z2774,(R Z6704 u116 116),Z2774,Z2774⟩,⟨Z3570,Z7611,Z3570,Z3570⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5233 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2031,Z6000,Z2031,Z2031⟩,⟨Z2989,(R Z6865 u104 104),Z2989,Z2989⟩,⟨Z3765,(R Z7810 u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R Z7833 u108 108),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5265 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2105,Z6054,Z2105,Z2105⟩,⟨(R u127 Z3045 127),Z6899,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4774 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1302 18),(R (R Z5397 u86 86) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2354,Z6290,Z2354,Z2354⟩,⟨(R u94 Z3218 94),(R Z7075 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4995 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R Z5756 u102 102),Z1490,Z1490⟩,⟨Z2594,Z6628,Z2594,Z2594⟩,⟨Z3372,(R Z7390 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z707 94),Z5154,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1835,Z5836,Z1835,Z1835⟩,⟨(R u127 Z2834 127),Z6735,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3649,(R Z7657 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u18 Z1082 18),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2143,Z6095,Z2143,Z2143⟩,⟨Z3086,(R Z6943 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R Z295 u102 102),(R Z4883 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1343,(R Z5533 u102 102),Z1343,Z1343⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6430 u108 108),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),Z7117,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5025 u48 48) u76 76) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5781,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2664,(R Z6655 u108 108),Z2664,Z2664⟩,⟨Z3454,(R Z7458 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z735 15),Z5178,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,Z5855,Z1912,Z1912⟩,⟨(R Z2883 u24 24),(R Z6788 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3699,(R Z7680 u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4191 u20 20) u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),(R (R (R Z5307 u20 20) u48 48) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2236 u108 108),(R Z6152 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3126 63),Z6981,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4919 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,Z5627,Z1392,Z1392⟩,⟨(R Z2504 u104 104),Z6487,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,Z7159,Z3264,Z3264⟩⟩,⟨⟨Z587,(R Z5045 u76 76),Z587,Z587⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5800 u102 102) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6683 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,(R Z7487 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5208 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1949 u34 34),Z5907,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2953 113),Z6827,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3733,(R (R Z7788 u108 108) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4642,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1260 u17 17),(R Z5370 u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2265 u48 48),Z6260,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3182,(R Z7024 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1433,Z5731,Z1433,Z1433⟩,⟨(R u113 Z2531 113),Z6599,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),Z7331,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5070 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1797,(R Z5817 u106 106),Z1797,Z1797⟩,⟨Z2778,Z6712,Z2778,Z2778⟩,⟨Z3582,(R (R Z7615 u104 104) u116 116),Z3582,Z3582⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5243 u20 20) u48 48) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2037,(R Z6010 u108 108),Z2037,Z2037⟩,⟨Z2995,(R Z6871 u116 116),Z2995,Z2995⟩,⟨Z3793,(R Z7816 u116 116),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29917 ok29917)
