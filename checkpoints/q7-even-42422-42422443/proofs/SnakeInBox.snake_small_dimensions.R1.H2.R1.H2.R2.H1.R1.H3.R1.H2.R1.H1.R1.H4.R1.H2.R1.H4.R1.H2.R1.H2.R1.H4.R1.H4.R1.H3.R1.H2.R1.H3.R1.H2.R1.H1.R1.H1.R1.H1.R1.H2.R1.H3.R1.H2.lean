import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s19994 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7379472327789397770256) (lf 90117) (lf 90117)) (node (lf 8633913991695816810658) (lf 738667308729532428) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 8389369885) (lf 3391773)) (node (node (lf 9597722763) (lf 9298059818845317169180) (lf 9597722763) (lf 9597722763)) (node (lf 16443154611) (lf 1098959680723976212) (lf 16443154611) (lf 16443154611)) (lf 136904835899593) (lf 3162451)) (node (node (lf 14161207443) (lf 16912449620) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 118758664798250) (lf 1728707) (lf 1728707)) (lf 16309182643) (lf 107212048072720)) (node (node (lf 121506572181645) (lf 14093639762) (lf 121506572181645) (lf 121506572181645)) (node (lf 102158438020456222141603906) (lf 16376332404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846119099) (lf 1135001675037114412))) (node (node (node (lf 1597579) (lf 927827290380009496) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 9002776796880513089548) (lf 11611234469) (lf 11611234469)) (lf 1925349) (lf 3162407)) (node (node (lf 95118293049483) (lf 100067235512366) (lf 95118293049483) (lf 95118293049483)) (node (lf 16577388711) (lf 1098997066267262996) (lf 16577388711) (lf 16577388711)) (lf 15772246187) (lf 3162467)) (node (node (lf 85771907383428) (lf 9297969755648862617644) (lf 85771907383428) (lf 85771907383428)) (node (lf 8486466154191170060422) (lf 9003056036550084984874) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298276040563618513076) (lf 878297595318222876)) (node (node (lf 1269903) (lf 6567707497755597504520) (lf 1269903) (lf 1269903)) (node (lf 12618104422856248573974) (lf 1099005860212736104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139105000128732) (lf 963877535123947578))) (node (node (node (lf 738671712145571973) (lf 810742494416699416) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1433773) (lf 127552744914956) (lf 1433773) (lf 1433773)) (lf 7852597349) (lf 3195187)) (node (node (lf 11745222795) (lf 136351522422836) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550600218) (lf 11006345252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175194287) (lf 3178869)) (node (node (lf 10330320810210796666888) (lf 837768492375031860) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 99740291233317385788735498) (lf 13288128572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577880247) (lf 13087719478)) (node (node (lf 10773348923200854310916) (lf 93467615510536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16711885001) (lf 8658067577) (lf 117660831105108))) (node (node (node (lf 13745036271623) (lf 119857237147676) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929043885775664726162) (lf 972867689397911572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16577798375) (lf 3162439)) (node (node (lf 9731940489) (lf 138550948364346) (lf 9731940489) (lf 9731940489)) (node (lf 33538661785629) (lf 1098997067341004836) (lf 33538661785629) (lf 33538661785629)) (lf 16175194345) (lf 3391869)) (node (node (lf 14698373275) (lf 1135020364117213262) (lf 14698373275) (lf 14698373275)) (node (lf 13893198023) (lf 120959567364166) (lf 13893198023) (lf 13893198023)) (lf 16712114409) (lf 16107044931)) (node (node (lf 127005875364007) (lf 9127690248) (lf 127005875364007) (lf 127005875364007)) (lf 138003407790235) (lf 3408145) (lf 981863889643962384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150359758868735950864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 8560027917512914272268) (lf 1417261) (lf 1417261)) (lf 139103053766813) (lf 3522845)) (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 16443154597) (lf 14496727060) (lf 16443154597) (lf 16443154597)) (lf 1080992019110461640) (lf 3359063)) (node (node (lf 1220629) (lf 136354072559706) (lf 1220629) (lf 1220629)) (node (lf 98530627489893313900199942) (lf 1098971775351881770) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 68727597867061) (lf 1335320)) (node (node (lf 120956816408716) (lf 884831) (lf 120956816408716) (lf 120956816408716)) (node (lf 102158438020456222074355730) (lf 15570141288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68727732019261) (lf 837768497676632116))) (node (node (node (lf 1089541) (lf 11543085080) (lf 1089541) (lf 1089541)) (node (lf 95119165653132) (lf 801717706734059532) (lf 95119165653132) (lf 95119165653132)) (lf 1925351) (lf 3309863)) (node (node (lf 702640716170477700) (lf 11677630510) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968320663) (lf 9003056024455457079316) (lf 135801968320663) (lf 135801968320663)) (lf 68727060930605) (lf 3342691)) (node (node (lf 98966516703364) (lf 9150485875051465343020) (lf 98966516703364) (lf 98966516703364)) (node (lf 14564270279) (lf 97863783120946) (lf 14564270279) (lf 14564270279)) (lf 1135043461982748852) (lf 107212853379100)) (node (node (lf 2214830097) (lf 8117233999950018412552) (lf 2214830097) (lf 2214830097)) (lf 135804250415303) (lf 16980541660) (lf 1135014320964337722))) (node (node (node (lf 4765048839) (lf 927840484519739416) (lf 4765048839) (lf 4765048839)) (node (lf 1417361) (lf 972888579582279692) (lf 1417361) (lf 1417361)) (lf 7852564517) (lf 3326259)) (node (node (lf 13892968591) (lf 113261912113206) (lf 13892968591) (lf 13892968591)) (node (lf 138001260044443) (lf 90167201726500) (lf 138001260044443) (lf 138001260044443)) (lf 16040911023) (lf 3342709)) (node (node (lf 1261025489527668744) (lf 981883680853753908) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1053962173196812426) (lf 14764703804) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9150697582724241866934) (lf 13422362691)) (node (node (lf 125906229502117) (lf 972875385174114312) (lf 125906229502117) (lf 125906229502117)) (lf 104575551798932480008470554) (lf 3187075) (lf 981902377450422358))) (node (node (node (lf 9740205143286557491204) (lf 6641602571436743295004) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538661834789) (lf 972868788909555732) (lf 33538661834789) (lf 33538661834789)) (lf 16040911015) (lf 3342663)) (node (node (lf 1204243) (lf 119860189937736) (lf 1204243) (lf 1204243)) (node (lf 11658617006051033448476) (lf 1098968476817391652) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 7852679219) (lf 3506557)) (node (node (lf 33537050976269) (lf 1044909887320743944) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893165199) (lf 120959835799626) (lf 13893165199) (lf 13893165199)) (lf 2056315) (lf 16912769148)) (node (node (lf 1035923583015338118) (lf 9002956938666584981512) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1126020867820175514) (lf 3522833) (lf 702640712344371216)))) (node (node (node (node (lf 1335429) (lf 8043591143241168617488) (lf 1335429) (lf 1335429)) (node (lf 33538124898317) (lf 91268860657676) (lf 33538124898317) (lf 33538124898317)) (lf 778327) (lf 3490079)) (node (node (lf 13624500363) (lf 113261241024556) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 134150351650836) (lf 1499191) (lf 1499191)) (lf 1925227) (lf 3359067)) (node (node (lf 46730922074117) (lf 138555109113976) (lf 46730922074117) (lf 46730922074117)) (node (lf 118211393167559) (lf 14496907306) (lf 118211393167559) (lf 118211393167559)) (lf 112434676557187077582389300) (lf 109964249595928)) (node (node (lf 270351) (lf 6051162634893771505672) (lf 270351) (lf 270351)) (node (lf 1089990970752647314) (lf 1044953874094161990) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 68726792364093) (lf 1135006073083625524))) (node (node (node (lf 2483134469) (lf 12482723864) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 1044912086343712780) (lf 11745452199) (lf 11745452199)) (lf 1990891) (lf 3260715)) (node (node (lf 774704907479523460) (lf 138550143057966) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2039991) (lf 972870989006585892) (lf 2039991) (lf 2039991)) (lf 7584211051) (lf 3285391)) (node (node (lf 5838921751) (lf 9298122878036193493036) (lf 5838921751) (lf 5838921751)) (node (lf 15638143177) (lf 120958225186866) (lf 15638143177) (lf 15638143177)) (lf 7986896951) (lf 11544059948)) (node (node (lf 352291) (lf 6567779555349635563528) (lf 352291) (lf 352291)) (lf 1108004270019068102) (lf 1007735) (lf 981894683016511560))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (node (lf 131953073684624) (lf 8560280119092047478796) (lf 131953073684624) (lf 131953073684624)) (lf 134155989721252) (lf 3522871)) (node (node (lf 10035172900632860393480) (lf 136351656640566) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 137451504222362) (lf 115459727441956) (lf 137451504222362) (lf 137451504222362)) (lf 62129856946281) (lf 3424633)) (node (node (lf 3959644179) (lf 837769591886659638) (lf 3959644179) (lf 3959644179)) (node (lf 7315480589) (lf 14496399420) (lf 7315480589) (lf 7315480589)) (lf 1693423836756623476) (lf 1335380)) (node (node (lf 1026915284114751620) (lf 990866690986704904) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 138003542139091) (lf 3260675) (lf 1135026965952036954))) (node (node (node (lf 109960357789828) (lf 7379508363183486566428) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987412517) (lf 97866467393556) (lf 64324987412517) (lf 64324987412517)) (lf 9076870068535266164902) (lf 3391821)) (node (node (lf 5570207763) (lf 13825114190) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 91266713354278) (lf 516155) (lf 516155)) (lf 16577896691) (lf 3408255)) (node (node (lf 85837127537679366701088780) (lf 11006631972) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16174932169) (lf 14497235026) (lf 16174932169) (lf 16174932169)) (lf 16980599027) (lf 819749701120606252)) (node (node (lf 32438747504683) (lf 1044909887589253128) (lf 32438747504683) (lf 32438747504683)) (lf 68725718605909) (lf 3293461) (lf 100065222246416)))) (node (node (node (node (lf 1335431) (lf 774704900767711256) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 972870987395973132) (lf 59927477723173) (lf 59927477723173)) (lf 942183) (lf 3227941)) (node (node (lf 3020038157) (lf 131952938975276) (lf 3020038157) (lf 3020038157)) (node (lf 12282388647) (lf 972892978165727252) (lf 12282388647) (lf 12282388647)) (lf 16040943819) (lf 3293533)) (node (node (lf 83418980840616371454885892) (lf 810742496564248620) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 127007486173319) (lf 134151828045866) (lf 127007486173319) (lf 127007486173319)) (lf 139104933028069) (lf 119859854393368)) (node (node (lf 188431) (lf 8117197971152999383048) (lf 188431) (lf 188431)) (node (lf 64327672045589) (lf 990902975944425546) (lf 64327672045589) (lf 64327672045589)) (lf 114852675792889672121417788) (lf 107214598209590))) (node (node (node (lf 11074084997) (lf 14630469656) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 111060070252556) (lf 16040452263) (lf 16040452263)) (lf 1990819) (lf 3359023)) (node (node (lf 5301739535) (lf 113261777895476) (lf 5301739535) (lf 5301739535)) (node (lf 33539064487979) (lf 7305712384087305895972) (lf 33539064487979) (lf 33539064487979)) (lf 7449731119) (lf 3457393)) (node (node (lf 14429642887) (lf 9297978763947629002798) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 118759202062386) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 13087653934)) (node (node (lf 1400995) (lf 738665112927502344) (lf 1400995) (lf 1400995)) (lf 1108003719927611542) (lf 2056439) (lf 963883583041880142))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 6567779561946705330196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7047274535) (lf 3277117)) (node (node (lf 1224996691971768328) (lf 12482936890) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723570860085) (lf 11006738468) (lf 68723570860085) (lf 68723570860085)) (lf 1657395039200723052) (lf 3539321)) (node (node (lf 10537361547) (lf 981894675970031688) (lf 10537361547) (lf 10537361547)) (node (lf 182526178721804) (lf 134148204101692) (lf 182526178721804) (lf 182526178721804)) (lf 16712130805) (lf 14631067738)) (node (node (lf 30239724199943) (lf 115457848393736) (lf 30239724199943) (lf 30239724199943)) (lf 138003542139035) (lf 3350935) (lf 810727101253746704))) (node (node (node (lf 2885787659) (lf 819740899725983772) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299797) (lf 9002812830075578630164) (lf 64325524299797) (lf 64325524299797)) (lf 13282196222757368004680) (lf 3408207)) (node (node (lf 10403094675) (lf 138552290541646) (lf 10403094675) (lf 10403094675)) (node (lf 614467) (lf 1044953871946678310) (lf 614467) (lf 614467)) (lf 16577880275) (lf 1335363)) (node (node (lf 85837127663781805736230924) (lf 778300) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1646737) (lf 134154512400466) (lf 1646737) (lf 1646737)) (lf 16846315739) (lf 107213927120940)) (node (node (lf 102816082665643) (lf 972858892767887372) (lf 102816082665643) (lf 102816082665643)) (lf 68725718605853) (lf 3473689) (lf 131951059927056))))) (node (node (node (node (node (lf 548869) (lf 774698306382430224) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 90169349013516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12839492372788973043740) (lf 3440925)) (node (node (lf 10403029131) (lf 1080949679992766492) (lf 10403029131) (lf 10403029131)) (node (lf 99517816152213) (lf 108861583835156) (lf 99517816152213) (lf 99517816152213)) (lf 136905372803273) (lf 3195219)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 990885382684377130) (lf 1630279) (lf 1630279)) (lf 9224480056519836713138) (lf 963877532305375248)) (node (node (lf 86321998758028) (lf 1769567) (lf 86321998758028) (lf 86321998758028)) (node (lf 102157552558725185994768402) (lf 127558113624156) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9298289549712696230074) (lf 1135014320024813612))) (node (node (node (lf 1335443) (lf 963856087935844376) (lf 1335443) (lf 1335443)) (node (lf 11611234445) (lf 801717703512834060) (lf 11611234445) (lf 11611234445)) (lf 1990885) (lf 3211559)) (node (node (lf 95118293082253) (lf 102266258800686) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577388695) (lf 990873289130475540) (lf 16577388695) (lf 16577388695)) (lf 1126030764498567338) (lf 3195235)) (node (node (lf 98966516703378) (lf 9297978762848117375020) (lf 98966516703378) (lf 98966516703378)) (node (lf 8486466157489704943750) (lf 1098971775352274986) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1135043461982863540) (lf 878301993364799516)) (node (node (lf 1237135) (lf 666607515668217864) (lf 1237135) (lf 1237135)) (lf 119311441748167) (lf 16980590836) (lf 981891933633462330))) (node (node (node (lf 1105927) (lf 94563637493784) (lf 1105927) (lf 1105927)) (node (lf 16174669997) (lf 9396125708) (lf 16174669997) (lf 16174669997)) (lf 7047258149) (lf 3227955)) (node (node (lf 13892706443) (lf 138550545711156) (lf 13892706443) (lf 13892706443)) (node (lf 102816351084699) (lf 118758262145060) (lf 102816351084699) (lf 102816351084699)) (lf 16040943823) (lf 3228021)) (node (node (lf 1261025489527685140) (lf 900818887158333492) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1053962173398212802) (lf 13556596796) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16577781975) (lf 12483584058)) (node (node (lf 10773348927598900822020) (lf 972870987127537672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 136354006221000) (lf 8658067569) (lf 119859854393428))) (node (node (node (lf 13745036271621) (lf 131951865233436) (lf 13745036271621) (lf 13745036271621)) (node (lf 8929061900174174208146) (lf 8560027921910960783380) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15638257863) (lf 3211591)) (node (node (lf 9731940489) (lf 113263120072776) (lf 9731940489) (lf 9731940489)) (node (lf 68723570810925) (lf 990882085223497764) (lf 68723570810925) (lf 68723570810925)) (lf 1974511) (lf 3416479)) (node (node (lf 8043618171440365453450) (lf 1135039055815114836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16040714443) (lf 13288439878) (lf 16040714443) (lf 16040714443)) (lf 16712114393) (lf 16107724912)) (node (node (lf 127005338427527) (lf 134149546344456) (lf 127005338427527) (lf 127005338427527)) (lf 1126020867820241098) (lf 3440913) (lf 85771570872336)))) (node (node (node (node (lf 1106053) (lf 9297933711458680799248) (lf 1106053) (lf 1106053)) (node (lf 33538124898341) (lf 738667311950757900) (lf 33538124898341) (lf 33538124898341)) (lf 16980353181) (lf 3359007)) (node (node (lf 13624270987) (lf 100067101294636) (lf 13624270987) (lf 13624270987)) (node (lf 16443154581) (lf 120956211920916) (lf 16443154581) (lf 16443154581)) (lf 1117020816129425608) (lf 3408215)) (node (node (lf 46730922074131) (lf 138553095848026) (lf 46730922074131) (lf 46730922074131)) (node (lf 98531217785703672605851654) (lf 108863060230186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528305913909) (lf 1597464)) (node (node (lf 120956816359564) (lf 16375513183) (lf 120956816359564) (lf 120956816359564)) (node (lf 1089990970954113218) (lf 134155988795496) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 68727329366109) (lf 927848737702264884))) (node (node (node (lf 1409359877) (lf 11677319192) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 9395732492) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3326247)) (node (node (lf 774698310208405636) (lf 119858445107246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107986125593821334) (lf 747687702123823140) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7584194605) (lf 3211625)) (node (node (lf 1237015) (lf 9298059827641410191404) (lf 1237015) (lf 1237015)) (node (lf 15638012103) (lf 1098976173398392882) (lf 15638012103) (lf 15638012103)) (lf 2023543) (lf 963877533110681628)) (node (node (lf 2214797329) (lf 8559955857719852957704) (lf 2214797329) (lf 2214797329)) (lf 119311441649815) (lf 1056891) (lf 927851487487967304))) (node (node (node (lf 9597689991) (lf 98961684070424) (lf 9597689991) (lf 9597689991)) (node (lf 1974445) (lf 1044953870201847820) (lf 1974445) (lf 1974445)) (lf 16443580645) (lf 3359031)) (node (node (lf 7600842263877932630150) (lf 12214501430) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816283967642) (lf 1098968476816998436) (lf 102816283967642) (lf 102816283967642)) (lf 16040714415) (lf 3252619)) (node (node (lf 1269787) (lf 1080962874132299828) (lf 1269787) (lf 1269787)) (node (lf 8634058124478159274122) (lf 15570108476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2039929) (lf 13423370312)) (node (node (lf 125906229436549) (lf 8560090965708674318344) (lf 125906229436549) (lf 125906229436549)) (lf 104576584825608357357961242) (lf 3195139) (lf 981902379597906006))) (node (node (node (lf 79174032212100) (lf 7379472334386467536924) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538661834773) (lf 765693304540315668) (lf 33538661834773) (lf 33538661834773)) (lf 16577781959) (lf 3162443)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (node (lf 11658900734477227950124) (lf 765703200144965670) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 7986896947) (lf 3539325)) (node (node (lf 51129237020685) (lf 9395757068) (lf 51129237020685) (lf 51129237020685)) (node (lf 16040714383) (lf 127556905664586) (lf 16040714383) (lf 16040714383)) (lf 8389615707) (lf 16913031292)) (node (node (lf 1035927981061849222) (lf 1044953869933412360) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1126020317460381850) (lf 3178773) (lf 94567664025616)))) (node (node (node (node (lf 1597573) (lf 9297978747454954586128) (lf 1597573) (lf 1597573)) (node (lf 59927477723179) (lf 747674511205515276) (lf 59927477723179) (lf 59927477723179)) (lf 778319) (lf 3522847)) (node (node (lf 1155085) (lf 11543412780) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 972886381095862292) (lf 65424633258023) (lf 65424633258023)) (lf 7315742795) (lf 3391835)) (node (node (lf 46732801155093) (lf 6862999537914772619308) (lf 46732801155093) (lf 46732801155093)) (node (lf 127007486189767) (lf 120957688315946) (lf 127007486189767) (lf 127007486189767)) (lf 112434676543674628493180980) (lf 13086916632)) (node (node (lf 221207) (lf 630578718649188360) (lf 221207) (lf 221207)) (node (lf 64327672045651) (lf 990900776921169990) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672658419804) (lf 1135014320561684532))) (node (node (node (lf 2483200005) (lf 13422362648) (lf 2483200005) (lf 2483200005)) (node (lf 11745452175) (lf 76973062193164) (lf 11745452175) (lf 11745452175)) (lf 1925315) (lf 3309867)) (node (node (lf 1171471) (lf 100067638165556) (lf 1171471) (lf 1171471)) (node (lf 2039989) (lf 8117333094534983532580) (lf 2039989) (lf 2039989)) (lf 7584211047) (lf 3375473)) (node (node (lf 12282159251) (lf 9150666019036560490540) (lf 12282159251) (lf 12282159251)) (node (lf 14564270217) (lf 11946262578) (lf 14564270217) (lf 14564270217)) (lf 7986798647) (lf 11543273516)) (node (node (lf 417827) (lf 738665109706276872) (lf 417827) (lf 417827)) (lf 972895731106496662) (lf 1007727) (lf 1080973874818842696))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 990868891083964428) (lf 1466419) (lf 1466419)) (lf 1892455) (lf 3359035)) (node (node (lf 1224988445433233416) (lf 138550679928886) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1126002723126591642) (lf 14496858148) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 70926084186217) (lf 3449251)) (node (node (lf 6107127819) (lf 9298239977124063477814) (lf 6107127819) (lf 6107127819)) (node (lf 7315628045) (lf 134154915053628) (lf 7315628045) (lf 7315628045)) (lf 1693419988264583272) (lf 1597524)) (node (node (lf 1026919682161262724) (lf 74774038937608) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 121510733439131) (lf 3285391) (lf 1135039060579942512))) (node (node (node (lf 109960827576454) (lf 810733700471226396) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987412501) (lf 7305712375291212873748) (lf 64324987412501) (lf 64324987412501)) (lf 66528037642343) (lf 3490125)) (node (node (lf 5570256915) (lf 117661569302606) (lf 5570256915) (lf 5570256915)) (node (lf 516151) (lf 111061815083046) (lf 516151) (lf 516151)) (lf 16846332147) (lf 3441023)) (node (node (lf 85837127663781805736280084) (lf 11140849702) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1974479) (lf 120960372670546) (lf 1974479) (lf 1974479)) (lf 16980599019) (lf 837764099630121004)) (node (node (lf 58827831894059) (lf 9003056017858387312648) (lf 58827831894059) (lf 58827831894059)) (lf 51133398294557) (lf 3375385) (lf 109960827043856)))) (node (node (node (node (lf 1597575) (lf 783712100156669976) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 8117333081340843999244) (lf 59926403915789) (lf 59926403915789)) (lf 942187) (lf 3260709)) (node (node (lf 3020136461) (lf 136350985551916) (lf 3020136461) (lf 3020136461)) (node (lf 12282388631) (lf 8117513229723985657876) (lf 12282388631) (lf 12282388631)) (lf 16040943787) (lf 3342685)) (node (node (lf 99516339626131) (lf 7896017206044386557996) (lf 99516339626131) (lf 99516339626131)) (node (lf 8486466157489772093634) (lf 9002902914162754109482) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 139104933028021) (lf 138551552344088)) (node (node (lf 516111) (lf 8559919828922833928200) (lf 516111) (lf 516111)) (node (lf 1531287651155091476) (lf 127557845221480) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 114852565098911132447113276) (lf 1135007172595253302))) (node (node (node (lf 10000375941) (lf 16107044888) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 115458116829196) (lf 131403384971407) (lf 131403384971407)) (lf 8929278100447367282850) (lf 3440943)) (node (node (lf 5301985295) (lf 12080283700) (lf 5301985295) (lf 5301985295)) (node (lf 67624059232307) (lf 972875387053162532) (lf 67624059232307) (lf 67624059232307)) (lf 16175194347) (lf 3482023)) (node (node (lf 14429905047) (lf 7600959373956556062766) (lf 14429905047) (lf 14429905047)) (node (lf 6107553867) (lf 1098997068280528946) (lf 6107553867) (lf 6107553867)) (lf 16712130775) (lf 12080930868)) (node (node (lf 1466531) (lf 9002749773083725561864) (lf 1466531) (lf 1466531)) (lf 14564384969) (lf 2056431) (lf 981897981551394894))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (node (lf 133603213615283) (lf 738671706776043540) (lf 133603213615283) (lf 133603213615283)) (lf 7986798631) (lf 3326269)) (node (node (lf 9731956877) (lf 119859250413626) (lf 9731956877) (lf 9731956877)) (node (lf 33539064438813) (lf 134151425392676) (lf 33539064438813) (lf 33539064438813)) (lf 1657395039200723048) (lf 3187075)) (node (node (lf 12550643867) (lf 9298239987019668127816) (lf 12550643867) (lf 12550643867)) (node (lf 1695823) (lf 111063962566726) (lf 1695823) (lf 1695823)) (lf 16712130793) (lf 14631329882)) (node (node (lf 10847144907794593103878) (lf 14496628744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 138003407855819) (lf 3211529) (lf 837748699420622864))) (node (node (node (lf 5033271307) (lf 7379535384781250838556) (lf 5033271307) (lf 5033271307)) (node (lf 64324987297813) (lf 9932603412) (lf 64324987297813) (lf 64324987297813)) (lf 136905372803303) (lf 3440975)) (node (node (lf 12013707411) (lf 14630469716) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 801734196187250730) (lf 680003) (lf 680003)) (lf 16577880243) (lf 878287698908119056)) (node (node (lf 86322065875085) (lf 7248535612) (lf 86322065875085) (lf 86322065875085)) (node (lf 1974417) (lf 14765719644) (lf 1974417) (lf 1974417)) (lf 16846315707) (lf 963877534184423468)) (node (node (lf 129204227498123) (lf 8117234002149041668108) (lf 129204227498123) (lf 129204227498123)) (lf 8389369941) (lf 3490073) (lf 136349106503696))))) (node (node (node (node (node (lf 155659) (lf 7895981161854204739600) (lf 155659) (lf 155659)) (node (lf 8633913990596238000266) (lf 972867688861040652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 16980353243) (lf 3473693)) (node (node (lf 11476770955) (lf 9298275991627431346204) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 111060607123476) (lf 134702322573461) (lf 134702322573461)) (lf 9150666052579048063176) (lf 3342675)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (node (lf 47834058006599) (lf 1044928579018129450) (lf 47834058006599) (lf 47834058006599)) (lf 2007157) (lf 981891930814890000)) (node (node (lf 990878240020267148) (lf 14764728412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102158438002440724053245970) (lf 14764834908) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2072701) (lf 878304193596047406))) (node (node (node (lf 1597587) (lf 981870486713761816) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 97865930522636) (lf 95119232770189) (lf 95119232770189)) (lf 1876163) (lf 3227943)) (node (node (lf 95118293049477) (lf 109962840309806) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 9003001981259928535060) (lf 100617327796375) (lf 100617327796375)) (lf 7584194661) (lf 3260771)) (node (node (lf 98966046916740) (lf 7379535393577343860780) (lf 98966046916740) (lf 98966046916740)) (node (lf 1646665) (lf 11945869362) (lf 1646665) (lf 1646665)) (lf 1117027414004498612) (lf 900827138327379996)) (node (node (lf 10335993998) (lf 81372987424776) (lf 10335993998) (lf 10335993998)) (lf 135804250415315) (lf 139105000128732) (lf 1080971125435793466))) (node (node (node (lf 2617319431) (lf 1135001672419213336) (lf 2617319431) (lf 2617319431)) (node (lf 1433745) (lf 134149814779916) (lf 1433745) (lf 1433745)) (lf 7852630117) (lf 3277107)) (node (node (lf 11745222791) (lf 102266795671606) (lf 11745222791) (lf 11745222791)) (node (lf 138001260109995) (lf 990882084149493796) (lf 138001260109995) (lf 138001260109995)) (lf 16040943791) (lf 3277173)) (node (node (lf 1261021641035644936) (lf 9298059832039456702516) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 981897982089117834) (lf 14093533244) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577781943) (lf 13422362659)) (node (node (lf 88255274414894044026257412) (lf 8560054936911655288840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1794139) (lf 8658034801) (lf 131954482479188))) (node (node (node (lf 40133852274697) (lf 136349911810076) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061901273685835922) (lf 9002749779680795328532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15638257831) (lf 3227975)) (node (node (lf 1187981) (lf 13422461000) (lf 1187981) (lf 1187981)) (node (lf 68723570810909) (lf 1044925280752042020) (lf 68723570810909) (lf 68723570810909)) (lf 1974505) (lf 3441021)) (node (node (lf 1286173) (lf 9298276037806919712880) (lf 1286173) (lf 1286173)) (node (lf 13893197967) (lf 134153707094086) (lf 13893197967) (lf 13893197967)) (lf 16712016089) (lf 16644333688)) (node (node (lf 819750800901554310) (lf 8560199052099731406856) (lf 819750800901554310) (lf 819750800901554310)) (lf 990912328639266970) (lf 3457297) (lf 6641530507245635469328)))) (node (node (node (node (lf 1138821) (lf 7600869285471334072336) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 9002749775282748817420) (lf 24741897609229) (lf 24741897609229)) (lf 138553297944732) (lf 3440927)) (node (node (lf 11476885643) (lf 102266124582956) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 127553281785876) (lf 134702322458773) (lf 134702322458773)) (lf 1117024664621465800) (lf 3424599)) (node (node (lf 29139004497941) (lf 136355548954736) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217821732469624815622) (lf 111062083518506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727329169461) (lf 107213926793240)) (node (node (lf 270363) (lf 1098987168514752575) (lf 270363) (lf 270363)) (node (lf 981902380672499858) (lf 16375513196) (lf 981902380672499858) (lf 981902380672499858)) (lf 68727329366077) (lf 981891933230809140))) (node (node (node (lf 2483101701) (lf 12080021528) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 118756651532300) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1892547) (lf 3162411)) (node (node (lf 774704907479523466) (lf 131953073193006) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499317) (lf 765702100633337892) (lf 1499317) (lf 1499317)) (lf 8389500973) (lf 3178861)) (node (node (lf 3691192343) (lf 1116987273641623596) (lf 3691192343) (lf 3691192343)) (node (lf 13490512009) (lf 111062620389426) (lf 13490512009) (lf 13490512009)) (lf 8121147479) (lf 1080971123422527516)) (node (node (lf 303139) (lf 666607518889443336) (lf 303139) (lf 303139)) (lf 135804116164807) (lf 1056887) (lf 109964249694280))) (node (node (node (lf 10134560903) (lf 981883680853491736) (lf 10134560903) (lf 10134560903)) (node (lf 16174653585) (lf 118756651925516) (lf 16174653585) (lf 16174653585)) (lf 15638241445) (lf 3424567)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (node (lf 137451504287914) (lf 108862657576996) (lf 137451504287914) (lf 137451504287914)) (lf 8855513644349823500462) (lf 3375481)) (node (node (lf 3959660571) (lf 1135006070466052148) (lf 3959660571) (lf 3959660571)) (node (lf 7315628107) (lf 884796) (lf 7315628107) (lf 7315628107)) (lf 13872528070710259515496) (lf 13825761358)) (node (node (lf 810742502000967812) (lf 9002812823478508863496) (lf 810742502000967812) (lf 810742502000967812)) (lf 104576584825608357357895706) (lf 3219847) (lf 1135024766928781398))) (node (node (node (lf 900799099506311300) (lf 774704903452196892) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299827) (lf 93468420816916) (lf 64325524299827) (lf 64325524299827)) (lf 16577781927) (lf 3244363)) (node (node (lf 1812111379) (lf 136352864600136) (lf 1812111379) (lf 1812111379)) (node (lf 95509714816837451367415836) (lf 11140562982) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8255332403) (lf 3359103)) (node (node (lf 51131384569877) (lf 9396019212) (lf 51131384569877) (lf 51131384569877)) (node (lf 1071970524325265550) (lf 13556875338) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8389615675) (lf 810742501865848876)) (node (node (lf 8486322024707295297670) (lf 1098997065461956616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1810525) (lf 3227925) (lf 95667175669776)))) (node (node (node (node (lf 1138823) (lf 900799095949033488) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 765688906493804556) (lf 59926403964941) (lf 59926403964941)) (lf 1810649) (lf 3178789)) (node (node (lf 24740957921293) (lf 117659287601196) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544503578646) (lf 9002902902068126203924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7315742763) (lf 3490139)) (node (node (lf 46732801187861) (lf 7379508371979579588652) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023109831) (lf 127554758180906) (lf 127008023109831) (lf 127008023109831)) (lf 139104933028083) (lf 117658683621400)) (node (node (lf 221199) (lf 76974940848136) (lf 221199) (lf 221199)) (node (lf 51132995624981) (lf 8117513259410799607882) (lf 51132995624981) (lf 51132995624981)) (lf 114852675792889672658419772) (lf 837769597188259894))) (node (node (node (lf 9463472261) (lf 13825064984) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 1098955282677465100) (lf 16040452267) (lf 16040452267)) (lf 1925283) (lf 3326251)) (node (node (lf 1140973575) (lf 102266661453876) (lf 1140973575) (lf 1140973575)) (node (lf 16644489396) (lf 765702103854563364) (lf 16644489396) (lf 16644489396)) (lf 7584211023) (lf 3408241)) (node (node (lf 14429642899) (lf 9298239971626505338924) (lf 14429642899) (lf 14429642899)) (node (lf 15638012041) (lf 134152364916786) (lf 15638012041) (lf 15638012041)) (lf 7986667575) (lf 13087637548)) (node (node (lf 1351843) (lf 90169080578056) (lf 1351843) (lf 1351843)) (lf 1108004270019068054) (lf 974959) (lf 1135017070347386952))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 1044912086612508684) (lf 32439284441139) (lf 32439284441139)) (lf 7986815079) (lf 3178813)) (node (node (lf 1224996691971784716) (lf 109963645616186) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064504365) (lf 120957285662756) (lf 33539064504365) (lf 33539064504365)) (lf 13577380161132323242088) (lf 3473785)) (node (node (lf 6107389979) (lf 900822185693216826) (lf 6107389979) (lf 6107389979)) (node (lf 182525104832524) (lf 120953527566396) (lf 182525104832524) (lf 182525104832524)) (lf 1693423836756623464) (lf 14362632278)) (node (node (lf 8412526040113556504708) (lf 1098953083654209544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 138003542139083) (lf 3293443) (lf 702640708586242064))) (node (node (node (lf 109960827576452) (lf 8855247889082935050268) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538661720085) (lf 972875385979420692) (lf 33538661720085) (lf 33538661720085)) (lf 66528037642313) (lf 3539277)) (node (node (lf 5570453523) (lf 131955220676686) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 11140956198) (lf 516143) (lf 516143)) (lf 16443662547) (lf 3506559)) (node (node (lf 85837127663781805736280076) (lf 11409285162) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1695889) (lf 127557442535506) (lf 1695889) (lf 1695889)) (lf 16980599003) (lf 878304193461829676)) (node (node (lf 90068884478223274941366282) (lf 6567707499954620760076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8389369947) (lf 3408153) (lf 9664364560)))) (node (node (node (node (lf 1204363) (lf 810733698323546136) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 8560054939110678544396) (lf 59927477723149) (lf 59927477723149)) (lf 106994141370981130044981282) (lf 3309861)) (node (node (lf 80999653353768227677749252) (lf 138550008840236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577388723) (lf 1044953870738718740) (lf 16577388723) (lf 16577388723)) (lf 16846250187) (lf 3318163)) (node (node (lf 99516339626117) (lf 8043591158634331406380) (lf 99516339626117) (lf 99516339626117)) (node (lf 7896134315035445444742) (lf 9002920928561263624234) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 139104664461493) (lf 10940022812)) (node (node (lf 86441664369572614215221262) (lf 630578721870413832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1761367) (lf 134154915053676) (lf 1761367) (lf 1761367)) (lf 114852675792886373586534460) (lf 900827140340645946))) (node (node (node (lf 11074117765) (lf 16643981336) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 14496661516) (lf 131403384938639) (lf 131403384938639)) (lf 1876069) (lf 3506479)) (node (node (lf 9731956871) (lf 119858847760436) (lf 9731956871) (lf 9731956871)) (node (lf 33539064422427) (lf 8560090981101837107236) (lf 33539064422427) (lf 33539064422427)) (lf 16175194343) (lf 3506545)) (node (node (lf 963870385950048390) (lf 819754093865517108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5302214667) (lf 990889781804892210) (lf 5302214667) (lf 5302214667)) (lf 16712130743) (lf 13087703092)) (node (node (lf 1351717) (lf 91268592222216) (lf 1351717) (lf 1351717)) (lf 16711885015) (lf 2023663) (lf 1080977173353726030))) (node (node (node (lf 7305658333200028598407) (lf 10469670940) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6863008549520194945170) (lf 90169885884436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6912794663) (lf 3350935)) (node (node (lf 9731956873) (lf 131953878499386) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860077) (lf 9002902910864219226148) (lf 68723570860077) (lf 68723570860077)) (lf 1657395039200706664) (lf 3219847)) (node (node (lf 14698127515) (lf 9298276015816687157320) (lf 14698127515) (lf 14698127515)) (node (lf 12322920488879339945998) (lf 115462009143366) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712130777) (lf 16107044899)) (node (node (lf 10847144912192639614982) (lf 120955406614536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 120410684874907) (lf 3244301) (lf 927820693310210064))) (node (node (node (lf 2885902347) (lf 900805693018800156) (lf 2885902347) (lf 2885902347)) (node (lf 12148170917) (lf 118757188403220) (lf 12148170917) (lf 12148170917)) (lf 136904835915977) (lf 3457359)) (node (node (lf 14161191059) (lf 16107044948) (lf 14161191059) (lf 14161191059)) (node (lf 1630403) (lf 801734199408476202) (lf 1630403) (lf 1630403)) (lf 16846315731) (lf 10939924496)) (node (node (lf 121506572230805) (lf 13288333382) (lf 121506572230805) (lf 121506572230805)) (node (lf 131955221397648) (lf 15571026024) (lf 131955221397648) (lf 131955221397648)) (lf 16846250203) (lf 981891932693938220)) (node (node (lf 102816082649227) (lf 666609717912698892) (lf 102816082649227) (lf 102816082649227)) (lf 6241820701) (lf 3522841) (lf 138548129792016))))) (node (node (node (node (node (lf 548875) (lf 8043555114444149587984) (lf 548875) (lf 548875)) (node (lf 8633913991695749628042) (lf 8117306059743079727116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14832853149) (lf 3490077)) (node (node (lf 13624254603) (lf 95669054717996) (lf 13624254603) (lf 13624254603)) (node (lf 12148056213) (lf 115458653700116) (lf 12148056213) (lf 12148056213)) (lf 1117024664621465828) (lf 3391829)) (node (node (lf 14161436819) (lf 131956025983066) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821735768226848834) (lf 93465736609834) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 68727597867093) (lf 107212852920344)) (node (node (lf 120956816408724) (lf 15570108511) (lf 120956816408724) (lf 120956816408724)) (node (lf 102158438020455122562727954) (lf 134155183489116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727732084797) (lf 107214061338670))) (node (node (node (lf 7158066364012550996100) (lf 1134992876326060056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 972875385442549772) (lf 11611185293) (lf 11611185293)) (lf 1876131) (lf 3260711)) (node (node (lf 6346382602072256233604) (lf 113261375242286) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968418983) (lf 1044916484659019796) (lf 135801968418983) (lf 135801968418983)) (lf 8389533805) (lf 3309923)) (node (node (lf 810733704834072708) (lf 8855337969871575646252) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57729259986953) (lf 118759201669170) (lf 57729259986953) (lf 57729259986953)) (lf 1135041812513980596) (lf 927848736091652124)) (node (node (lf 2214830105) (lf 972858892499451912) (lf 2214830105) (lf 2214830105)) (lf 119311441748119) (lf 16980590812) (lf 1135009371618508858))) (node (node (node (lf 4764803079) (lf 810743593928343576) (lf 4764803079) (lf 4764803079)) (node (lf 1974447) (lf 972886380558991372) (lf 1974447) (lf 1974447)) (lf 7315693605) (lf 3309875)) (node (node (lf 13892706439) (lf 109963377180726) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109979) (lf 1044925280483246116) (lf 138001260109979) (lf 138001260109979)) (lf 16040911055) (lf 3309941)) (node (node (lf 1261025489527685128) (lf 927840484922605620) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1053955576127045770) (lf 1769532) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577650871) (lf 13423108168)) (node (node (lf 99517413499013) (lf 7748434226463977652232) (lf 99517413499013) (lf 99517413499013)) (lf 67626072694859) (lf 3162371) (lf 138551552344148))) (node (node (node (lf 9740205138888510980100) (lf 138548935098396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 91269397528596) (lf 1482805) (lf 1482805)) (lf 16040911047) (lf 3293511)) (node (node (lf 1187977) (lf 117661166649416) (lf 1187977) (lf 1187977)) (node (lf 68723570745373) (lf 9003056033251550101540) (lf 68723570745373) (lf 68723570745373)) (lf 7852679251) (lf 3473789)) (node (node (lf 51129237069837) (lf 9127583752) (lf 51129237069837) (lf 51129237069837)) (node (lf 16040714439) (lf 14497169482) (lf 16040714439) (lf 16040714439)) (lf 1121531563521933528) (lf 16644595832)) (node (node (lf 1035927981531652258) (lf 8560235080896750436360) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1126020867820241050) (lf 3490065) (lf 7379400270195359711248)))) (node (node (node (node (lf 1204357) (lf 810727103401459728) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 747674507984289804) (lf 59926403964965) (lf 59926403964965)) (lf 778331) (lf 3473695)) (node (node (lf 13624369291) (lf 109962706092076) (lf 13624369291) (lf 13624369291)) (node (lf 1098977826827436180) (lf 9932996628) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1117024664621449416) (lf 3473751)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821735768159698950) (lf 115460130095146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 112434676557187077582389332) (lf 107214866432024)) (node (node (lf 270359) (lf 5460866824533992112136) (lf 270359) (lf 270359)) (node (lf 1089988771729391762) (lf 909835983628353606) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 68727329235005) (lf 1080971125033140276))) (node (node (node (lf 1409392645) (lf 12214255640) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 990868890009960460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892515) (lf 3244331)) (node (node (lf 774704907278172292) (lf 136351119769646) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16711606453) (lf 93469494558756) (lf 16711606453) (lf 16711606453)) (lf 110016824881924623630630956) (lf 3244397)) (node (node (lf 5838675991) (lf 1135001672419541036) (lf 5838675991) (lf 5838675991)) (node (lf 119310502125705) (lf 14496972850) (lf 119310502125705) (lf 119310502125705)) (lf 8121147447) (lf 1135014318951071772)) (node (node (lf 319523) (lf 9002677715489687502856) (lf 319523) (lf 319523)) (lf 135804116066455) (lf 1056879) (lf 963880284506996808))) (node (node (node (lf 11208302727) (lf 94568469331996) (lf 11208302727) (lf 11208302727)) (node (lf 1974417) (lf 1098997065730392076) (lf 1974417) (lf 1974417)) (lf 16443547813) (lf 3506487)) (node (node (lf 18143082815497) (lf 131953610063926) (lf 18143082815497) (lf 18143082815497)) (node (lf 137451504287898) (lf 111061680865316) (lf 137451504287898) (lf 137451504287898)) (lf 1974385) (lf 3408249)) (node (node (lf 6107144219) (lf 9298239976024551850036) (lf 6107144219) (lf 6107144219)) (node (lf 6241738765) (lf 16375513148) (lf 6241738765) (lf 6241738765)) (lf 13872528070710259515496) (lf 13826023502)) (node (node (lf 1026919682631049378) (lf 9127297032) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 121510733439179) (lf 3227907) (lf 1080983770423492698))) (node (node (node (lf 900799099506311300) (lf 9297933718055750565916) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 29140480991253) (lf 801722101559345172) (lf 29140480991253) (lf 29140480991253)) (lf 15503777959) (lf 3375437)) (node (node (lf 3422724115) (lf 138551887888456) (lf 3422724115) (lf 3422724115)) (node (lf 11658900734476825231388) (lf 891803990382575654) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 7718199347) (lf 3383707)) (node (node (lf 51131384569869) (lf 9932890132) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695945) (lf 134153975529546) (lf 1695945) (lf 1695945)) (lf 8255135803) (lf 878300894926897196)) (node (node (lf 1400875) (lf 8560280116893024223240) (lf 1400875) (lf 1400875)) (lf 6241869909) (lf 3277077) (lf 98965710602256)))) (node (node (node (node (lf 1204359) (lf 10469212184) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 93467883945996) (lf 33538124849165) (lf 33538124849165)) (lf 1802456) (lf 3195173)) (node (node (lf 1946296333) (lf 119858310889516) (lf 1946296333) (lf 1946296333)) (node (lf 11437512784544503480342) (lf 972888580119150612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7181262891) (lf 3178845)) (node (node (lf 83418980840614172431630340) (lf 7600869300864496861228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 118211393151111) (lf 11409391658) (lf 118211393151111) (lf 118211393151111)) (lf 139104664576181) (lf 117660831105048)) (node (node (lf 516123) (lf 972854494452875272) (lf 516123) (lf 516123)) (node (lf 64327135158293) (lf 1098997069891141706) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658288700) (lf 878304194132918326))) (node (node (node (lf 10000343173) (lf 688152) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 108861046964236) (lf 11745419407) (lf 11745419407)) (lf 1990851) (lf 3522861)) (node (node (lf 3154255887) (lf 109963242962996) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 801730897652367396) (lf 1531963) (lf 1531963)) (lf 7584210991) (lf 3441009)) (node (node (lf 12282159239) (lf 9298276000423524368428) (lf 12282159239) (lf 12282159239)) (node (lf 1044953874296258696) (lf 9002902918560800620594) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16712130803) (lf 11678277678)) (node (node (lf 1368227) (lf 8560027915313891016712) (lf 1368227) (lf 1368227)) (lf 1108004270018969750) (lf 115457138689183988937637950) (lf 113262784577614))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 1098955282677858316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7047274567) (lf 3244349)) (node (node (lf 1224996691971784712) (lf 113262180548666) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33539064504349) (lf 127554355527716) (lf 33539064504349) (lf 33539064504349)) (lf 1657386792662171752) (lf 3506553)) (node (node (lf 10537361555) (lf 9298059835337991585850) (lf 10537361555) (lf 10537361555)) (node (lf 1495254456089526284) (lf 127550597431356) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 1693423836756607080) (lf 14362894422)) (node (node (lf 1368103) (lf 111059801817096) (lf 1368103) (lf 1368103)) (lf 121510733373595) (lf 3326211) (lf 9663873040))) (node (node (node (lf 1138699) (lf 9297969746852769595420) (lf 1138699) (lf 1138699)) (node (lf 64325524299813) (lf 8560090972305744085012) (lf 64325524299813) (lf 64325524299813)) (lf 13282160193960349040712) (lf 3359055)) (node (node (lf 10134659219) (lf 136353267253326) (lf 10134659219) (lf 10134659219)) (node (lf 581699) (lf 972886382303821862) (lf 581699) (lf 581699)) (lf 16443662515) (lf 3539327)) (node (node (lf 85837127663780156267462668) (lf 11946156082) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1974473) (lf 14093746258) (lf 1974473) (lf 1974473)) (lf 16980598971) (lf 927848737165393964)) (node (node (lf 90068884532266470469812234) (lf 81373255860236) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 6241869853) (lf 3424537) (lf 119856431841296)))) (node (node (node (node (lf 1335435) (lf 837755296490422296) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059404) (lf 765688909715030028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1892581) (lf 3326245)) (node (node (lf 86321394720907) (lf 98967723868206) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282290327) (lf 118757188796436) (lf 12282290327) (lf 12282290327)) (lf 16846250155) (lf 3514795)) (node (node (lf 810733704834072708) (lf 8855247897879028072492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486430125394151096454) (lf 118758665191466) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135043461982863588) (lf 13087506460)) (node (node (lf 1269911) (lf 6051198663690790535176) (lf 1269911) (lf 1269911)) (node (lf 12618104422856248672278) (lf 1098999263142969436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105067245789) (lf 927848738104918074))) (node (node (node (lf 11074183301) (lf 16912449560) (lf 11074183301) (lf 11074183301)) (node (lf 1071952929991475342) (lf 120955675049996) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7315726437) (lf 3162419)) (node (node (lf 11745239183) (lf 131953475846196) (lf 11745239183) (lf 11745239183)) (node (lf 67623924949035) (lf 9002812838871671652388) (lf 67623924949035) (lf 67623924949035)) (lf 16175194319) (lf 3539313)) (node (node (lf 13745439023113) (lf 7379535397975390371892) (lf 13745439023113) (lf 13745439023113)) (node (lf 58829174300683) (lf 9003056040948131495986) (lf 58829174300683) (lf 58829174300683)) (lf 16577880279) (lf 12215148598)) (node (node (lf 10773348927599370608674) (lf 765686707470549000) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 136903762043081) (lf 16779231470) (lf 1135020368882270286))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (node (lf 8929061901273753084066) (lf 7305649324896429572116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16040927463) (lf 3547567)) (node (node (lf 1187983) (lf 136351925076026) (lf 1187983) (lf 1187983)) (node (lf 68723570860061) (lf 118758262538276) (lf 68723570860061) (lf 68723570860061)) (lf 16175194345) (lf 3375485)) (node (node (lf 12550627475) (lf 981897974504915022) (lf 12550627475) (lf 12550627475)) (node (lf 12322920488879339913230) (lf 14497136710) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905641238745) (lf 16107462768)) (node (node (lf 100617059360903) (lf 127552476479496) (lf 100617059360903) (lf 100617059360903)) (lf 138003407855771) (lf 3375377) (lf 79170474541072))) (node (node (node (lf 5033517067) (lf 8043681221830785957916) (lf 5033517067) (lf 5033517067)) (node (lf 12148170901) (lf 81371108704276) (lf 12148170901) (lf 12148170901)) (lf 136905372803301) (lf 3490127)) (node (node (lf 12013723795) (lf 16643981396) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 11408998442) (lf 1663171) (lf 1663171)) (lf 16846315699) (lf 13087408144)) (node (node (lf 121506572230797) (lf 13556768842) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033618231379) (lf 1769580) (lf 50033618231379) (lf 50033618231379)) (lf 16846250171) (lf 1080971124496269356)) (node (node (lf 6862972516324592599178) (lf 6272631652368769122316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 68725718556701) (lf 3375389) (lf 6641602564839673528336))))))
set_option maxRecDepth 524288 in
private def p19994 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18da2fec65f0bf917a632f85e8833b1a7c0ce46078d3e181a339c69f0ce519fe34f867e8cbb1a7c34a45e78d3e179a2fdc69f0bf5002632e80088cb7197432d461f8cba187a324c65d0c91175634e85d48d331a7434c46b98d761ae233ec6bb0cf91a36369868c8d8b1b8c37046938dc61a4a343c6e30d0d19c637186708d4b1bbc35245d78dde175a348c6ef0d211a2637786888cef1bbc33b46538dde194a325c6ef0c951ac635886c48cb31ac432c466d8d9619b232bc6cb0cad177636585dc8d431b6c35045c78db6171a340c6db0d0116de37b85b68ddb1bc42db46a98dea16da353c6f30b6d1a9637685b6883b1a9420e46a38d461072350c6a10839184e354841c8c231a9c20e419d8c220672307c60f03391836309819c8c1718340ce45d78c160672004c5d7001117562ea80088ba3174400445cf8b9e00222e5c5cb0011171e2e3800885830bc416043cb881e0f2a1cfc411073d0e8620883a086bf104c1af438785f60e1a63cc1b918f1314e0db8c5298bf06e462f4c59860231620eac1b503a907360da81cc9873125c61c4c1b85fe306a60ec2ff1839302617f8c08825306d40944c1585fe30525fac2f717e92ec62048bb0977f00fc5df41d3836a074a0e7c1b5039d07fe0dc81fe840706e41014201837208021a5c2ff06950d1617f834486870bfc1a14529837614a21c5c301071507ae0db81ea83cf06dc0f341ed836e07b2102c1b9040909760dd825c84c306ec130438d86020e320f2c1b703c90c8617e832084cb06ec132425f8376097a131c1bb04c5081e0dc820686470bf4191431f85fa0c7a18dc2fd06350c7617e831c868f0bfc1a3434985fe0d221c8c30107212eae17f8baa98eb0bf463a4c4983723122146c44f05192fe60dd8bf8990700dc62a811e990303bc12b8c2d023117de36985f698ff112c243842b0a411936369864c98fb056c0c14c7b83ca079c005841f03a531e61198089040531de2f886c6847b16fc11e81a498eb016c2378322818b06ec2bb857104c9030606280c1004d31ce009842503a131c65b88397151131be0da803918a6107c0e84c6d872e2dca635c39716e9182632f860898d305542b7837f0795319e2bb82cc98cb025460781709347119424544bb897a12ec21d46d18da61b424ccc0a30315263e4d1899902da05bc4c74999935205a44cc49d188ca121a4d1c9a3132605ac4e84c6382b202840c14c6197fa314421d4c5f85fe128421d4c5d8076088c03a4c5b8072013c03546358cba18d262cc0fd0721315e009801b00d5315600b806a98a7013c0f54c5188da11a42df42578366095a1c7c30101fa0e3a627c577059d19ae180838e8c7300dc03845d98cd618e2275c0b7045d116e22d84eb052610740ee85d90d5131362bb82d09897056c0c44c498942024410244c58992131421d4c47836201e40fb4c45866e0d9c1914b5f96fa0c9c5af4c43947e290c1a68a3898830d8c1a54c3f807e047a61ec34f170930ee27984f7059930e60d8807f03ed17c634e85f0986f13842df41cd807a07320eac03d03a930d6214842b0b052ebe2378bae986712dc17a80b7045930c637086e30d69309e25b84a909b12e9605180a1174a014c013428d836a0a346134bf3888a00b45f94c2f8c5a1852616c63f0bd530ae2ad85be83eb01fc0fa463f8db618fa614c1b5050e309e01f81d2984b309422484471719309656c844515b50a56179829498470bf402a80c9064530862268c1f844a300260ec0870689306e0ae81590689306637786388c031b8c3004c178cd619da058c5730ae210ea056c0ad001a02c20f4c1b703d130560438346975f06dc5d74c13893a0d1c1a1801f0af210ea608c44b0ac2121a607c19501a930362ba84090b4d302e0a783cc9813021c1a44c07881216a2602c44d1807089c600c03d03a12ffe2b885150b452ff625d85be97f716042df4bf98a02041c1304bf78886070a5fac45d00920c3236ec1c100cf019c2edc6170dba176a5f9c1ad04ee08640e24bf181ca02aa5f7c5770b7d2fb634486ef0be52fae2c583990a252f9601a8be497d3039c0354be781c601aa5f2c0e301551abe36586ae97c7133c1284be18b1a144a5efc015001a01ba5eec39701e204625edc44904f607125ecc54702760ed22f7c6b10bdd2f5e2aa8bd58bf61a7c36b4129889a073a091c129001e048a03ac085014d01ce03a800b00e52f4617f8bd097a72f3408f4bd1894202441a34bcf844e290a5e6c0f901ee06925e5c4cb06d92e960bd80a1034a03dc0db80a9004e05ec5d2462b95aa0d3456745d98bb218aa5e4c6290ccf1a743334bc78b6e136c376866b8dde1aca330c6db0cd517262e48660978b03ec092462d8db618b25e1c21315811aae24a8493161917362e686aa978303f40904645803a04822e9c5d30c89198e2e68662977f06d414381cc8c8311340e846238c461b743204bbd8dba188a244c4e509112eee1138a2a977306d40e64bb78b8a15420e8c1b503a1188636d8620976b190c317c6cb0c5d2ece0da81d48bcb1aec2f24137826a04e40134133826e04cc0134bb18aea05741f34baf80b607aa0cdc19b032a15b416085990ca61bbc36f452984fe03ec13045238a52108c2914bad833e06225d5c15902ba0d225d4c1a1031107060d681c0974f056c1674ba580ae06925d1c03b024d) (ReplayFast.packedGroup 6 0x130c21d4dc18952170c26c435f817212d41af4dbf811e0f5c1a44dbd810a081212bc4e904ad36ee14082608a4313dc2904db9889e0a240e74d039a061a243664db5889e36d26dbc44f1805357e22782891abd1876333861c9b6b0a240e9494585122512027c04f006a2f9a6d9c22703a936c614c8261002e35da6d7c181024536b613f8bc49b5709fc6d4c0fb1b4f00ec0924da5810a080a69bc1b1087e34da6d1c0fb0506098c21181d29b43039403a450f8b16143a6cfc0f504b136760738d9b806e31540924d99888607026cbc3331881365607d82629b271b44353430b809211741854d9189ee098a0eac44f03a9045e08b8c7798ee144a658c0bb1961363e1138bbe987f03ec61f4d8d81fa0e326c5c40b082d36262c0816105a135e6276856d04b11b8602d86e0985b30b412c49b18092076a4d0c259176a35e24cfc9a104e209cc4cf49a1934209ec4d84d8788c60c7a5eec27902d22f721f1c57507c5361625083489b0732b40e04d81843228d26bfccf1052d35f622c804503b535ee22b8327008e0c2a2f8c2791a9e05a436385f117b935e624a8215188d35de14c81ea9aeb15dc2d14cf988b233e26b9c457064e11e22e5cbbd0b9535c620a8b9e9adf0a641304d6d8b7235ae28e85a29a0b151c6824d698842107c1b0831f1acf00541a346198cae18626b1c0f504d209646b181c49acb00740554d638c7e18526b0c0e50159001600282589abf158c2924d5d8ac6148a6adc2b91169356612c86490c25195631f86549aaf1084218851e9a5b038c6964d558b8e17aa6a9c015015534b601a8d2c9aa3003c00e80a89a9f0e5c2738be09a9b129c5fb4d4b80a201b26a4c00f003a351e07280a888ef115c23b4d45809e35026a1c4f50cd51a3e21882068c6b125c31a8c388cfb19f43474d41806e0ccc0364d3f825e340c69ecbd5028534ee21885209a73002c00b812499c7338c23c4d37892a1a8269ac429068d176e2ed81c09a67104c05d819c9a63198c2e54d2f8906159a696c06d1a5700540544d2988961222693c36117a10c1e22b83069a4b0f3c6044d23840207fc690c421001a074268fc2b9092a311a68ec08503fd0c361938457008e0c3268dc3a3071d346627780f50709251601c844f03a524fe25b84d890e321c44a282df127d13ee27f84fa9a2f15b42cc4cb3817632ca68ac06513b5344e0b0858107cd34462a282aa9a1f14d409882969a1b04bc296839e8dd710043754d0b84a6141414746eb85be1baa684c4b509b1341e23a89109a0b04ec1dc4d038a5a1542680cc430d962da2080c1050202069267fc4ab094e24da67ec15b034933ee0ad82d0999301946644ceb826233aa660c15b189d302e0d485c3012e329a247c6a519811236246841f091d181e0d485e70c0e302a327c1310a6a067432782948c1f183c06a4cf9808a077267bc065028d33d62b58598992b32540bc4cf382760eda678c6510b6d066e0f8819a99df0c0417f83e499db056c0c34ceb8a6a0a520b3c5e502ce0342552c50d022a2a92674c5c3035212a404a8bf68dd705342b686eb02e9339e2fb860a99cb011422c861099c7173435146338be218ca670c03719bf303c0354c6598ca05c266ec15d080e062266dc4210862149266cc44f039d335e5dc81cf001a10841014cd58d72135a669c0b901a9329e2538ca699a300fc0e94ccf889a122a666c15702b2009a665c4ab09b133260968146998f05740c44cc58bd219d2152c1a5054a08fa307c5e50c1d330e349867899831acc26c4c9f993e035a65fc5b90b4d32f61038228997715dc2d34cb981fa049265bc53f0b7d32d619d8cb389720d7227dc4fb0b7d32c625c822c995f11e4656c5cd0c2d32ae2ba84050b4d32a61738a32994f02dc25b8bf6994b02dc06a4ca38b7a08fa650c06501ad327e2fb85e2993b15bc19d83cc993702ec1af43eb8b020faa64cc10f0285322e25a8c8a992f00ec0544c958c0617dc0a146eb8b32182630486ea992704bc0a34c9182ba0fa2647c4b506b91b8623783208ca715ac1e642c18ada1b8425b81f10d66306432982c10459066e2b6859903361b7c60c822c8b5f05842c083e889bb043c0b944d789ba16bc26b4c8d8072074a645c0b906b93226225848a990f021c0574c858aea0fa2634c039184d319630085f4858306541604beb97d6035a630c6770bbd31060738072987b12e411743cb8ad60f2a31ac6350c25309e22681d2982704bc0a14c0f809601340d246118baa184231bc6370dd5302e607817497fb06743544bf781aa13645f5c5e90d7d2f6e00a806a86230c441db4ba58172035a37bc03917711bd6083850104c5049e0058017024d1bce0db8c608de300ec5d246ef83523192371c2ff1881116e0d7845a8dbb00b436e46e18b86309a36dc44517d51b4e2078c688d970d4461e46bb8ae62ff2275c2f509d507d624b81f48d3f103c605469d80662f6a34ac1ad17ed197e17f8c12845b0bd411641f7836207da1a0c2f906810c1e17b8306861b0bdc186429785e60a5a0eec1af03b9076e0d781da845f0bd411741c3835a070a0dfc1ad037d07160d681c484b306cc12c438585f60e12184c2f706110c2e17b830a861f0bdc187438185f60e021c4c2fb07110e0e17d83828793103c1e443cd881e0f321aec41306b9183632f860c8ca3197c32846378cbe)) (q (ReplayFast.packedGroup 6 0x6840c34e9b91fe11d447e4e99893a0d0a6fdc13b19e62f646ec8dfa9d2f32c4659867f0c7906560ca835c9a9f11146a745f1805e17c264dc4b9193537de01686949a7b15d469e4dd988de37da6acc4991bb131160d98d588b3316646224e7f8922081259fc367167d280673f89ff93fe2802748c499068527fe10e8213043227fa500ce911402083c50a4e9184363a4222fc45f09993a561cb8a3a9d27053c0a688da88d311a40f34a1f842e287a748c215043a2ab2747c46706ce1332024c0490c213a36221844717113a2e23481e8938f139c27489c69d1326944f1839713b13a1e5688a5d072e2b6a0e1c4ab111d019e016806703853a1656c8b1704162d32280c20b16a1041e28081069d0700cc4d246ed85e21bb2740c5bb0b4d2b1e08781a71c8128c6518821b158d39fe5198b07041a2b2273ec101071939ee008801f015d39e60f88cb089b711d426d4e778b7a119c71a8e628b330bf419b41738ada05340b985989ceb105c732c4051a0312641b183429887126c1038e65011206925cbca4f06a22e5a365cc431a021b2c1a98b6c83bb01240ee44dd87fe137268bc4a71a2d39ce1fa8e289923101c6484e61806a02a26b8cd71173905262dd8e61029212ea083c107072137f60248dfc8bb700d403640698bb601a2738c011003e02a2695c00b1a5539be16c887a9cdb171471b4d9f89d2367a721c5bb1c8539960468e649cd714942d04e69894e2e7a733c4f704c1399624d82069cc7119c18d4e618a2e168a57bc45915ed31166228467066d397e20a8b829cbb12641a34e5b810602040d24e59801600340654e5780aa0c7a72ac49b0405394e04681a49ca305ec0574e4f89323052723c03b0c8a02ba689ce470be52b3e1808d130fa1154e56785529c6f04bc2968e369c9b17040d3810f1c97141c7204e49821e22ea03ac03d00e9391e0a785d69c8b0ddc1e14e438816169a64ec42b08621332376c413193a15bc3764e41825a14bc53b4add829a34ca32ac65505d91bce2dd85bd09761bcc0dc81bb1c81182e56e860a9c830aac0cf82d29c2f385c0a14e3f8b76168a376c6930dd938f622f84869b87131c6e14e3b8b82141c2a84e39802600840574e378226142c53b46238c46096271ac3b5076204e418f486986020bf41d8484382fe02ba40cc27915c116b623a88988aaf21a44208843022a20622a9c5570b5a154a719c15d072138c606581a49c5f142c28489009c5b0d4c51e4e0d876e38341d84e2b8112080a714cc9d198632d2713c11310b905ce30481729c4b14344604e238a12141c45d4e1b8a12386a1cdc3fb022614341cd81429c43113c5c64e1f87f60d62343c4150acd0e6e1cd86870be9387608781769a7b10246484ae79c06154255eca4d082a294a53bcd3d0aa1297e04b886a9377007400b80ca910704ec15541799376297c193817890eb04c41cf486d910621b443a4883821a043c4a5486d8226220a434ca7710da21a253bc10d021e2462531c12d025e23324ddca7714c62af4573417982f226ea70dc5950b6215426f1c4751bc52af6139827b157938665fa899e9c2f17ec36b8de499e30bcc29a8cf11a1d38564db82711395384e1f7833b16d138461bf839e9c1f052c1298c4e828f04b40a38de489ab171426a4e0d826a0e42705c3fd147d38260cf82aa9c0f04b46e64e0587fa0d62701c6c50d9d29ce096814294c729dc5314a5f94e6297a700c3fd021e2a2a14bc64d052d2d7e5af89da959b0c9c5664dff979a04f2673c5bd05560b0c0d24bd599ce050a0a3cbd5028d37f622e830e82bf05840af83909ad7051c5ea85509363005c03649af8a0e155a4cfc45d136106f662186cb16d506362b2848c82f306f44cf89af04de27320bbc177031a05e20a4c5bb1ad505160a4818f02892b763268dcc9573015c0f54a5f95ba297c1398ab89bf71bd41554df9916e20cc08688588c5718ac56c4df780b607a26f8c0571be12f5e2978bd7199126ee4cf89ba9beb01641d58320971f0c1419d84ab171d37ce0968bfc97eb18a43338bf49be30a7c0f54de38b8a378a6f7c02b136937b625389209bd703ec1304de9864e2d8a6f3c919125e14244964c95834e3252436c11310d937962978554866b0cd40394d939b2615526f1c52f09ab13542aa8acf8da21ada501cacf06a2280a6f0c085015535566aa81189bbf143428589369bbb03fc1304ddb913212b44874dd986c630526ebc051063d375614581229ba713a407782589ba309f41674dcf8572223212bc0ef04ad366600a82028de306dc3784d6389de358a31ac2f90c69193e208864e8dc71264371450f888a143a6a7c2791a9d17c622285f0999306ac66442c185ba0b02552c3ff15492f760178bdc9a670bd46994d1f8426347a65ac0bb196932760aa8c9c98f706d463d469d805a36620fac1b103e906b60d6869c8c8300e43204639879e0d22197c051065e18e2679c54719e5118622f84610b7d373629782949b9710b421284849b93016418e434b89320d2a59fc467063d2cde02a81a495532aa453a826914c12aa613a826b157502f605e81a4952b11640ed4a7394e609c41378a9494e729cc13d8b3694ef2aa459f827b14ed2aa6138826f1551371e13f81869b8b13ec1314717836e0bf423780b08e2b1c5438b843a95372d241a68b4287e70dfc1f98a9a9b87) (q (ReplayFast.packedGroup 6 0x1f4e3bf8a790fa614342568b8c94f312ac04c8f168eff0bfc3c1877f094e172c5bf4a6f94de29e239ac2471d6e0a4478882fd0566090462b8ed50ec61dac39a8c291bc51dde0ba872b0eee0ab43a047778eee1c2a78cc2a103d51dde3bb8eb788161c7a3bbc6ff0e7a1ddc3b587410b8206ac17e83011a0a1d5c71b87528eef1d9c158874082eb1cac78c82410dfe05d404b8f110eee02e43c181a9048e1dfc674c4b5159905d612381748f3b0bfc180879d07d61ec20bac6ff012a06a41f68f1105fe0c0467487bd0fa602e406a85e10c023adc0ba814f0f4a0fac3e74ce98dfe3c443a78ce90ed53c6639581650dfe3c440108013048e02a4120840505fe3c643bb877d0676025c78d4f19880a0bfc04a8f190f9e1ef419d8f1b8b96292278cc09509563c5e20a8a4c9e070bfc2e58a4c98e70f0420b472b8e560904639802100263c0c055818a9e070094009812519470a2c2d44c73848e090401080131e06328c63980ab1895378e254874f0ece1d043a584b51bc531ce0098021004a10dc1328c7301560622639c42518e610dc17f8f170566147c147817b0d953c5e2128437004a004c293812518e61d8c39e876b0e6a12a452c8a64994710dc01280210866004c15681251e1e061c0d0815b040a098c6514f0399de10dc012801b086610b4009823903d60a841568125030e056c2c185be8e5700840098f030482029a391c7231a0a1caa1f1c2ff06020f8a3c6c33b0f1933a605c84b519d11c1e39487070e49330e6478cc30d3d3c562838eb29e27101c67748698a760ef44344f1189960bf417f80c906d92e5617f83010eb61d5c3a7837f06762e52787c19f030d3c3617e82ff097e0db2383c707064a006c00986fb00da01943dd89dd0f970e544d247bb860227623dcc3011e1a1f2c3dd87b907de0dfc5b947cb85fe0c1470987ca9e1b0bf41808b6116ba0e545414f0b802600841bd8f03049602aa677c15d19dd3c261fd83ef0fa13c1e17e8f05970627741938b609e070bfc3654f0185fa0bfc05b80b91e011e6617e8301025a04bc3cc4bcb81922f2a3ccc7991a0a1f02780c7b717961e1a55dc27715752b660ab811b030d2afe27e838a9407280c56c4a6594fe2b2413d8b5894b3296413b8a7894b32afc532826d14b12afe1358279157d0f6e2df83db1ddd38c672d8e309a77108469d4eff89ea0e42746c0890116128a56bce8d15b210fc56b4efd8a2a146421d4efb8a76151c15a4ef988d614ec191441b8836096277bc03900d53bd61128da4800b0ae400281f69de7223c3f580651051220e2a388829853105419b499b889a30a2400c99b10013bc624e83d506913bbe27c83909ddb022c1b283449dd7340427c4ee987aa3a62773c353166210545974ee589ca1232595c00b001a34d418f4a81879e0e42537c27104ee09ec5374a7994f209bc13a8b2a94f32a041348a789c5f099c7174ee385ca14242ce4175829a0b7c0ba4ee1884210c42934ce388b2338a76fc4310721353627d8264959b170c6a643af875e0c8a06cc0371599034e069819101b1345e2e18d169dbb107c21585269b33079c0f284291b312c265ac821516113b6e0ff8e538112394a76cc5bb182311846084e2387a20e2a6ffce23118533fe6ff81a492cb06e40da822892c712ac2568962926733fc49984ad12c93b5e2148421090d3b562168425090d3b4e2178427090d1216214842109093a960dc8ea49ae733340c149ff93fe2c5c56c820d1485172e20a86ca83b7172c0ed4c898abe3222024c1af00910e1e2738386995b110c34e8cad1ae53b46436883a9d9f3764064805a9d9b057420381869d970fc43694da99982056c6258da9030d183e05b860e9d9314ec1d84ec78d261a2a689cd130285132626485be985f00d46174a77821e29da762c08b068d0efe0b08581059d0c4629d83bf06213b0e21384390a3d3b06225851e9d5b3ab421d4bc1806e2f021f5c16107d515e62bc857d0875191600686449d7f0e8c1e7863908620e2a70cc2311bb136161158e1885070a0c5e244978826103c03f84970681359629d856697e72fcc4bc4381881e10442738380985f021c0134307882610441834383881e10440788382959b03f4013460b8b920c320a8c047061101f6316807d03ee05442e340ed8b1a111425740eb81da03ac077860a8a7b145428c8dc288ff14f42df41f58122361202dc05b03e911ee23f847b0875297e0078d6493cb004400f80aa938b2c2c58a8327138103460cc80d09337026452f446f936a2b3456b44498fde019441641f588de0c7a018c9b713ca266c4e28449006207d461781c4925324ac48a850912513af6214842109153aee27d825e9c4b141c71244f989fa13e42df4ad187262b42232c46503d53ae627984f10b7d3ade0d482e7012a05d275ac44f0a4d3ace2b583f10b2530f605d8c3c8b6b16d42aa4bed821e050c5f6839e99ef06ac67b4eaf88fa3aba758c03f17713abe24080b09a970cb46a54ead803e0d2271ac41f084638d47068391002e0c7a74dce9b11c93aa623585be9cd710842188e6a9c5f38bc7544e6b8ae639aa755cb8b18d62a32754c8c111fe14344884ea788ea22fa752c1b7047d3a8e624823e8aa711d42a984da9947328c15545d9896e136a117c4b709b2176411744db8b8a136a750c1f11d2d3a7e21584849d3b) (ReplayFast.packedGroup 6 0x1da2037c5bd0acd01b629c847080bf004c2bd857f08f501264e389cd09de27a2012c45d009100860dd81b90b020b4a00dc9cf064e2d2a009c0130e7a0acc0ba401382ea12940ba886904ce009400d801300de049402f806d082a02cc0a684250026099c0388209176610dc012802108660bfc18083eb19de0f8c1318205014e059a02fc37500260094133817500e201bc092886900be0bf417f8415016605e43dc87c30f6e2e3c3e04179884a01c410484330026099c5d98437004a008417f830107d633bc1f18263040a02bc0b3c52714b22802059c05f00e2004c0128267024a1c443d6811309562a3a038c739016605d400d8013078201c2059c0130e7205d40128267024a21a4059877b0ef21c34089816706fe1df47898d468167004c0ba802504ce049420a83c110d202cc789824d133205e2126c013004a099c09283010f5e1c443d687b102260dfc5434179802600941338125029b05343a9811302ce05e4032870306fe1c120bcc7cb1351059e1808a86829b05d421b8425086610b417e83010e261c5438c837f0f7615942b18bb51d5502ce0098175004a099c0928415078221a421b8425086610b418080b3073e05340b387130e2a04541f987190e3e149c552871a82cf05d44348653021a380412687c10f321c04208814300ca1f4c2fc89a902ce2f520a6c17507820e7c009802504ce049443483010f5e1c443d6812f0ca604341f981430f621e742fa871f029a0b5c30084dd0f6902ce0098175004a099c0928415078202cc38887ad0e4a044c1fe8a8a81670dd40098175004a099c092886902f202cc389417986ea004c0ba802504ce04944348437084a0bf417f83010f720fac38f82630a4e15940e9817881670bf43db87c10e520c140868a8280bf017c39087630e82093c37f837b0e961c2c0968cf7035617e42f280d7174a02cc786874e86f71d8c1278c570911017e02f837b091312241e0817486f71c1c1bd87628e0f1c1c3854721856205d2383c74b00ca1bfa37dc5351da912961e08738829b05540a687b11e261c921e3c40f021e344a1cfc02500260484383419386fe0e7c0c983ca849b0bd43c3417582ea129417f8b67082a2da20bac75302ea1d9c21b842505fe0c04252824d07d61c7c28f87210f51093625283c706e61d4c3b38437084a093428f86fb0e43141c5ca46fb8fa20cec3df424d8df6323c20583c70042004c12680a88df73c2c1e344a5878e0fb478543c7878e1c843de84a50ea60c0417f81750f4a0fac3e783ef0036004c1b787b31b961bea390c3c706020bfc0ba87a507d61f3c3a9833b0eae105470944a586b61d4c1e3830105fe05d43d283eb0f9e0fbc39043c785fe38e425283c70042004c072840b015112963a98767086e109428f84a50a0e1c3e2538b8c894b10dc212851f078e1d4c0ba82ff06021ea41f5876f08190f1e3a98767086e109417f83c70a3e1b2c2528bd7170a12ac3c1822305fa0c043a984a50f0a05d43d48acf06fe1f346828437004a1c3c0ad82cb1b8e0982387c2ff14f21b2a252c7ab07f61f1c39743c799760f8c3a981750f460fbc3c285a90a0a0bfc365875302ea0f8c3d183ef0ece171417e830106fe1e843cb82f30a5e0f1c25584a50eea1d6c65f8227077218ac095870f0aa21b5c36685fb0c960a546b18111005a05121e3c2ff078e2e623c2c30116e50f1e20783c706761e7c7888b6f0f091e5e17e83010f4234143cb4bd78a0e39a25b7c4b7091d05d60ba87528ed72e345b78351148905d63b583fb0ece141c21b842502ea147c5caceb7170d2a6e76a8ec71d951dbe6478181082a1dba3b5c1750ed51f1e1f68cef1e111eae20083fd0f8d1d6e17f872d95362d32393c2db1401093612680ae82eb1c7c0ba47238b8a11d45eb47218ece0de41ba8dcb0f561ef423a8e5f0e7105d60ba81651bc505d63ad817507de1d4a0bac75b0ade103c17887670ea605d45ca87230e4238a4393837306de1cb439285c508ea12dc5e34b95881610dc21282fd05fe0c047218cbf0b52149414581871e1e06841dc836d17293b561bf88749d6f105439c4e1385fe384a37dc06d091210547834653834e06ac37d41958cfe197419d81950ca5323e17f8c8e9c73172c3bb4de39a8e008400982ff04921ce405485ca9a8f0bfc71c8c8f8b961ce2614c6851a312ed61938b5c8e470bf4180852d0a5e1c8a53cc0210026351a3c7c4ef0f1d1f4e0598f008f8b30cc0f782288f27086c561411f8516047a3c3c1750f0d1e3e07a878d857209645da8c388f17056c16543898822103c1c4406f8912039c244801b002601ba3bfc27704ea2a823bbcb7f16ce0d4451e47398e72039c244473998ae122639c8425085a0bf43bb848916bd1dde39c874a8eaf0bfc5b3473985fa0cdc00d802109ca0dbc1bc817501963b5443487770e9e1bfc39c841301722b4c17a8757004a006c15982b10e7a1c2c09e8741035604bc0d2814b0c9e09bc5ea4777884a004c15981d283bb11740ee476f86021cd66388b808e5716e42d14357996a0cec33c867106ad066e16e819a8e3f10141f14175848a3c4439586ff02ea1ddc39a82470e3e1dfc3c5878f0f1a1af4120878f0f1612d43b78dc108161e4a3c6c0b90cfe323c203878c8eff1bfc21b84250042004c20582410a4e02ac3bf87d30f8e1f1425480991e05)))) (q (q (ReplayFast.packedGroup 6 0x2932382cab3140e0854571459594de165452d4703880a105a1d6c3ad07a20f4c2d8c5bf09022cfa2c3c50707fe09322a7c5c10b62161c2a740c1818208fa380c2310b391bfe194817880af015c02981a484af09cc12b46fd803a049237cc17b03491bce5458a8707262a42279c4f3124e129c49544f3895612b44ad43e7868e0d1424e83e6876f0cb419983b689e3147c37984f109e630da379ce9f0a3d185e240831e8b9b0ef46b244778c2e173423b46f18846121a36fc22703991b4e198848c8cdf10ac292465d844a073219ac0e70669194e23a88648ca302e425a84a917ed193e0058d528c47088c6f045a5872213d42b885a4879b002c20f831e86ab053c19d83550cde19dc348835d0b660f3229ac53519d619341d084ef0c46267a0c9c6e90cba1b9434681928c9b14d443a4581801a2f6a29fc03519bd14866ec8cf2876713a4222858d092a144c360862d0c7e001209ac53f026a0eca1f5c44b0ac214820b0c1610b023624167859d17f20faa31ac5c3094e24fa303c12d025e1312240c059166d11f6240847d075d17e604b86068b6f10ec0c2459d81221284101459b869212742d34595959609cc55b457986f20f0a063c0c7004d15be05280a1026d15b627a815f189d14fe1d88cf30a7e098229ec5750b45149e0418e50832b0fd425a819489bb06ac0328beb09b513165fa81dc88cf119c75444bb9792267a1bdc37b0df5004e0098efc81b3004c06c44a5802630ba23dc0130af1116e0098d728877004c666443980263aba21ac0130a7910ce009847a8293004c0a4442f8026370a216c0130de5109e00984c48813004c25d43f980261bc2058c013016104ce0098132826f004c09b40278026009a1d7c01308750bf61fa84b5094e170c2b581950dd2164a149c35115e5095607784e9188907662e18ca6837711ac1d7418f89fa388a060c01304560e7c06041738b82386a038c2df02e5008e2088cf0804317044d7401f836218d200cc2f30c9d00460dc8011003208240da82fc80231cc41258071019a116c00c839f037606d40db81b90ebe004400f81f115d62bec55681d904aa1cec1598ed30eca2c14221847500ce039c4df401f80e20924398401180e2092422d839f002207c439840118e7e0ab400c802300221cec09280208033063c0728013052606ec0dc801918ce0fe43b98433057210d4213801f087210bc21684091d5a285c58b848986a22c32219c1bb086611e659984379dce2892219c0e5031d0fe6219818f036a12ac07283f90416084450544338ebe093c0c7442d83122eac3654293803e063c0518964831f1bf400c801f00e23034125845b073e0bd405b87310eb207c416a840f02aa1cec15687090e7e06ac096819d0bae18f42f98cb119921d341b8874680e3116c00c801f181a01c415682b30ebe1cfc1cf84b705ea1bf43b287590e1202dc2e2852f091205542b781ab1be501c63af86fd003e0064606873b031e152c15a85c5073e02dc25b82f5037606dc44180710e1206ac3ac875502aa15bc149418f803e00646068479073e02dc00c801f05ea09540c784330eca1d640aa864f085a1d52219c1ab0e11063e1cf84b705ea17142978437091210cc2db818f0ca23732244c40f0eb110de2b78758886714bc2e2839f016e12dc17a81bb0b6e1a942f486b3127e3b9c06a42ff8662362a010c1bb036a06e457d84331559007e38e801f0dfa0bfc0dc81b500410bfe0dd81b90032319c0da8e7b0e861c9c398401f803e0044066845b086e029c39882ff073d11e63b282b10e7d0bfe0f882fe886f06e40da80cd086d116e0dd81b90032319c3a1443384de29aa1fcc1b50372287c55a42ff83720b6c04d8a1485fb280407289e4852714b40978bfc80e3104420787c880430394114401980320924398845b00320924010876909521224038402185fa116c00c82490ed206ec0dc82cd0ad21e2c010839f096e170c2548489073e0bd40dd81b712f62bc459482930eb21c7435283f90dbe33d217ec2fd05fe1cfa17ec45b00320924219879b0ee20bf425480708867006412487310ed20064124845b095201c4156843280e30e7c0dc8071160d116e00c824f0ebd0bfe0dd81b703720b3416585b91c110bf63cd82dd0f2901c60f8874280331da400c801105fa01ac03842fd894a092c17f8427085e121c0f9c565168d01c6252824b05fe11e43af85c3073e12dc37c82f5037606d40db81b905fa1d0c2b6807112f62ca45788b5713a62c1c564848f008a110c0f9845a894b0bfc0da81b90e62279450042ff85fe12260dd81b90e620b9c16e848885ff092c17f87650ea23b0c038850707f635c2244c7430f161c7217fc2b30e7606ec01181b500220bfa23cc1b5037210de7388228886710cc3b6878905ba1e42219c43305b20b8c3b944338f020b543d3442d877a362a212c883078500c601889f287c7335436a439f8e6e09041cf42ff85fe049452c439f87c60e7c21a89e5003e0fce1a38e3887c710d41cf801f068e039471c439f8192132c752437b9d8e1b4a182c53515350c0619d8cc285ff10e4213852685fb06ec0dc878a85a7170c254859480430584010424d8b3a16ac2cd41438a5e04b42fb864d0da2050c70385510212342a0bcc3a30dc105d616782cb02cf127c6d2414d810e325a059c459088611e2038c75f094e) (ReplayFast.packedGroup 6 0x9240394c57893a305262ac17f1c611c2e0f38c510aee079c0f2877318a2005400b870a988b27841a98994985f0b6c173895696cb278c5b2832717151c460468710982f223c5fec4ad11dd2fd67178dff11812fb64fb8e9514892fae05885a28c2f12040d286170186009a5edc0fb1b8928465088228912b1cec3b783531e09200618d831d0852359a39cc73910010e961d283da860b222c44e888d1126225c1828894938b005c06580fe924b1cec4e2820f08dd21ae1b281a48b070b142c142df90d60b7c492405f8022017c6e24bd78ea630223bec0810ef912ee0c08c96861712ec18547b38f6636f23d5c7ab148521be0b4886e8f03113c3c04ba591122e944614bc999f6362474c4bb5989a36243ef4283807e0a0a5d9c5b908e11536366854c974b0b9c4294b999aa22e8a5cac4f907152e3e75c8ec096f3046c1fc41fb810e07ec2514b73807a309a5b7c899094e22725b4c58d125d2cde0728b368fd3026c04c87e88b07127c2c14b619c9a23b25aecc510fa52cde0c080ac965703fc1304b079d321dda265c73b0432006a064c4cb17960324751446188c20eba582c09b01321f8a581c3470eed2ac62658b02945b28f45bf821d168d286650c8a2d163e08445a84a2d843a08545804a19943229341098a2c8a032ac42808219041e2c02558cab115bd2c0e064823e95e70ab41188d988a9316fc233854895df068411f4aeb81fe0992567c0db17990d7e6848c1706bd2b2663a8336958b1c5c2df4ab7810a2ad611a8e5495632ac41098ac285a70b8c1698dc0956712a426b42d38b660b4a556c0bf1c55098e07f8262955312ac6ed4a7781c229da518c78505991e4e10b8a548e1328c45ab47078e0e1e4c3844aa5806e05f466f4793843a1e4a52cc56709f211f22caca590b292a6e5418a3f02da27da541c16f02d22a2a53cc19f030529de01a8581015515062de854090eb098c64e8dc490872f3409246f390861bcc1cc887494df27dc5478351150929ae2218caf0381296e3a9834287bf0f7c3f340ff820603fc0d24a2f91823a9c45b4a258ea60d2224cc499093a30ac76b49c7938e2a3250fcc9d1d711d4e24c8752943b04340a244c9879e0e320b9c6d10d8a05ca059c0b30886360a11ec4c91be208f250dc59f13d128465e885ca85270a4c5084a1586c234d46eb4a0b877e07d22bece5d068e0d142be874c8cd719ac39a4a0787a60e42347c2c30d1e0992434c15b10d127a62dc85668a0716f42dd8503085d1bc621586f093cb224c44e88291136222c726884e939b194c43149c797160e645c14071834e043c1ff8070937f003c62a43b384da0eca0c9c3f1032526be2e08e4a88b7004422d4965834e25924d4c4ab1bd915ee01f8da284b715ec12d4075844a01d23b1c2250ec51cfe112873e933f13dc6dd43eb85020faa0ddc0590375266600883ae878f11b42df41db834e0f1a0d7c1af03b525ee0d38a7680fb06c403e40eb85e603aa4b2c12f17d9256e2e08ee2927f151c6fd414980220522493cb7b17020e645444875872a2de212dc25b059909be5548a7d158609bc5934869811a081a421cb8718da1bca3f3c1011ddd037606e81a48ed31da42df47e588de1d5c13a801a8fbf023c1a247d380ae07a23e8c5750b7d1f3e0d38c988f9b046c08e80268f930e5c5a247c78a16224a3e0cdc90f811f0e4418dd91a091f066ec8d1106351efe270855b00bd1486290888286f7235446388e911ce0dec47247bd842e082c50d420d960628bc1068ac48a87150c23847bb8022004c2d14709940a1c2451647b9883e10ac28f47b7854604f2280c501163d080624f82008f6b011c0228aee804b0bdc01247b3893e16fa383cb510e0e2b7a3d6c7ad14551ec60ff87471db51c9e240872703491ebe6b48b2b03a11eb61a88b428f5708741098a168f5308741098a1c8f4f1dbc4e282150e751e960e78bb9084200341a347a3868634841a247a18ede1cec10e801a8f3f016c18d8dc91a211e76441805b19e51e6e237873b04361dba3ccc05d08751e5e75c84fb051d1e5629d813c8f231f8c03288588f131fec03288ec8f0f023410247858afe15ec23e4783889a30022aac5c50aa91e0675c85248efb021c1b645278076149a2a0c5b9094615023a3c0150e8d1dee27c866a8ef3119c30b477589020c823b9c05703c91cde5dc81cf00161cda3b8cc5103d51dbe51b8a41064e26523b6c2a10b7d04d65fc81348c23011c22b861086ab0fdc1aa4769996e150c1d74767886208123b2c32716ba2d941c98b608ec700f46f0475f89f21d6e080866a8eb3119c18f4757951a26941938a828a8315142a083ae8eab081421882648ea712742df4751886215223a7c4211b791d362ac85be8e970e645c24747803a04f23a1c4fb0a511d062ae85be8e7f3bd42108c008e7b31dc08c473b971237a44f04739813602643f3401b80362d02053c083014d1cde20f81ea8e6311b478c472f8106210a099c1eb087604cc0d2472982fe0692393c3ab06391c9672d80aa83db31440f64721810e02aa38fc0db03491c7638e871f0fb204543ea471f821e044c3f2471d8fbe203c08687e88b4302c42d0471b81fe04f238cc4910d451c5613d8b528e2713ec13043df87be16fa388c2c904090fa623d83e88e1b0b24103470b8aea058a02fc05f0b7d1c2610c8707842e)) (q (ReplayFast.packedGroup 6 0x2bdc66e89e7077106f61bc8249006e00ec122803f001a002c12782ad05660a2c08e848d05be0dd40de8af70f3620cc45288c711ca216447182f5025a2b4405d853d03b623a257bc3750eb236644ff41bd849e16b44f2853d03790b7e38382de955336642df41bd882a0d140de44398872168a0fbc49503ed21be4378b7a924711cc288486f9c5a2dfa3d1c407082d1e862df829d1d7501a601680688967157c19884b28edf1394369427384e6374a3b2c23115e6335a22ec3ab1aed0a8622e8af71721079e15081e6897712ec20b47238e46248a3aac4fd0eca15520b8c1a9012e05c231bc0570e6113c65548b6e87c70f8c44740ff81fe03944ab8249048a35bc0c58379082a286416fc24f0b5a2df207fc37501ca21bc07282ad06f20dd4124824f01fe09f427884f3111e18dc16f83bf0f4638e231bcb571466026c31b44f186f2093c3aa87a109e21eb42e58a3d043a2a3c0b4863717351d561bc824f0b5a1dbc27885cb16f903fe06f80e5048a0de41ba824f051e31dc07f8265160e0f8c4ff879b0eaa0b143bc4b0789e623bc4478859013632a21f1c24f1136222c44e88990a5e129c1f1486f8b52168c29e8415160d1dbe3b787570e762d94437801a8f8337643e04ba7825a069c2e28e1683ff080c0ff849f174d368e25b85529b33127c10141ed8b7e0a840f64d8d975a312c76d45418a820aaa5f5c01117d5360e1a68b669aef016409e4d6f94f23b6c53c8cfc8ecf0a6c3b34d47910604ec3b3c7670349316637984150e692be61d3875a8b0713ec2c185be958705a4521494d99f22bd222ec45708ba2be24a5c94b094e25324f3cc59193a3bba3e5c9ef0f96279a490c76b1a8e29ba386c4670641023e1b1808f1ade16fa046c08d0b7e127c3864637939a2162126ce251bbe248210fc24d0c6e087a164c5bf05921eca530ce9310b9225e53088971586213a437c58d10dd26ce10e89b29ae7023c1a34d6f87c20d22337c41f0cdd30be24982548eab023407f82c30ea91db611c876c8ecf0234161876704c52e2e07f8d6e888311045c584451711110621f8441171922065478279171921ee1058219162d0b7e16f8c2f11020b7443d42df85be24aa6b7cb2b193a1c4a50aca1517490f5e1eb87de9ad71eb43b58277140535a6370823f1562398a3d6c7ad1699359e5208b8906a62e0a5d0cb57154e09e45d04d659c2a27ca504c21d141116b644d85ad111d358e47584a711dd131e0d280ff098d320e3fc84a70ff92a965528c8285ab0b5417188e097ef2fdc4274b25969e2c946a9c27314f5351e13984789a6b083c57f460f8356183a5d9c5a317662faa679cb1700f2290a5e4c9e113ae0d444ca413599e604d2570cae10de52ed601d872487cb0f9c1f24b5b8102032a50acbf705c6219a44bc2e105aa215a442c887111a224471488968f5f0bdc5ad47058b82164a1e3c1e708d230d41e345558aaa2e0a347c5c50b86221205ec0bd0c9d19462e18650894b34ac252459b97a22f2229acbd11769131e046868e865b0cb450a43b384260eca18ac4c7062908ee2728cb6836f126c11d4131826214d2099c1b7026513c61b087ae8967112c27844b1810e166a12ac27304a90fa625884b30d410e3e1f48423071d08361068704998709046614bf785ca0b8444e4ac385ae223227fc0fb1bd613fc12e4a6190a6222416d88b484bf041c1c58391110608dc080410384c2097c0818c4c847708ec71547bd8076297c092420d8f7a08323cccba9175a1e640c440c7818e238416b886690330cac1b644fd89fa2772191c33706de0c8a3bfc0ff04b91c5638a877f1032298253ec1a9012e2fda38aca7d0e2a2b0a681ce9d0151014e5d78bcb00a50e86296812f1a060e821f4cd8d02ba0fa2690c00f1a2735bc2158d769363003c4d84d118a5e04b46b5426995a62cbc1348b46894b00446a884a499df33bc00d47c191061f0259dc2c517b5015602a80ca964f1e141674ad5823a04dc56a4aa1964e2d4c550826b1675342e0d58d3e964f342c13c8273164d342e53a826d14f9341e1c5873492b3171426c487f90fe25641fb887c90ff0fbc1fe887e99f7219404b87fa973309fc1df4acf814202940134a1f97462b3c5cc4525943e14921f4c38f1b1a10ac1f449578342060a1f1c47507c50b1e14d829d058e16fa438c87112ae39bc440495785ca0b5c4ab40c785ca031a564c36f1591014e6ec81e508d2014c1b640c785b2215a061c0c3018d33d607f8d4c8a8728fc4fb83951475109621282b4862b0c542a14cf1896e12d44534cef96ca09dc237486b9b7e21aa56ac17d03491bf600686fc8f1f2c443c78b2e89ff13fc67d42c7834a0b1c1314abf8aea2afa4ecc9d915a93356480885d05ca22ea18ec3c1077a0c72666c4f9071d2d86683890e95b70ff41fd886695a3231c477885916c220ca4eccad115b515565ba8393171513f64ec839313c50f8e1f1855482bf362408382cd059613f40af4aef82ba0f9212dc01104b60b2c2138aee998737640f3877308d211b40cf81a107be0ee2657ccaf020d32de198818c995f362437a4ca784d209dc59a460f85ea183a64cc333082d323e04b80d298db0ccc6364c77993a1e5a63ac61b0cb20bba570cbf90b2909c61388abb95c209b455d4ae1967609a4570427196a62c9c1388ac28ed316e42de876898db) (q (ReplayFast.packedGroup 6 0xd345c1411781de13a408b412184f203bc274878c81f300ec0c0812101f21a346a847af95f21ca234fc0ab0e4a020457c467d893619f2221c5bd08851a4617c87ae826304c468743a5874a1dea2ffc011164d16ce0088a3086bb02e40a7833b02e217fc33b869106ba16cc34f47cb960a213c04b87ea8ecb17142e1895c8dbb00f407282270e41182e1108764876b00d46a541c1808e00b403481c10dba32b41da81ab0c2a171469f860a8f8f00d439047c1808e34c4186479b8516048c0098d5c8417082c59147998a060db23cac1810b511da659e841516711cf61e584168df736f43c38182811302240db8d9918551bb60ad84ff05951a2e5bb8b8d072e2a3a33ec23508bd18c65618a8e8c3b00dc1378888858f13ec16346198c32086c10c8a0e8c332bc410b8a128b6f16dc71388528b6f043472445a5834e2b722d0c3fb1a2d154e2c682ec8a8b093c3f7809904962222292c5bd0b72002c00783d089631d1c72944778a72151415a41e78b7231440f344618aba0f0a221c29d0e2510f62b98cbc887708c4111859c86af0fdc1ab44398c9e315405643b18ed20ec21dcc59511110ed6221869d064e11da18cc3cf03e90c5e24a849316390bb668f82b90c62196417642ff944a007477742c99af6187434e42658dfa318a0f1c3b5002215bc53c41df83be09920cfc011087106262cf8eb908c106167068d068027362c00985630cf9004e20580130b510236293872c8027078c009819f011a093c0c4840b0b0a05940c282b504ce0a24766818b1e1e12c476d84e50e4a2b5c014862b0a4a1cb20c2c01306ee362c1e1840b0312093c0f18185033e0b241408ecd0b4a1f0a164c1890816062c009824f03c6193c1bb8d8b0786102c0c4818500220dcc337843d063e305469e8eff1a0a0ad20f1c24b0025067e0098243002613041bb824f002206246c5840b0cfa06140cf851d1d9a062c78781870b4e32fc2d2864f03420b242b983b9047d067e009819f0cfa0754260818908163b340c38cbf09620b24353872d0c56149c13a8888833f0624205818a830b0044007801714be16da046c40b1975004e0c4840b03160234008836f0312362c205867d030a303472180a5030e169c25881a1087615cc1b68319062e004c1e1418588163a0404681891d9a12c46c5818703420db41ba8f0f0e4a00f472d8be50b4e15c465f82c914be19f41b78391030a2ac46b48717077a1474225819f0d4e1cb4315852704ea24620cfc72d0a4e3bcc2d687ca830b02341ba8250811b06246c5840b0b0a05940cf82ff07760ca4008808d0b422ec40c286cb030e16a42d38cbf1d021cb40ad85730aa6099c28e80b108e2078c21d8029014a00f43c38ad70c56149629385248aa7102c2d385730312362c0c3815b0e5a1a9c00883c1089e18ac13a82410f0e149c2a945a188162afc2d3444f8b52169c337844f016110f6214842119b61682046c19f05fe10f420581891d9a06142058cbf1d0216a40c48187011a161414486a70e5a099c0b28ad70c56149c30c452598ea071221ec19f1b160f040c4840b0b0a05943458209181a06142d48525087a113c353872d0c5609d430cc2ef006618640e246a7951e2a2c1a68a848d17067c1bc82508a4f21ec315419f86fa062420580e5031506260cf840b181a169c65f8bd70ae62eac0c4419f833e149a1dcc3c30ed20ee459f8ac4855700443cc419f9b16102c34586a70816067c0c4803b0b5232fc3378125178a03dc5e682b5055608dc3e9419f9b16102c0cf815902f6056c72185a9197e2f6c66d8eb91abe08a415a820704620aaa353c5630b51149e3458d8b0b96149c6d387bd0d1b03dc38f468b8816328a33ec40b0b51061660e87df0309154e48c8d8b08160ddc1b7837907760f0448f89171b52246c46084b5122614b42e284dd123a2ec40ae8c071a86297c0c244dd87de1bb2219c43313d1010608e8040858f0b1c595447f8846107c6d843e3835619421e8c47f0f290f2e1e887e6863b0cec645420d89d203bc39e4197816e12dc26e413b8a5a15ac1bf8d0d0d161a3434986a7032e0f2a01bc31d006e0a1c12282b3055a04ec127824906f220cc47588a510b2231c476888f096e069c2e281430d6e093c66588ea806f0a1c01b813b01ca09146258cc7175a092476d837911ca223c47483ef041900de09d831d050e00dc0c08249082a0de4383888e84d320c416d8828806f00dc1348120863b00dc18e413b87c6105409d43e3864a00dc127837507c612342a9828b048a0a1c12480e501be2f340908cdd1b1a279c4ff88930b5a15522a9c3e3064a04ec1ba8037048a32e415a8dad07861f0468243e3806e0acc18ec12504d3037c5e641bd806e210a09dc249177e0c9401b80e501be2f340928121055a0acc6c5870707c500de01b803b007e1c1c01b8249048a221c1278899096e06f44448379111e00fc09d888b0562226c5a38ad304ee154a09dc249006e0dd406f81bd1112091401f824f05222e2c1344037837a0de41248037048a00fc005824f031a04ec44c8887111e222425b82df0ac60dd418e8cee85bf223c44d824f11321f1c2a9413b849e0de40c681bd049200dc01d8245007e003c006800b024604ec1588375077a2bdc66e879b11d2229447388c711ca238c65a867d0df504ee091824f056a0f0c2a3813b06ea) (ReplayFast.packedGroup 6 0x10dc012801f04ce000c1e589c1045e189e15c84d8879700f413e8c1f044a1d8c03a84210e5e0b3c55682978b760f2a001c58d088a10dc012801f04fa099c4ee83990766270461082970005187601e82251b41012601282890092278a2d2c0250512278a024c287051200947448437003e099c222858d0b4216342228289004a09f40248437003e099c1d985130d8218fc13982b7132a009403a89c08b4300bc0b4820c89171134231832b09150bbe0b682ee8aa7059429fc2271ac110de13e8b2f082a09f45998b31069a10dc36e8b2c89e7132400e8ebe89b3195413944d789ae05b40b48a5289af28cc0b58b54801303bc0d986490012095c0238291175e2d021f9c58b10cd000e0d9820d09d2000c015851313c2275c4ef86b10766124c4e0841d08b2182c4de43dd96c223ba1dbc4e919010a863e48b4e8393063c39a415796c62c2c2a98a36804b0a840e48c03004901ae0ab83dd1dbe2eaa012c3b707e6365c01c8289050e0094073873500d616044df8c0f07ba3b7c1a443f384420a82012c4d7004a2eec150402589ae365c5a8827d1b2e0fcc26b84d9160213a400f80ef088a039c03c8495003e00bc01244d99dce2ca226bc3f31b2e007c13e826709ae13641d98ee7144d136650b858d088a00bc0b4820d1dcd135e6cb8b1f07e60a846cb801f04fa099c5e78b39083705a401780ef09d20ae4616811887e70a8413e8d970412007c1448267166a03bc5a783f31646295c15c802f02d204642f5862d0c7e106c62343f39632293c077802f02d2347c3198118876f365c15081c918061dda028c3b302422db2012c05118b62d040128aec86ab2cbc5c08b6702422c42150cd9714ee0edc0288b470072074421082890c8211041568c6f003e09f41f9835701ce16041028691056e0a841aa8b7e87e728641dbc03903a2108c21082ad18de0a241438c4101ce01ac32783f301ce16041db837116050ede073806b009a26fc12880c10b7a0edc335889287e709f41ab877680a300e40288be886eb0dd45bf43cd965e2e045a38b7f09d22f821bac21316210d5610e8a49144e30bc527434f879e340417f42599806108c072869e81d31cbc38f8724803f0a1c00f8a8e80eb307c112874e803f0a1c03a801f13ed01d61438075003e0a2454882590b1a10540c585a91506219a03ac355069e01d412c8289050e2a4413e826701d20d5e0fa83bf04423122074ca6d06a60ae41d98a8b134231c407483cf1dd62a021aac28704fa29c21a7c289050e2a4413e801f09d23b9c4fa4075803e0a1c537401f980a1b7401e8289050e2a4412c858d00ea09f43468a71003e08940428c1f015e10846de8cc11139007e274858d088a099c5428a6d0d560ae4002801f0d5a1b0449180ec800b18b431f84e900090b7e01e8227190d0a5e11284a1141636f212cc28714f501d61438a7b052e08241448287152209f4133821d0c16299c4fb8a710e7e1e0c60084e904562a3421084231b7a0adc1df8075134a35f431385d304b2367c0748391150d0b06073858080eb038403a815b0a7d0a5e1438297042629ea14bc28714d908be4e782131381070e0e182191a69070e5e18aae83370a5c31d416186f200de0e1803681bf26444d989b8806f0b04122819b049e0dd406f82b117160394124803702c222dc2ca8bb9039e003421083f282c300dc16082450336093c1ba80df05622e2c07280e704920b7c444882d117208bc4ff88b3025a227c0f78d6f1962214c31e81a70b4a34cc45a814f02c222f2117c129045d0b7e2ca81291772073c005841f063e006c5b282790ead0b061248db90336158c122824f06ea037c1588b8b01ca1c1c124861c845f335c5dc81cf079a1e9a0e1c2b3033708bc0e1819b06ea09141248cf10582226c2e284db0d6e1b446f2888b055a0b7c44442c1848a0dd40cd8cf1045e070c072835509b61af435986b50cfe3064362835709ae0d3c42d80130fce23e416088d6869f03946598cb1196a0ce40f781f109b2215c1a788da89b303943f38d8910c1135e122885100261f9c45888a305ba16844544357833608bc0728ee5095613621aac0e5048a22bc1aa84ab10ca135c04d86bd0ce6381447f422f8386066c0728375048a092412785ad08ea12ac47b88af06aa08bc329435580261f9c48882c111bd08be2d6809b06ae24241178cb10c7a19cc7028e9a845f07bc0f88d8911bd070e0cd8375048a09241278355038616b447184ab096a229441988ed017617144ac822f0d6e1af42fb867f1936181c3e788e48387066c12481c306aa03947728249111e136604d8a5486ab0d54009885886ab21640cd8765049e092407284f306ea091447184b509b21af433f88a5196a32cc4748339069d066e127819b11d50d3e2e587a28337093c4868249048a0394772883106ea093c44c88f509720d3c4638355139a1f9c00988dd16c213c474d85c107f6066a1aac24f049203941ba8ee5118e091441888f501760d545b084f108022af21aac24f11ea3a6c1aa8907080a382a463ca4b082a2944463801310c60ff447e48c789e229521a7c4b901ca093c12488990136218c3f3801311ba243c2788ea10b820d3c0cd487b8422213a418c24f11591f9e01b8c7c816302c42d347d3844602b23c6c78d02fe303c5f3478d81c634ac5f3468d8d1a10545be468d96d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3084015406b8662260a003c2f30a5e364a002c58d088a13a410982b9092a09cc00286430d8218bc28881f70a96001c243845304a9000e0128009086e099c0018213092a0014076405184963bca001c0030046099c1438289003e10dc0048025184208ec015c445022d000e133801f086e000c0158009004a01ec1448b1300a2285c2f88351161e2c341e7806b081a38fc39582fe80d70a1c035818280a33014011c437004a002400f80030056099c0118051088a163403b807f00ea154c106407f8b1a111427482130572125413980050c861ab4360862f095e14440fb8473000e095203ac023044e01d400f8025072e0024587815f00fe043c134407f80ea007c012839700fe099c001843700120144015807b004600f405f8b0f162603a4113872f015a02bc0408c0108462be438f40e98046089c03a801f004a0e5c5878023007a03bc0d180e881df008c03f803d0f5e108c0e840bf8b1a084c313407580a2008c13e861d0ec601d4112824f198213c203fc267003e000c0128437001201442c6802b00f6008c13e8289050e2dec03f873501de05940bf80ff0ec601d411281751ba202fc2dd873c81ff2c441ba862681df187416f837506a901fe2c684450766083458881650c3901de03b8b7c80f71634222839902da083203bc009004a0144011803d086e007c03b82730c7e1b046a78b75044e096203bc023001210dc15b82b900ea2c52028c2890882008c21b802509d206cc00f828717122dfc08c82730c8e174c028874b0d1601dc03d808701fe18e45b1849108ae0bdc20e407b803e000c015843701de06cc5b682f90baa01140238af50dfe2d8a03bc28705121a2c012801f0e9610dc08c82730c8e199c0018b7f000e01dc09f817f00f62d8c22b8d7b04aa124419f8d2516d901ee13e80ff07462db40c7807f059e01ea09fc03d012604fa028c01f004a10dc011811904e618fc14484410012000c1338050827f2f3c0574119801210dc15b82b900f701d458b4051807a024c274802b01de17ac36081190a260594173861d162e01445e78c86804710dc01284e90012007c001802b01de06cc14482670882008c5218169171204fc20d8119162e17ac2e4807b16c60bdc02384571af63554350835b067e2f445b6413f8046007c0128b7f082a1d2a03dc01f001205a40128003005610dc07781b304ce106c1db8119162e0a442f78d27175e2db457a82f900f601142e840238512110421b80250012007c14382670046045e51e858d02d208742d082ed06a2249c39a8b6706322c42011c009004a16341448441086e007c1438267004629040b4821d0b420bb41a88c6b138e2c5418c8b6a804700240128289088210dc001801f04ce008c08b8a1707660e6420a8a3e822f163401580ef02d208742f885a105da0e645878b13091213a40d983cf01fe055c08b839d09920e2c00e84310691045e22b82f70f820c3403b86630e320d2207fc3a309e5008e144844101fe008a076c6ad01d903fe133801f004a002410e858d086e05a426c82b709d2000c01580ef036609f411083570c16348c1158293008a116454a8733177a06bc35180771cfd008e1338025051211040048437003e0a1c0018023073228fc5f683190b95008e2c684e9005603bc0d9820d022e144c54d813f0d821b0c4b6896b0c7e1abc12b827305760b6c0118a3b063228e417c849301da1a8426983e908aa11646bf40238d0213a40d982fb070e34641e281f51472124c07686a109a60fa422c80228093282c624402585122e3401286dd00920a2420a80fe8243084c10e8a20804b00941448287024203fc01e8227015602b404181868243012411d80250012007c001802b086e03bc0d9827d0512048401e8763044e1cbc0558a5f0e4a0b2c03b82ad08ba1a440bc8747073a05aa0bcc2131b9d05ae59087c116350486144876a81ff2e1c1a98a44804b0a240908025050e0acc07f4121849e32dc024c289170100260048289169d00260248009169a0a241438b47012610542d481211691012600f800902d605e2004cb4d001201240b2843709d2007c0018267079a07cc245863f04ae0a4401580ef036628ac1e5824f0da62d1a1e6c6c10db605e21e5c03d015234ac03b808708ca1a443da85c68013007c004839902f316945a3400980920594222843709d2002451583f3168e12545a5801f000600ac21b80ef03661b741948b430d222d0403f86108013099c144827d003e10dc0248165079a28ac1f98b47092a2d2c222843709d2007c001802b01de06cc36e8b4305f201fc1e58aed02f21b840048b45073a30a21e6c44509d22d2c5a083f305ee115c69b86c10db60f342d2c41516910fce515861d15fd01260248c05145501262228049092a10dc274801f000600ac07781b304ce28ac5a5803d0dba2d0c17c807f07962bb400486c90c261b6c2298b491be2089c07443cb85f201fc672422f86c23052024c01f000600ac21b80ef04ce012408c85eb0c7e09cc15b8a2b00ea2bfa024c01f07320e5c5a48b4714562bfc5a28c1f0ec61874112842108460122090c18b07e5012655687ae800700944f08025139e10dc012801f04ce01242d284450b1a000c4ca8169043a168417683991382277418c8bc88007007c2d28437004a000c0b2861d138208bc09082df13ad000e2d2858d0092) (ReplayFast.packedGroup 6 0x13c06c844b0425013e0fb8973041a104c4c38d7b009e259a12ac983008e25bc1ca8415130903ee07d81c4835b111c4c440fb92f208644c440479306083407d81ad0d06198c0fb8973008e09544b3404781b2104c2088047029a0c341878325130e114c64440fb821225dc07d820d01b225bc01d8125050a25da12ac0e31a89084e2af89a283f30e541c141f386de101c1a241d3860e05344b441c388c60cac69480d8835b13bc07a838882a33ba42df414d882610440a840d983e6262c0fc825501b206b44b68989130a0e641c9898312de26046c78971029a18545f9414d8b9205341a6897e829b03f401d8721029a070c1fc897d03ee25ca0d6c25503f207cc4c5840f12da26244c2858b069a25fc04381ad0c2a1a5c2018165029a02a4056896f007a082410941ad83e625b44c5898903f226141a6897f010e162c12a840f04ae100c0b2814d015202b44b781d3007a082436489710c3e06b212bc98b131207cc4b680d90d361a6430f86c703a6363c12b41d3931617244c481f9130a0d344bf858b01b2104c207896f03a625f41b0895f0a7a25820e9c4130822011c6bd8309061e261c192845308321b6c287827b0a96333c4b840d984aa00440fc81f31316103c4b68989130a259c2c58259069a25fc04387c7065a1294104897d02ca0364201896f0d2e1a6c2e4861f03ee06b44b98c5b12e10366207816502f6100c60786970cc21a040e9838101b2260212cc96703f226140f9896d04aa262c1cc8393130625bc4c08d411782013402586f884ab07cc12a425797e625c212ac0e512d9074e043808503a508961118d60842706b44b8420d83e625b20fcc415130507ce4c1841503e507de20984111bf907ce4c283531311074e4ba849712fd07464c3832712cd070e19480b5874602d20decc7b04821cda0dcca5f015a1e8c77741b7848638c20d8cd8316fd066e0cd84ea835f26a448f84ad129d063e67e826282f330242148c090ea22f5a0b6ce7d172a0dac1be84c102d905be2dd8d59192105b673e89bb071905ae6158ebc82d3004c291415f8902361a0abc5bf0aea296a0a0c5c30dd504fe19d8a96826b0dbc478412989ca15842464121997e11c405841198026048a08bc10d143a069c63240ff82f612043e640f1993a13e2077c875003a2712076c1ab194103a60818c6681bb34e4065884281a3033c59a827914e1033e135826d152102262c08e6080bf069c53940298052037402f8029046a022202fc02901ba03ec13f844300be19f424d80d10aca3a3c1b58135019e131c13f8d390e35037613f8b3b1855033e14d829919ce310a014c27f01f6110c067829b0052034406e86f11dae365416282c30b7e06941b5845e81bb138459d8c3680530a6c3b38e53046600a202fc4e100bd022613f81b901120ac40de877f0f7e0942068c1f9046a2f6a067c5290e86138437840bf8a2e14741d740b586c22002057c00308fe074a04ec003051d01fe0018c8c80f70584128407980f201ec565821b16b101ee10b821d15d101e65068d8114ad01de0908b230422295a03ac1a902ee180c30285f70bca03440a0404590c6025444c402f87ee0c02015c003039900a60db8aa8804b20dc40b81151059008e1d18d42803f070c7424019800604a2004c4d714fe27f40b78aa2800b007c01280050012089c63e4009804a001400f8003039a31f2002c009162e2d340018019039a290c1088004803308245e7800580122c5c5a68003000a007c012807500522ccc37a804500ee0af45c68b7709ce2a3c078868b02ca06c45c48079005e2f7401585eb0bda010c31086810bba0e1404e80cd016a3bdc4f080cf0046006445940778d162502014c07500122c5c5a680031ab50096012807500510116001804480eb007c5478b4d000609ac4408b33008b36d40078d908053000c5a68009162e007c0148044804b000c5a68009162e007c022802516fd01160e68a430c6221ea012c003003e2a3c5a6802504f22d34014c853044e18c2012c009171a30ec6af402385220a644a6401f8006048c00f800300122c5c5a6802316661e2c6ad4023800633442118bbf041200fc0048b17000a2e242bd847f0a52056c57a82910536008a00fc00319a238842118bbf041200fc0048b17169a00145c4826d166615ec23f852915ea0a4414d801f02b6008e01189e101ba337a011c2b719f218a431286670c5e30e45b6859b06b60d846bd8b62803f000c61f4009800619745a68221177e073c5dc8cd90c6210840068881040a31f4429400580062dcc004899b000a062c00f8b85169a2e342d488810b1e21da00fc00316e6266c002818b169a0094004801f166609ac42940058046000c09482210006266c5a68881171a2dcc52180250012309c014800f001631a458b8cf3008a2ccc20d80051c4a15945bf4045962e06c45a6888113c2344c57a8045195e00ae5bb868b05f603c46aa401f8006309c007844d003e364465d83ea80471394011402593360092011c44d000606d42b080228013266c004802584762a7a004c23b0011008e63f8ed91dae062200fc44309ee0fac4cf8d910b3e16fc2168c108013000c5b98a4d02d22d42001c003004608ec5bf4005962e0ae426c820904221e0c3d540038046000c2678cb7004a007c13384370012008c2268003099e001414482871622)) (q (ReplayFast.packedGroup 6 0x267447b84ad196a32cc73c830d122100de06688ed0492226c009883d122212b401b890d049e091c3fd88af013202dc13588fe806f03346208145006e1fea0a2c2490026133c066848d11362444256883d11da051403289f0819b092444d80cd115e091c4868319122209143fd8099107a06ac328831e863303344578245048e2434124889b0026219447f809b07fa12ac0568319080a294a18cc0cd115e091c48682450ff6004c124889b09562194484831f096a02e401785ab14f9033606683790ff50336066837712190336066822b17c6092618c8911107a0c9c460824b0006243412482410ff622bc196c1ab03b318d40ec86b3012630643e24327907a0c6448888ff1c5e044c117824b0482243445785c3064e2424253863518623aca193c83d04921fec0d58241115e092c48683191222101c663809303b10c66009886511fe0c64009886504921fec0d48cfb048222bc05b80d50bc2180447f83fd195605c40a78908863f0dbc47b4319821e20f2187c7fb0f12323a186c9090672237c20285ae828b0c240328475061a178c2fb830900ca3a6c664814511a2044c1568a2e861b03b406980b7115e090404c889a861320ec41e847510650c1e41d87f900ca23aa10dc449116d04e6284870481bf04e406f821b042e274a0a0c36107ae3ba43bc40e1894e0502044c0e101110c0620a836916bd0bfe20a889485f7126c24f8c2a85ef202c422892b126a1c8c49b40e781ce26fa176c00d002a1bf422d42df81e20e42167c9bb02010b2e26084bf13750b1616287eb049e01ea162c2450fd502c628e80b0858717045738596849b09346f342bd80061bda15dc70905761e4c57242bb8432282214dc0970132213a0a8c36f02a10a4e60d8ecd183a060a147c68d154d0a260198dee850f197c3ef83451d223a340d2428590da048c53d408181b60204681404f84ce013a13fc77302ba0f1a13ec83f094e20ea139c0b701ae3184659422f84ce148c7178123152107560978e10839b167c2df41b9848e16720a9c153033906de12587ca82df1d6c39a41679d9213d470640278496009a02ccdf914f500962db8024804f059c1278a5f015a0dcc3d1841700b2137c0378eff004d01661278167082e0dcc0dc8027804e3b241278a5f0c9e091c158805882cf0acc127856306e610543de84e30e82091c62b81cd0c9e059c5ad82c704fd047e0c08ccd1c9e0e3a06cc16f1999011e156893e804f093c013803b008e0ca41b880d91a56354477c811f1a5d036602383710652009c01d817b04261204697828b01b2068c42140d9849e06dc5da4047804e011c127824b0f7a297c5da82af08b9011e272824f004e011c2b3828b1b5e105a023c0110a7209cc0238d2a804f093c013824b14bd009e272828504060dc413e82b3045e3be46978011159e075401380d8850b004413e8203159e0acc117802704e6159c36f80d98562399c06c4203849e02d612580ac804f093c3e98011010a009c052828506e23be469780b51dc2091c10142858022021401380a5167e09cc14285be845f09f41948b3f04e616fc1178223050b091c0b3422f85661b7c20a82b304fa0ca459f82730ac608bc158824b0e2609fe04683b884fb093c125864e845f1d4c11742738b7214ec3864139933a264410c899280470c7c72b8139004509be2df847b144909a60168e82845b041c2b641f182c21fbc41681ab04d222fc12385450496227c44480b704de22e425c8ca50bbe306433b822d196a07bc0f888bd1b1222d2137c26906e622fa135c0ed198a387a134c013118605843f784a704d618d444f82411112026413485e10ce2387c45d426b8026230c0b087ef105a06ac35e85e70cfe09a44448241113e02dc0ec80ed012622dc66e88bd196a0dbc45c42698026230c0b087ef105a06ac04c865101a622e4032836f116d09661d4854884af0d243bb425580221022109c4811df1001e115839f084d000600080068277000409d420f8002183a106c001091d07e60008bd483ef00045e340eb800203aa0cec0010339074e00085d683a3000430641c380021aa20d8c0010d4906b628b851d085d053621a874c81c7156466d405780ae07aa06cc26f0a02222205ac519002214542b1855908121d3450d857501532f5c035c1b116f5016609e8438809f0b1c2ca40238e5234aa000c0010386008a000c00112f9008e000897d00b201ac06c89830ac6261c4b884150f3626144b78023130207e4342861f009d008e20a832901b213d41d18023016a0e2c00b8105190a1ee41904059800208344b3805912f901ae06c8db70419016607183b4809f37dc13a8978808f016400b803b02f6185a000c983000225fc4c48415069a2612000c04700020c9403581d1041a03642af84b3009e093c2428cab1811013e06c820d1ab2013c6a883a480d708340438c6d17c9011e02389808003011c4c0820d01b201ac4b3814d0cd2199430f866d13120394000897f0dba25c40548975041e1a744c380fb8abe1dba054c20d082210ec250822312e636146d24001841a104c2078493069a125c1a0898512ea000407c876312f225bc4b88275035a03ea035c20d01c60ccc5ef803501b213d405485db136238cc607404f802612ca023c04f008e25ba027c25513060e0c3418663009e260c192806b0666074a027c1f712e6) (q (ReplayFast.packedGroup 6 0x20dc02280130566048c15880ad11262ffc6558241115216dc0b887f5012e21720b8ca7b0fea06ac05b80d50bbe306461981ef0206319c0b8812d14c2083a0b8c87912a20b5c49e40ad80260acc0918837008a08243f484ab015a16dc4fe4153875211820a7c22904a105365fa8025152100c60398ef30b5a359401841378b860d7a03ac2b300e904c600d8122823f10d471f411b91ca04463fa8065106d01de08880771469045e57e82111451044603b8b0881d703ac03a802481d7011403a80ea81ff011403a824f01fe06dc091802504060442075c24b01d5044603e841513f503fe0228075049e092c3e58027147903ae53d8ba5142a2fda03ac0450496091c00982b100ea105c1de802718961ec4050818b03e20c1475880eb140101d61588013048e092c03a81f101d6101c07f811081fb03f475d40ff81fe021c1764111804e1eb207fc373068901d603a86fd0dda39543a181fe81d70b5444e82d9111901d60138c7c808b01d441d88fd01d6233c0968045117e05843fc81ab073503ae1588161008a20ec47e88bf022601d428685850a462a446cd87f9035600dc2e08e37120603ac5a9811713a903ae03a88fd008a22fc286883b022616140b087f903560b94171886311320ac413280370a46170471b8a911206006c77d8cdd144a1daa022c2ad008a0acc01b4045919e011403a8585107623f42e085071c9a14bc431855102221b3c48386c507e215ac2788592808b01d447e804510c603ac15688cf056600dc283852f0222241c03e856b058503ae03a81610ff220ec0d588fd056600dc07588dd05e2046c15688cf025a14bc71d86d7048203fc0ce411b808a218c159803702aa241c08882ad119d044603a81610ff220ec0d588fd135e042476640eb907623f40228863056600dc03a85070b82082413381610ff206ac3b0875d056e090415682e9115a233c32b82f5016e26bc096852f01d6344408481111c76018476686d70b9e054c483411787760c1a06dc3ff012a387203ac90f0026218c022c117006e036c44c81610ff223f402282db05c20b9c46e88bf121e0ab4467883b025a043c3e7807d0be617d432586011c0e383c0b8404591fa05940b087f901b6011444c807d023601d447583bb1076240c087812f192901d603e816100ea1fe208dc16102ca036c05687f9008a28f208bc16502c21fe406d8045113206a415988bf11fa0b8403e811502ee18142f2811711d601d603a883a822f05843fc836f19a623d203ac10f00e9036e0b28117056622fc41d811b01b6243a08dc11705660594768883b117e05843fc8011050a32ac16b890711ba05142bb8d75029a23d208bc1610ff2090445680b705ea00dc08b88bf055a233c41d812d11fa39340ed890f1956241a08bc26702c21fe40b2883b1da2046c03e80971956241c0a2814f11ea045c1b78306823722fc0868165045d03fe05b88ac81fb0974135877e81eb127c38840e58e0e36f428040af800602bc0058d2081c3101c05040db85ca0a1206ccc4b003633b2061cceb0c9a03d409840bd92c6129c49740ab859e0b7a03ac09500ca01d2054c1a9012e0382051c0a910dd01f603e8013014601f41f680a08147028c48083ef1215028e1fd83f511f502860ae8cc70036061a03ec07d15b62174200890080fb01f41fb83fd195623ea03ec85d07de32ac430406d8f0a30aa034c6bb0aee2fbc25e87ba80cf31144ee404384e2222200dc01b0302105a014c02909fd006e00d8043004e3912021c01b007601b41e180a30086210c092806704820dbc4dd406780da010c37e803b014602aa021c06d0146006c1e18325007636b4008828b06520cc4199836f023e0ab402180ab0e8e2ed2021c03b0c461e2c1568d8f184a046c1338013002206040bd810904120284567824107ce0f9402180c300fa00dc05e81910b8213f44ec850700d2019c69f80b911e5030e01b8905121e238447c890b120214b42e28cf109b901f66128037017a01f44ec40bd91e223ec46c8e73115101f60df86150d2213f42aa8507005a01a40338b8d0382298c0d583171636263403e81f88147006c2bc406d81ca01b204fc32906d20df2036c5630aca363c04f84510142157401d8dad003600441e0837d0146046c5bc80ff018601b406c838c81470f040c0837d02f633842b185651b1e1e5401d8dad1972210c1b28369014618ac653872c814722dc39d8755129501b6281879900da09ba04fc01b00761ef40558bb5055e1d1a00dc0a30076006c42181a301b62ed200dc3bb0f36004c6c780a3030202f404f8bdf010e021472d83ab074e08ec00d88e509fa0234779401b8e76006c4928b650eaa2da205ec01102f600ec09b80bd0f99028e008817b007615bc05181a5077636ac07e83bd063e046c0618318863f0ad42128ecf1a0903f6008856f014605ec0d2803b01fa030c1dd831984960df2187c7b903d5033e0678d52831318dc0c4430d83420f7a165c0030dbd09ae12782ca849300445d941b5836a113a122c26715c104ee1f8813a847b0f442df4189847a2d720a2c3f706b903362258188811f1d4c047409b95d6027201bc8ff107a092444d8145121a12ac066803710ca026c1fe83590cea17a40b0830e828b092444d803710ca093c3fd81a90136033412388af194a177c33b8c19015a20f4039878906e6) (ReplayFast.packedGroup 6 0x15dc1668cc10449004613a8271002635246c88a1f0392082406682cb01123bec13d85210e160ad41428011005a1c0c77f402d8a963b244ed8ad31cee00b41928025153a02cc5344285839a105a13dcefb0ac60ad444187c31d161f4477f4275848209c60098d6082c3014415a411f810e15f469d8c148023004408f40a982c202a20a0c161028103760b080dc81630044058406d82c201b202ac16100a9086e0b0821a800b0584002414f82c2053a055c1610155027e0b0809e817f004405f426f82c21e42135c16105ed09760b089ba80470584011425182c22d6a127c01104dd09260088ace82db05840b64121802204820d6c0110359046e0b0811a847b05843e540ef82c203ba117c16119bd087600883b0842f058425d421180221502107c1611549082e0b08c82840f004456a420182c21ce20ffc1610c9d029e0b080a683f3058438e41e782c2325a0eec1611de5076e0b08a5e83a7058472c41c982c234aa0e3c011085d032e0b080ca8387058440741bf82c21f620dbc1610fd906c60b087f0835f05843f1419f82c2200a0cec161101506560b08808832305843ed418d82c21f720c3c1610fe906060b0880c82f705843eb417782c2201a0aec161100905660b087fc82af0584409414982c21f52079c161102103ae0b087f681af05843f040b59b7a126c3d940a9808a230c3f78853015222d2039c1cd02ae1b2a023c24b008e36e4030824700e627fc2ce8a0302b21eb2039c377049e3bcc03980b500c2004c42781230aae263c20a89a6816b0ddc12782ad1de6223c4148247049e1fac443888b035602dc64f8cc8808f011c6ba82470b46052405a809d09f6093c156809b018a0dcc4dd40478b52105405a824b048e35d403080110b5238fc2d185710ae6080421982b5008e072406b8bb9001e37145508a191231035e2d1820100c227fc38a891881a310542d440b58496091c6ba80610b5214f42d183ed04022efc4ff83731109018e228824880c3093c00980b480a30dcc471883302c21fcc158824706e60a4407581ab0e921d1401b88a501a2018403180510bbe19dc64d8cb3067a035a028c16102ba026402840d785ea30643448c3d098a07743038d0d0c52074c07985d481a306ac06b85e30bbe17dc60c8677192603420b3c1610fe5057607580d480b3048c02c415b82c20df20acc219042e290a0a9c12d0a6206c42768294829b0dbc149414180363172021c23103ce010a094c09719a502c605885a881bb1bf406e40eb816e02e449d40758a5e070a034c129048e092c39a8069006e0ad403a80eb1112004c4618bf505ba22d40ad8c7d02ea0b2c14e8e870086086410540eb8a16050203ac8971aea0432034c4cf0aba01d40758069112d05060948a9104ea044c74388290dbe335c03b4129854229ea08bc4e50319023e0478d728223087408b40ff864a05045af4041838e010207ec3ab096103ee29d816681eb0bfc5af40f188ea00da068cc9b098a30f205dcee907ae0d146808eed034a005400e823c806302ec00d84150652312c068803105660ef469c8320806302ec194801b082a312c0688df5034a05740ac8161177e0cbc01880f101e900c61948ee50f360d9c59f84e3156a0d2c005807b13fe36b4115803081eb0ca40a985be81e3069400d8bbf01ea27fc779806681a30ca420a80130856119c68d8c3515de05741b087268177006c20a8ba8808702141118ab7155100a628f859f0e1900660b080cd0086120c2ad85650052004405d801900da04443bb4019803202ec02180290aca09040668483002203c423e84990eed02f60688b248177006415980430482033401485650906067c158809316e602f407d87ef105a0acc0d580ff118622e4678889f01762b3207dc04309060044094847d09320334014856501fa03ec26181a318560c440e480048253033401485650086120c00c824106de03c6078806c81fb249c0024019819a00a42b282b10566010c2418019017a067c0d78b7e817b16545fc806d8e6a0012021c2b30562159401480cd00220584021801900da16545fc8735000a1efc07e406d808600640b08c410566159410d8b47017a24543ff8d151081010e0b082b30562159401480cd00862fe439a824b0009010e104816118820acc2b28029019a152c0218b7f168e2a8410d89c913da11142c684e90a221b2432d82eb0572270a021c161056600a406682210b2a086c62082230aca092c00289270e6a156c1a78bc8805303344cd856505620acc19a81230052058402189db168e2aec10d40438566048c4cd801b056200a437e8565019a04a4036814d13fe010a0a6c2fb040904a61598123056200a400d86fd1336090411482fb040e21a42ff406d802201b455a85b282231d4c1b18a58821b048c0a640fb89862062066c0cd06ee04a2066c0fb082e112c2b08ed71c7a00440668b8e81a706ac66940bd936a08644f040ad8512297204dc2ad013500160568901106e011405e82411152129c3fa81ab000a076205ec111008a043405680bd01a6224a0b8c1950d7a3422069c83703560acc04c8651026a01cc08d899d01a617842f387bd0dbe1b1435e89ad137207c413d82d282230acc022880f100612a41718111102a0f045a84111864a044403989d2821b0acc42e883702e2043445d4171824602b466a8a7a815b)))) (q (q (ReplayFast.packedGroup 6 0x2fe00a826a8173005413e409b802a03ba045c01507b901ee00a84f080f300541054069802a1332031c01502b5007600a8952800f00547328007080a07d4776823f003a053c2028062803b1054001801c80c7028c0714061802a01ea003c40b00c2000c2cf8c5100c2001c7328eb9039a35b462f8063014608a2003c015082a101400380611cca07346b689d10b3e314405f815b050e0aa40dd8c53066d018e00a859f18a2399475c8061039a35b462f8d6113fe105400389d106b60d841b78c4101fe08045be8997140a0b245234061800e336c73281cd0b3e314406882a91571007673a801c80a7018411384510b46004c0448717002a14f42d18573181215c43958e3f0b52004c20a8e0d1592056c029877d0532079c04e805880c316a400a822708a238fc030802d008a00dc0098cab0b462fac0318d491dde15a420a8735030e217447d8837005e23c405c831311c900d601a878c80c303e400d8dd50b51016e3f2879b16bd011e2a385831105008e2848078803b3ae43c0802d1d69005600a80230eee005401185ca802b0dcc0118bd100d208a41bb8061058a026c6208023008e0054272801d1d321d6407a401d80c2077400e83390046337442781a90115011e023806100460d1465582b3055a33744f2401d98822f4401184c1003a0d1c214849d01ae05ac07a401d898231045e88023001a007406084e500b603d204dc061111d022e162889104e6221a023c0610496091c44484e3008e01a404d85b91df60394074808b0342306c091804e8117011c04d85b91df60394074806917a2018401182d10f42022c07681d30196040c09383b881db3bec01181a505460ad4292810101da040e06e818281db049c076410199fe03b6027888881cb0d1c6b9808b802a007404587b70349026e030802314b61d4c2df83471dd2003404582c1198e2f4c427898f06ee0772034c00304961e92030c0610412008c27184e513fe2efc15e80031b72073c5dc8421001a003c1a3837106c21e9c0b08a19004615743a083db1de201a408d806680c308240dc402380460b041258be480a31e5c04d402389ca008a013c269047d008e1b9802700a20ad4001824701da0ddc030824b082e35840ed8b3702fe101c2718eef0202267c6ab87b902ea008c5af80e5111d040662c811b13b5014612380ed06ee0ab40288b5f09c6092c0ff83730202094416341018f3a1e7a079c4cb08dd03b6165841506e6080c00d8e9d05263b347878cfd048e092c68e872d00fa149c44240e98e9a34ea06bc05b1cae08fa068cdbf10d63b140d240ab8b8214b40ea810103263acc34484d10a99025e04b80aa817311d42e280b90d7e1b642da84da817317a42fe80ed033233da017c0b9005d02ae05c8ce8805b001c2d1802d003227a2016c0d1000f001c2b18416800f146c0038013024604aa003c12901e600b428d80130246146428a81c7080a3a44083811304aa001c28d854b0032158c158810301562a7c54e8a9708d229d454c843f02b60be42498a69036613bc1928ce2805b03cc28a85190252071c009802d02920b5c0c8818d0a36004c0fc8123080a14d406b8563027d00b6079851b0026048c28a8519025209540e38107080a03a408a80970032158c4fc815b005a04ea074c5150a32001c0e383ed020e146c009881b104220947148cb50676207c33c8e97045a1a4c0f780e9189a052c1e4837f0ac62f6441140f38a2a14640948007038e146c00980f3103a211c42481bf080a21340528c61196903ce28d801310a6146c00981230a2a146409481c7020e043c0a28181080a3a44079833b082a2a5a0a2c51b0a32145409481c7020e043c20288bd028a22e2081c10304c2377412e84c68277072404485988253167c3a64107808e0012052c1a90251023e3a9808e8083029402040cf8a0a033a082c2590b7d008e011831a8203170409d40558ebe09743bd40178a760eb477f8107003a005c0828101167e16c41b48e5700aa073461a857f02b6016c71a8edd048631e412d407585e601d2095c02514f5048617a80b703a102c60c1840c80b3101402c80e3016101660098d49080a35d471f8eef1b8a10546968d4917461cd402c8aa1109634540e1405980b221f44a182d712a902c60098d2d1ac208246a48ba3039202c42cf80cd082a1c346d98b5f15ae004c2828df9051e29744ed81c11525038e60480e317ad028e00981c91ac2028c156824103c9028e06680b10052146c28e83c306521054035ce81024100a600980891956146c0588029055a05e2014ccab0026028c1b780cd0162147428b851b039200a45af887f00c204ac140836d179606840d18c4f082e167c0f6822504220dea014c36f06c200a403540a3802602c465581c9019a01840ad83370646119c235859f014504ae2cc81ad02b502c6009802d8112004428b8d4919560e446b08225005a0a0428d851d04ce033428280610162167c13a8045006e08742e289990446071c1b781cd03f6128c295816306ca03fc0d2883310b22394095897a844735841048c1d044509d620a80b084d31db43b840ad84d202b2111cb67168e1e3c5b8421d8852119c20a821c816300446b080cd00c202c4156841719860eec18a815a805b0044140802c802300442bb85a7002200b40098d4909ee09846b082231b123bfc20a8bd8805b) (q (ReplayFast.packedGroup 6 0x152c01a804f078500d6017854b006a0aec003808b019608cc62080df0456099c01d82dd05ce039413788d5189631f40fe8042809f002c1048d470569010e10383c2807700ec6be86210c2a37dc560403b801618645554035810a08cc6208141012608d4017854b0412012c00680b5040a14ac2dc8035055a336a01ac2091d721414017854b001604140648035008a2edc36b85e71066238c0698166801f012c63e400b8076002c00789fe807b001c1e08522807708245df860b001636e4057800300ee0044013c0cf004e0444594821515f5009e0678a2304f227d2007c20904620182005c20900160ab41598027000e07fc187400b8016001415a400b8412018411b800f0086002c14f8d610e520232013c00f04120184029804b047208dc006400f8412018411b804b1806108c20f8db70dbe00f46c78027001e020c0538ad9013a077c099400f8412363c36f8061046e08e4601841f1b6e182c0078056804f082403082370472300c20f8db70dbe00f46c7860b03fe1cbc0f5800f854a0272006c04f00a20042005c00b04121c040308239046e36e44ff80871ac207fc398802700b22892005c03b0412002c0018bb8801700ec01f800f001a002c1048061046e08e402a81e100b6073c210829f0eda0d241f081a480b700fc006809d03960a9c1274055837a07ac04e842908da35345fd8348807700ec02a40599de2028202ac2090e0227fa01dc0550412021c5f8803b03fe35847878e9d0e62023c0d240558412021c6b0817f1de20622025c04b00a7006c723404b8052358420a8cec806b045c079402d84660182014c271005900860228021094e12ac00388448043001c0bd80210536358441b8029104e0ff455e4029906e05ec010829b1ac20fec55e40218042001c41f402181c220a40108839005220d2010c829005e152c1b780cb15661adc3688021106d00be00280368053170c25581708033001400385230219005e17285f9094e1ba44ad4011800e230c0f88005000e148c00888c0802b14b471d40118a96161408640058562004400a801918e600d41e08337056604c436f80ad06de0c942a58007000a047c5bf8ad30d1a02e403d8079008a082412084d1094e29ac05988d3116214cc096819a800b001434385cd00de316410983d3172900560088c7307820acc00b820f0029005e0088c7307820dbc00b80bb079e01b42be82c10029005e00883c10eed005600a8559056600441b78019000e3b747708417066e0c0c00b8069048208d466c89ff01a2224403d889d026e0b1200bc1510eed0056008836f082e006400282b30d0e173403784770a6e005462c833702de308c02a401588ee34e4191401185620acc62080050032001c0088131002a10540148017081a2d1c1128d8913b6031c10d40178a7600642e68415000e038407d801703c600b603d8b7e8053105416581311882001c01480e102fe05b439a8b7f13b63b7410d877500b60302014c41500c63104003840d168e07246a48225027a3624438830116be06941ec870c802b0ac4159800500220b2c0988007082e35741de86f3048a2fe40b680e1077e0052008c2b3000a004420b83bd0aba00a437e81230d9603845124029800e105c6ae80630d960d8c1b2875f18b10046014841505620acc00c8d390dfa048c070817d005a17340088cfe805b03840038ee104ad00a620a806305620acc00c800700523b842ac877706c636fc2df83d5016100a60028c41056631644ed85cd00de2fe43af821b06ca2482012cab101c5001e012807f000d00960358007080a004c32280f9082a1cac5128776800f01ac20a8007004a00a40254025800e01ac20a840500260ab46ba809d0b4638fc0628cf51a9200467768776800f00440358007080a033462c80250b7a3bec5ca402580d610140038011019a316420a85a31c7e15c414b830d030a0cac1b4815e802300440358007080a004c066802d1aea009471f8ee506de0544537853f005d0096066872a800f001c00980251bf201ac20a80590eee01ac20a8c4101fd00960358415151100460098024800f00b403584150026001c0398d6103920224029866f00220c8a039c02514dd00e601c8c40805f168c2b48e3f008a01cc6a48dc50b2a00ba003c06b000e3994395815080e729bc3d680450b461dac2b48279005f21cc0e18949005e251a035c06b0146039c0098cab197e2f5c01286a680d700b42d380a3036a32ec039809100d5028e2d485a7197601cc03580030146024621e822901221b2a073c5a900ff0a2c08c4073848201ae20b8061005a004c3b7807f197616a42d38e81197e14742b982ad1b2e3584001806700e627fc57982330f0e081403580fd034901ce0098d6103ba0dbc039407f802608f401682b51b2e004c6b081190b52019c7408eb91956097c03f8543023501fe0168e6b1956004c6b0836f06861b2a026c5231c4a2e7a01cc9450071012e003877680730af4073822101d2089c01c807f0006108c1608be9009a012c0768333154222ea076c263031e0b1c6c48d75081a1b8c36540e781d200e419989270e6a01fc21180e7140e08ba074c0031b3903960788044815308240304015802a02a2036c01500d9001600a800481c700540a74045802a011206bc0151265027e00a809e81a3005444c40cb802a0c22060c0151ac5) (ReplayFast.packedGroup 6 0x1142e288d3158e2402008c00f0016000c1568267008a001401b85c5000e007c008801902b2234c43381ab05e604b429780e1028639045db84ab1216178c31d810b0d9a1b6400a864b024212dc05b8c331c0e054c0aa89a101a900662538044801f002c003801f008a00640078003055a011400280370b8a141c0ac88d310ce06ac096852f01c2050c255890b0bc618ec33d8015196a12dc05b819b186623e406a81d703de024c01240198016000c156801b07da011400280370b8a001c00f800d0022141c087815911a6050c02f8ba70bc6180c31d85f30bf61344377864b00ea005470385691866094c15f81ef059a2382008c00f0089002e00d80050002001c00c816917ea0074132802100222a44005821703e62e5a008c011000e007c0228113001d008600c8005000e2fd400d816907da35c200ec001003200140038bf502d2018403d80091739006e000836f082e0024002800700c2006c00880190016148c06c818b0136089c2ca401b8002105c0048061002e0dbc19480071932001401b801f055a000c00e802101b22b64020827f0556006c12480811e1e0172010c045035e0cb4433401d808a1714003801f001a00740ac88d311f2050c2f180a4803b0114605801280030014000801d000e006447282ad15a10076003801f008a001401b801d0356000447780210482038400b88e9018218d40ec83f50ad61ad400186c50272004200ec0050039008e1b788f8804300d4447401f803e0904010401f82f600140038017008a02e441f8037096e256460585c30d6a205c36280e110723c5441b4017802e214400388b1008a001401b800101c2229445588a90a0e0bf41b788a6802f001c458801707fe22a200bc005006e06dc00388b1008a005c00882ad1056228472688a8801f129c480400b882a003c1948123000e003c002800b1a720f0c59f83ab0746018c04f83610df2210c577803f0452386402382b4803b00040b3400f8246002c120801b001e038c3cd801119ba07d46b5400f80723344210841f1b1e00fc69c8123024a03dc00781e9055603744358283051a363c00887ad0ed609b423c400f8482002e091801d001600440848007007a0eec1e0824d01c2001c068800f0e1e24c2007c00700420344007892f033e24b42e18d0a801f001c01080d1001e06ac5c68e6d01ad007600280530476001c2918bbf003a10546208007002233bc477801f004600ba00fcc41000e22544948c17171900765df80070a46014c008806306c235aa000c3251dca007c00e804501e200dc02285c5064a00d40ee800704822d2c156802702b206c40db852f096e00042c484d4804f01142e28065107e20ac41782f50bb212dc29786b703ee1b442a7401d806e00ec1928ee5188227c401389f3003e001c01a82ad139e163405f8241107e00740d58158803b00ec00e81470b8a011200ec01d02ae065c49c40278076007c133832518823b9401a8003051627c44db89cf1356111c01981c50c3619644f5841513de1644177401f864a31040038ee50022007c01b803b004e273c13b827904da26dc4d582831395009e29189f2803f00dc0228325006a077400880070482009c03281b7003e0562013c037008a001c41f882b003f14246d14015913a0904458400f81a20674007817a8013005419983c1003e0cc420a83290012090400388931ace019c03d889d07f62e7c0268b930a0e000c6568ae28013001c1e0852305160f040138415000e007c00a818b0052213c03d80088053007c1b78a10804f001c0018522803f0eec00a824100a6224c00f8d611d9a076c1c68c58801f05740ca800f02ed007e120804b00a60f041dd8007002a148c1568d611d9a0c1200ac00b003d003e28380aa801b06a40d3817a80170034005802f0052069c00780450952006400980950ca204d417385870c12036a009c1871c9a0ab40d8400f808a00a40d3802f000e0824030822b0776002c2e2815900322404482809504ce043c296812f055a234c4b28d3f18260e4c2f98c950c961a2416d80c2801b0eec0058325000a00dc002885d000e0824030822b008a205c42f801910ce1a3c00a82ad0a0e12a436686d510aa0e8432586b91a1e3424185400b804e000c015820913fe00b401589ff006a009c15980130412002c6ab800d001e1bea006c027006a0a2c005c02b13fe08240308235001a00ac10480270666002c08e8031082a0aaa006c00f0019009e015802713fe02a41198011046a0b1c0098d5d041201246b54027805600441048cd9039e3ac42108423001e255c37d8263004e01da01ac209003e0182015c2090056012c16580530022004c104807b05aa3574532402b80560acc05482cb0412012c0298013046608d404282051aae0032015c0a90596007c1048053029a105404640298412008200fc029005e152c772803b005600d400f8b4b0412000c1658db9177e00443d48ba0805700bc014803b0a963b945a58209145a00ac5cd821915a500a6014800717f900a60038029002200bc02285c511de0b8c284804311c6342435b81730d69010e0b3800b156207bc04c807d043d00a600388ef0052059c017854b1dca011400580351562000c4ff883311c6024c1f140298412000c01487068077152c0724035806a08d41198209000636e45df8011058e02f201ac233005e))) (q (ReplayFast.packedGroup 3 0x1b9c0a186b91a12232200ac01703b20182009c003055a011400280370b8a004a008c003055a011400280370b8a0044283801382b2234c43381ab01c2050c485867b063a008a008c2ad008a001401b85c510ba240446580e105e614bc47d856b041a12d409a400d801e002c00d8001000e007c022800d002600540c380111201005600182ad008a001401b85c50a0e234c0a186b71a12008a009c165055a011400280370b8a00540098071158e043c00c88c5077610345cc8a9e8027001401b8013008a00461b7809711e1003e00582ad008a001401b8007003e003c00884a70029006602285c5158e043c69f88cc802b) (q (ReplayFast.packedGroup 2 0x34008800310ba240407088fb05fa04d2001c01f00160ab4007800d000e00040088013000a006c1f68002800b011400280370b8a06bc0d880e10a5e03ac71d8e031d65000e002803700060ab413380450b8a06ac6b8828b050203341b78769002a002456f8a9f173600cc34a810b0c2a18fc6bc87050dca) (ReplayFast.packedGroup 0 0x1000e007c022800b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19994 : (runProg 6 (evenMask 217) (s19994,get4 s19994 0) p19994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h44 h76 h84 h88 h94 h96 h98 h102 h104 h106 h112 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s19994 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1071,(R Z6906 u94 94),Z1071,Z1071⟩,(R u38 Z2368 38),Z3452⟩,⟨⟨(R u65 Z221 65),Z5156,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1318 92),(R Z7127 u94 94),(R u92 Z1318 92),(R u92 Z1318 92)⟩,Z2687,Z3697⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7439 u44 44) u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2958 113),(R Z4024 u106 106)⟩,⟨⟨Z715,(R (R Z6547 u34 34) u98 98),Z715,Z715⟩,⟨Z2104,(R (R (R Z7762 u34 34) u44 44) u98 98),Z2104,Z2104⟩,(R u127 Z3166 127),Z4310⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4913 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1103 88),Z6945,(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R u113 Z2526 113),Z3498⟩,⟨⟨Z281,(R (R Z5209 u20 20) u84 84),Z281,Z281⟩,⟨(R u92 Z1376 92),(R Z7166 u44 44),(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R u113 Z2745 113),Z3765⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5339,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1815,Z7487,Z1815,Z1815⟩,Z3013,Z4132⟩,⟨⟨(R u79 Z748 79),Z6735,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2214 u44 44),(R Z7852 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R (R Z3224 u118 118) u128 128),Z4492⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4938 u76 76),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z6998 u34 34) u98 98),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,(R u49 Z2543 49),Z3555⟩,⟨⟨(R u79 Z340 79),(R (R Z5233 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1471,(R (R (R Z7238 u34 34) u94 94) u98 98),Z1471,Z1471⟩,(R u127 Z2841 127),Z3842⟩,⟨⟨(R Z587 u44 44),(R Z5525 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1897,(R (R (R Z7688 u34 34) u94 94) u98 98),Z1897,Z1897⟩,(R u127 Z3057 127),(R (R Z4204 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R (R Z6783 u34 34) u98 98),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u112 Z2285 112),(R u63 Z3265 63),(R Z4652 u106 106)⟩⟩,⟨⟨⟨Z146,(R (R Z5068 u20 20) u84 84),Z146,Z146⟩,⟨Z1285,(R Z7048 u44 44),Z1285,Z1285⟩,(R u113 Z2622 113),Z3642⟩,⟨⟨(R u88 Z391 88),(R (R Z5257 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1517,(R Z7286 u44 44),Z1517,Z1517⟩,(R u88 Z2892 88),Z3874⟩,⟨⟨(R u79 Z660 79),(R Z5822 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z2004 104),(R (R Z7737 u34 34) u98 98),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u92 Z3112 92),(R (R Z4243 u20 20) u84 84)⟩,⟨⟨Z961,(R (R (R Z6846 u34 34) u98 98) u118 118),Z961,Z961⟩,Z2341,Z3393,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z6914,Z1076,Z1076⟩,Z2384,Z3458⟩,⟨⟨(R u65 Z232 65),(R (R Z5194 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1329 92),(R (R (R Z7132 u34 34) u44 44) u98 98),(R u92 Z1329 92),(R u92 Z1329 92)⟩,(R Z2696 u84 84),Z3716⟩,⟨⟨Z459,(R (R Z5305 u20 20) u84 84),Z459,Z459⟩,⟨Z1787,(R Z7443 u94 94),Z1787,Z1787⟩,Z2978,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R (R Z6563 u34 34) u98 98) u118 118),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z2109,(R (R (R Z7766 u34 34) u98 98) u118 118),Z2109,Z2109⟩,Z3186,Z4374⟩⟩,⟨⟨⟨Z35,(R (R (R Z4921 u20 20) u76 76) u84 84),Z35,Z35⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6969 u118 118),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u113 Z2530 113),Z3505⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1387,Z7171,Z1387,Z1387⟩,Z2768,Z3774⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5380,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u104 Z1849 104),(R (R Z7586 u94 94) u118 118),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R Z3017 u106 106),(R Z4164 u106 106)⟩,⟨⟨(R u15 Z760 15),Z6744,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2223,(R (R (R Z3229 u94 94) u118 118) u128 128),Z4512⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4971 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z7011 u44 44),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,(R u49 Z2550 49),Z3561⟩,⟨⟨(R u79 Z346 79),(R (R Z5239 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1493,(R (R Z7246 u94 94) u118 118),Z1493,Z1493⟩,(R u127 Z2850 127),Z3849⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5567 u106 106),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1922 u102 102),(R (R (R Z7693 u34 34) u94 94) u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3068,(R (R Z4215 u20 20) u84 84)⟩,⟨⟨Z908,(R Z6813 u44 44),Z908,Z908⟩,Z2317,Z3318,Z4674⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5074,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1293,(R Z7063 u44 44),Z1293,Z1293⟩,(R u113 Z2633 113),Z3651⟩,⟨⟨Z406,(R (R Z5272 u20 20) u84 84),Z406,Z406⟩,⟨(R Z1521 u32 32),(R Z7292 u118 118),(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u49 Z2921 49),Z3878⟩,⟨⟨Z688,Z6019,Z688,Z688⟩,⟨(R u104 Z2010 104),(R (R Z7744 u34 34) u98 98),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3124,(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),Z6873,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2345 u111 111),Z3399,(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1084,(R (R Z6922 u34 34) u98 98),Z1084,Z1084⟩,(R u63 (R u15 Z2420 15) 63),Z3465⟩,⟨⟨(R u65 Z239 65),(R (R Z5200 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R (R Z7136 u34 34) u98 98),Z1341,Z1341⟩,Z2700,Z3733⟩,⟨⟨Z474,(R (R Z5312 u20 20) u84 84),Z474,Z474⟩,⟨Z1796,(R (R (R Z7448 u34 34) u44 44) u98 98),Z1796,Z1796⟩,Z2987,(R Z4084 u76 76)⟩,⟨⟨(R u15 Z728 15),Z6714,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2134 u106 106),(R Z7788 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3197,Z4418⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1156 88),(R Z6989 u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2534 113),Z3522⟩,⟨⟨(R Z299 u102 102),(R (R Z5221 u20 20) u84 84),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z7197 u44 44),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,(R u63 Z2808 63),Z3823⟩,⟨⟨(R u15 Z531 15),Z5407,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z1861 104),(R (R Z7593 u34 34) u98 98),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u63 Z3031 63),(R (R Z4190 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6751,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2236 u111 111),(R u63 Z3237 63),Z4572⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5058 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z7031,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,(R (R Z2593 u98 98) u118 118),Z3579⟩,⟨⟨(R Z375 u40 40),(R (R Z5245 u20 20) u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z7251 u34 34) u98 98),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,Z2860,Z3860⟩,⟨⟨(R u15 Z630 15),(R Z5591 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1934 38),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R (R Z3094 u28 28) u44 44),(R (R (R Z4226 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z913 u84 84),(R Z6835 u94 94),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2327,Z3323,Z4708⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5105,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1297,(R (R Z7097 u34 34) u98 98),Z1297,Z1297⟩,Z2645,Z3672⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7351 u94 94) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2940 113),Z3882⟩,⟨⟨Z693,(R (R Z6195 u34 34) u98 98),Z693,Z693⟩,⟨(R u104 Z2062 104),(R (R (R Z7754 u34 34) u44 44) u98 98),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u127 Z3151 127),Z4262⟩,⟨⟨Z1025,(R Z6881 u118 118),Z1025,Z1025⟩,Z2354,Z3418,(R (R Z4771 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4905 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1094,(R Z6941 u44 44),Z1094,Z1094⟩,(R u49 Z2515 49),Z3491⟩,⟨⟨(R u38 Z263 38),(R (R Z5205 u20 20) u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u92 Z1369 92),(R Z7158 u44 44),(R u92 Z1369 92),(R u92 Z1369 92)⟩,(R u113 Z2738 113),Z3747⟩,⟨⟨Z484,(R Z5333 u106 106),Z484,Z484⟩,⟨Z1810,(R (R Z7452 u34 34) u98 98),Z1810,Z1810⟩,Z3002,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z735 15),Z6727,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2155,(R Z7813 u118 118),Z2155,Z2155⟩,Z3201,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1162 88),(R (R Z6993 u34 34) u98 98),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u113 Z2538 113),Z3536⟩,⟨⟨(R u15 Z309 15),(R (R Z5227 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1452,Z7218,Z1452,Z1452⟩,(R u63 Z2826 63),Z3829⟩,⟨⟨(R u79 Z556 79),Z5442,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,(R (R Z7625 u44 44) u118 118),Z1871,Z1871⟩,(R u127 Z3049 127),(R (R Z4196 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6762 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2241 u111 111),(R u127 Z3253 127),Z4628⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5063 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,Z7040,Z1260,Z1260⟩,(R u49 Z2598 49),Z3602⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5251 u20 20) u84 84) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1507,(R (R (R Z7255 u34 34) u98 98) u118 118),Z1507,Z1507⟩,(R (R Z2883 u24 24) u40 40),Z3864⟩,⟨⟨(R u79 Z646 79),(R Z5769 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R Z7732 u94 94) u118 118),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,(R u92 Z3101 92),(R (R Z4234 u20 20) u84 84)⟩,⟨⟨Z934,(R (R Z6842 u34 34) u98 98),Z934,Z934⟩,Z2331,Z3328,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5120 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1307,Z7106,Z1307,Z1307⟩,(R Z2671 u20 20),Z3682⟩,⟨⟨(R u65 Z437 65),(R (R Z5291 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7389 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2952 113),(R (R Z3907 u20 20) u84 84)⟩,⟨⟨Z697,(R (R (R Z6495 u34 34) u94 94) u98 98),Z697,Z697⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R Z7758 u34 34) u98 98),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R u127 Z3162 127),(R Z4288 u106 106)⟩,⟨⟨Z1051,(R Z6896 u44 44),Z1051,Z1051⟩,Z2358,Z3436,(R (R Z4781 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4792 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1072,(R (R Z6907 u34 34) u98 98),Z1072,Z1072⟩,(R Z2371 u48 48),Z3454⟩,⟨⟨(R u65 Z225 65),(R Z5175 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1322,(R (R Z7128 u34 34) u98 98),Z1322,Z1322⟩,Z2690,Z3699⟩,⟨⟨(R u65 Z449 65),(R (R Z5300 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,(R Z7440 u94 94),Z1765,Z1765⟩,Z2961,Z4028⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R (R Z6551 u34 34) u44 44) u98 98),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z2105,(R (R Z7763 u34 34) u98 98),Z2105,Z2105⟩,Z3175,Z4312⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4915 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1105 88),(R Z6960 u94 94),(R u88 Z1105 88),(R u88 Z1105 88)⟩,(R u113 Z2527 113),Z3500⟩,⟨⟨Z287,(R (R Z5210 u20 20) u84 84),Z287,Z287⟩,⟨(R u92 Z1377 92),(R Z7168 u118 118),(R u92 Z1377 92),(R u92 Z1377 92)⟩,(R Z2750 u118 118),Z3767⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5351,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1817,(R Z7488 u118 118),Z1817,Z1817⟩,(R Z3014 u106 106),Z4140⟩,⟨⟨(R u79 Z751 79),(R Z6737 u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2217,(R (R (R Z3225 u94 94) u118 118) u128 128),Z4496⟩⟩,⟨⟨⟨Z88,(R (R Z4945 u76 76) u106 106),Z88,Z88⟩,⟨(R u88 Z1212 88),(R (R (R Z6999 u34 34) u98 98) u118 118),(R u88 Z1212 88),(R u88 Z1212 88)⟩,(R u49 Z2545 49),Z3557⟩,⟨⟨(R u79 Z341 79),(R (R Z5234 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1490,(R (R Z7243 u44 44) u94 94),Z1490,Z1490⟩,(R u127 Z2846 127),Z3845⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5544 u106 106),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1918 u102 102),(R (R (R Z7689 u34 34) u94 94) u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3061 127),(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R Z888 u20 20),(R Z6788 u44 44),(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R Z2292 u76 76) u106 106),(R u63 Z3266 63),(R Z4656 u106 106)⟩⟩,⟨⟨⟨Z152,(R (R Z5070 u20 20) u84 84),Z152,Z152⟩,⟨Z1286,Z7050,Z1286,Z1286⟩,(R u113 Z2623 113),Z3644⟩,⟨⟨(R u104 Z392 104),(R (R Z5269 u20 20) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1518,(R Z7288 u118 118),Z1518,Z1518⟩,(R u104 (R u88 Z2895 88) 104),Z3875⟩,⟨⟨Z669,(R Z5851 u106 106),Z669,Z669⟩,⟨(R u104 Z2006 104),(R (R (R Z7739 u34 34) u98 98) u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u92 Z3113 92),(R (R Z4244 u20 20) u84 84)⟩,⟨⟨Z962,(R (R Z6847 u34 34) u98 98),Z962,Z962⟩,(R Z2342 u111 111),Z3394,(R (R Z4751 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4798,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1081,(R Z6915 u118 118),Z1081,Z1081⟩,(R u112 Z2390 112),Z3460⟩,⟨⟨(R u65 Z233 65),(R (R Z5195 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1330 92),(R (R Z7133 u34 34) u98 98),(R u92 Z1330 92),(R u92 Z1330 92)⟩,(R Z2697 u84 84),Z3718⟩,⟨⟨Z463,(R (R Z5306 u20 20) u84 84),Z463,Z463⟩,⟨Z1788,(R (R Z7444 u34 34) u98 98),Z1788,Z1788⟩,Z2981,(R (R (R Z4056 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R (R Z6567 u34 34) u98 98),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R Z2130 u106 106),(R (R Z7767 u34 34) u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3194,Z4392⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R (R (R Z6982 u34 34) u94 94) u98 98),Z1129,Z1129⟩,(R u113 Z2531 113),Z3506⟩,⟨⟨(R Z296 u102 102),(R (R Z5217 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1393 u95 95),(R Z7177 u94 94),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u38 Z2769 38),Z3794⟩,⟨⟨Z512,Z5381,Z512,Z512⟩,⟨(R u104 Z1850 104),(R Z7587 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3018,Z4168⟩,⟨⟨(R u15 Z763 15),Z6745,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2224,(R u63 Z3232 63),Z4560⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4972 u76 76) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z7028 u44 44),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,(R u113 Z2569 113),Z3572⟩,⟨⟨Z349,(R (R (R Z5240 u20 20) u84 84) u106 106),Z349,Z349⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z7247 u94 94),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u127 Z2852 127),Z3854⟩,⟨⟨Z618,(R Z5569 u106 106),Z618,Z618⟩,⟨Z1923,(R (R (R Z7694 u34 34) u94 94) u98 98),Z1923,Z1923⟩,Z3071,(R (R Z4216 u20 20) u84 84)⟩,⟨⟨Z910,Z6815,Z910,Z910⟩,Z2318,Z3319,Z4676⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5078,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1294,(R Z7071 u94 94),Z1294,Z1294⟩,(R u113 Z2634 113),Z3661⟩,⟨⟨(R u1 Z408 1),(R (R Z5274 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1522 u32 32),(R Z7296 u94 94),(R Z1522 u32 32),(R Z1522 u32 32)⟩,(R u49 Z2927 49),Z3879⟩,⟨⟨Z689,(R (R Z6061 u34 34) u98 98),Z689,Z689⟩,⟨(R u104 Z2013 104),(R (R Z7745 u34 34) u98 98),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u63 Z3127 63),(R (R Z4252 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z6875 u44 44),(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2347 u111 111),Z3412,(R (R Z4768 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1085,(R Z6930 u118 118),Z1085,Z1085⟩,(R u63 (R u15 Z2421 15) 63),Z3467⟩,⟨⟨Z247,(R (R (R Z5201 u20 20) u84 84) u106 106),Z247,Z247⟩,⟨Z1356,(R Z7140 u44 44),Z1356,Z1356⟩,(R u49 Z2706 49),Z3735⟩,⟨⟨Z475,Z5328,Z475,Z475⟩,⟨Z1797,(R (R Z7449 u34 34) u98 98),Z1797,Z1797⟩,Z2990,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u15 Z731 15),(R Z6720 u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2142,(R Z7792 u118 118),Z2142,Z2142⟩,Z3198,Z4420⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1158 88),(R (R Z6990 u94 94) u118 118),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2535 113),Z3524⟩,⟨⟨Z300,(R (R Z5222 u20 20) u84 84),Z300,Z300⟩,⟨(R u96 (R u92 Z1433 92) 96),Z7198,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,(R u63 Z2811 63),Z3826⟩,⟨⟨(R u79 Z550 79),Z5415,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 Z1862 104),(R (R (R Z7595 u34 34) u98 98) u118 118),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u63 Z3036 63),(R (R Z4191 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6753 u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2237 u111 111),(R u63 Z3238 63),Z4580⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5059 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z7032 u118 118),Z1235,Z1235⟩,Z2594,Z3589⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5246 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1499 u95 95),(R (R (R Z7252 u34 34) u44 44) u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2870,Z3861⟩,⟨⟨(R u15 Z633 15),Z5651,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u38 Z1944 38),(R (R Z7726 u44 44) u94 94),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R (R Z3095 u28 28) u44 44),(R (R (R Z4228 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z914 u84 84),(R (R Z6837 u94 94) u118 118),(R Z914 u84 84),(R Z914 u84 84)⟩,Z2328,Z3324,Z4728⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5108 u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1298,Z7098,Z1298,Z1298⟩,Z2652,Z3677⟩,⟨⟨(R u1 Z424 1),(R (R Z5286 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7354 u34 34) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2943 113),Z3883⟩,⟨⟨Z694,(R (R Z6255 u34 34) u98 98),Z694,Z694⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z7755 u34 34) u98 98),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u127 Z3152 127),Z4266⟩,⟨⟨Z1038,Z6882,Z1038,Z1038⟩,Z2355,Z3432,(R (R Z4774 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4906 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z6942,Z1095,Z1095⟩,(R u49 Z2518 49),Z3493⟩,⟨⟨(R u38 Z267 38),(R (R Z5206 u20 20) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u92 Z1370 92),Z7159,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R u113 Z2739 113),Z3749⟩,⟨⟨Z491,Z5334,Z491,Z491⟩,⟨Z1812,Z7460,Z1812,Z1812⟩,Z3004,(R Z4120 u76 76)⟩,⟨⟨(R u15 Z738 15),Z6728,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z7846 u44 44) u118 118),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,Z3202,Z4466⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,(R (R Z6995 u34 34) u98 98),Z1171,Z1171⟩,(R u113 Z2540 113),Z3539⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1454,(R Z7222 u44 44),Z1454,Z1454⟩,(R u127 Z2834 127),Z3830⟩,⟨⟨(R u79 Z557 79),Z5465,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1873 38),(R Z7626 u44 44),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3050 127),(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6763,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u112 Z2273 112),(R u127 Z3254 127),Z4632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5065 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1268,(R Z7042 u94 94),Z1268,Z1268⟩,(R u49 Z2609 49),Z3604⟩,⟨⟨(R u88 Z382 88),(R (R Z5253 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1508,(R (R Z7256 u34 34) u98 98),Z1508,Z1508⟩,(R (R Z2884 u24 24) u40 40),Z3866⟩,⟨⟨(R u79 Z647 79),Z5787,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1977,(R (R Z7733 u34 34) u98 98),Z1977,Z1977⟩,(R u92 Z3106 92),(R (R Z4236 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z6843 u34 34) u44 44) u98 98),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2338,Z3352,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5128,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1308,(R (R (R Z7118 u34 34) u94 94) u98 98),Z1308,Z1308⟩,Z2678,Z3683⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7412 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2953 113),Z3980⟩,⟨⟨Z702,(R (R Z6527 u94 94) u118 118),Z702,Z702⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R (R Z7759 u34 34) u44 44) u98 98),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u127 Z3163 127),Z4292⟩,⟨⟨Z1059,Z6897,Z1059,Z1059⟩,(R u38 Z2365 38),Z3437,(R (R Z4782 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4793,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1074,(R Z6912 u44 44),Z1074,Z1074⟩,(R u112 Z2377 112),Z3455⟩,⟨⟨(R u65 Z226 65),Z5192,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1324,(R (R Z7129 u34 34) u98 98),Z1324,Z1324⟩,Z2694,Z3706⟩,⟨⟨(R u65 Z450 65),(R (R Z5302 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1770,(R Z7441 u94 94),Z1770,Z1770⟩,Z2965,Z4032⟩,⟨⟨(R Z719 u80 80),(R (R Z6555 u34 34) u98 98),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2107,(R (R (R Z7764 u34 34) u98 98) u118 118),Z2107,Z2107⟩,Z3177,Z4324⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4916 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z6961 u34 34) u98 98),Z1108,Z1108⟩,(R u113 Z2528 113),Z3501⟩,⟨⟨Z290,(R (R Z5212 u20 20) u84 84),Z290,Z290⟩,⟨Z1381,Z7169,Z1381,Z1381⟩,(R u38 Z2765 38),Z3771⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5353,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1818,(R (R (R Z7578 u34 34) u94 94) u98 98),Z1818,Z1818⟩,(R Z3015 u106 106),Z4152⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R Z6738 u34 34) u98 98),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,Z2218,(R (R Z3226 u94 94) u128 128),Z4504⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4951 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z7000 u34 34) u98 98),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,(R u49 Z2546 49),Z3559⟩,⟨⟨(R u79 Z343 79),(R (R Z5235 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1491,(R Z7244 u94 94),Z1491,Z1491⟩,(R u127 Z2847 127),Z3847⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5550,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1919 u102 102),(R (R (R Z7691 u34 34) u94 94) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3062 127),(R (R Z4213 u20 20) u84 84)⟩,⟨⟨Z889,Z6790,Z889,Z889⟩,Z2295,(R u63 Z3269 63),(R Z4664 u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z5071 u20 20) u84 84),Z159,Z159⟩,⟨Z1287,Z7052,Z1287,Z1287⟩,(R u113 Z2624 113),Z3645⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1519,(R Z7290 u118 118),Z1519,Z1519⟩,(R u104 (R u88 Z2904 88) 104),Z3876⟩,⟨⟨Z671,Z5872,Z671,Z671⟩,⟨(R u104 Z2007 104),(R (R Z7740 u34 34) u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u92 Z3117 92),(R (R Z4246 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z6860,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2343 u111 111),Z3395,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z6916,Z1082,Z1082⟩,(R (R Z2399 u102 102) u106 106),Z3463⟩,⟨⟨(R u65 Z237 65),(R (R Z5196 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1334,(R (R Z7134 u34 34) u98 98),Z1334,Z1334⟩,(R Z2698 u84 84),Z3719⟩,⟨⟨Z471,(R (R Z5310 u20 20) u84 84),Z471,Z471⟩,⟨Z1789,(R (R Z7445 u34 34) u98 98),Z1789,Z1789⟩,Z2984,(R Z4060 u76 76)⟩,⟨⟨(R u15 Z726 15),Z6597,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2131 u106 106),(R (R (R Z7768 u34 34) u98 98) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3195,Z4404⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),(R (R Z6987 u44 44) u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2532 113),Z3517⟩,⟨⟨(R Z297 u102 102),(R (R Z5219 u20 20) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R Z7191 u94 94),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,(R u38 Z2773 38),Z3810⟩,⟨⟨(R u15 Z518 15),(R Z5401 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 Z1851 104),(R (R Z7589 u34 34) u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u63 Z3024 63),Z4180⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6746 u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2229,(R u63 Z3233 63),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4974 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1224 88),(R (R Z7029 u44 44) u118 118),(R u88 Z1224 88),(R u88 Z1224 88)⟩,(R u113 Z2571 113),Z3575⟩,⟨⟨Z353,(R (R Z5241 u20 20) u84 84),Z353,Z353⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z7248 u34 34) u98 98),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,Z2855,Z3858⟩,⟨⟨(R u15 Z621 15),(R Z5571 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1932 38),(R (R (R (R Z7695 u34 34) u94 94) u98 98) u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R Z3092 u44 44),(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),Z6817,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2319,Z3320,Z4692⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5081 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1295,(R (R Z7072 u34 34) u98 98),Z1295,Z1295⟩,(R u113 Z2635 113),Z3665⟩,⟨⟨(R u1 Z411 1),(R (R Z5275 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1525,(R (R (R Z7343 u34 34) u94 94) u98 98),Z1525,Z1525⟩,(R u49 Z2930 49),Z3880⟩,⟨⟨Z690,(R (R Z6063 u34 34) u98 98),Z690,Z690⟩,⟨(R Z2029 u111 111),(R (R (R Z7746 u34 34) u98 98) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z3128 63),Z4258⟩,⟨⟨Z969,(R Z6877 u44 44),Z969,Z969⟩,Z2348,Z3415,(R (R Z4769 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4861 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1086,(R Z6935 u94 94),Z1086,Z1086⟩,(R u112 (R u104 Z2491 104) 112),Z3488⟩,⟨⟨Z261,(R (R Z5202 u20 20) u84 84),Z261,Z261⟩,⟨(R Z1364 u28 28),Z7144,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u49 Z2707 49),Z3739⟩,⟨⟨Z478,Z5330,Z478,Z478⟩,⟨Z1808,(R (R Z7450 u34 34) u98 98),Z1808,Z1808⟩,Z2992,(R Z4098 u76 76)⟩,⟨⟨(R u15 Z732 15),(R (R Z6721 u34 34) u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2143,Z7804,Z2143,Z2143⟩,Z3199,Z4422⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1159 88),(R Z6991 u94 94),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2536 113),Z3525⟩,⟨⟨(R u15 Z305 15),(R (R Z5223 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),(R Z7200 u118 118),(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,(R u63 Z2814 63),Z3827⟩,⟨⟨(R u79 Z551 79),Z5416,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 Z1863 104),(R (R Z7596 u34 34) u98 98),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u63 Z3037 63),(R (R Z4192 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z6754 u34 34) u98 98),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R Z2238 u111 111),(R u63 Z3241 63),Z4588⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5060 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,(R Z7034 u118 118),Z1236,Z1236⟩,(R u49 Z2596 49),Z3598⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5248 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1505,(R (R Z7253 u34 34) u98 98),Z1505,Z1505⟩,(R Z2880 u40 40),Z3862⟩,⟨⟨(R u15 Z634 15),(R Z5665 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R Z7728 u94 94) u118 118),(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,(R (R Z3096 u28 28) u44 44),(R (R Z4230 u20 20) u84 84)⟩,⟨⟨Z915,(R Z6838 u94 94),Z915,Z915⟩,Z2329,Z3325,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5112,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1305,(R Z7102 u44 44),Z1305,Z1305⟩,Z2664,Z3679⟩,⟨⟨(R u1 Z426 1),(R (R Z5289 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7360 u34 34) u98 98) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2946 113),Z3885⟩,⟨⟨Z695,(R (R Z6311 u34 34) u98 98),Z695,Z695⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z7756 u34 34) u98 98),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u127 Z3153 127),Z4268⟩,⟨⟨Z1046,Z6888,Z1046,Z1046⟩,(R u38 Z2356 38),Z3433,(R (R (R Z4777 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4907 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z6943,Z1096,Z1096⟩,(R u49 Z2524 49),Z3495⟩,⟨⟨Z268,(R (R Z5207 u20 20) u84 84),Z268,Z268⟩,⟨(R u92 Z1371 92),(R Z7164 u44 44),(R u92 Z1371 92),(R u92 Z1371 92)⟩,(R u113 Z2743 113),Z3756⟩,⟨⟨Z502,Z5335,Z502,Z502⟩,⟨Z1813,Z7467,Z1813,Z1813⟩,Z3009,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z6729 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2189,(R (R Z7848 u44 44) u118 118),Z2189,Z2189⟩,Z3203,Z4476⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1174,(R (R (R Z6996 u34 34) u44 44) u98 98),Z1174,Z1174⟩,Z2541,Z3542⟩,⟨⟨(R u79 Z331 79),(R (R Z5230 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1455,Z7224,Z1455,Z1455⟩,(R u127 Z2837 127),Z3831⟩,⟨⟨(R Z562 u76 76),(R Z5514 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u38 Z1875 38),(R Z7628 u118 118),(R u38 Z1875 38),(R u38 Z1875 38)⟩,(R u127 Z3051 127),(R (R Z4200 u20 20) u84 84)⟩,⟨⟨Z864,(R (R Z6769 u34 34) u98 98),Z864,Z864⟩,(R u112 Z2274 112),(R u127 Z3257 127),Z4640⟩⟩,⟨⟨⟨Z139,(R (R (R Z5066 u20 20) u84 84) u106 106),Z139,Z139⟩,⟨Z1282,(R (R Z7043 u34 34) u98 98),Z1282,Z1282⟩,(R u49 Z2610 49),Z3613⟩,⟨⟨(R u104 Z386 104),(R (R Z5255 u20 20) u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1509,Z7264,Z1509,Z1509⟩,(R (R Z2885 u24 24) u40 40),Z3868⟩,⟨⟨(R u79 Z648 79),Z5788,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2001 u40 40),(R (R Z7735 u34 34) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u92 Z3107 92),(R (R Z4241 u20 20) u84 84)⟩,⟨⟨(R Z941 u20 20),(R (R Z6844 u34 34) u98 98),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2339,Z3375,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5150 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 Z1316 92),(R (R Z7123 u44 44) u94 94),(R u92 Z1316 92),(R u92 Z1316 92)⟩,Z2681,Z3684⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7421 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2955 113),(R (R Z3982 u20 20) u84 84)⟩,⟨⟨Z704,(R (R Z6535 u34 34) u98 98),Z704,Z704⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R Z7760 u34 34) u44 44) u98 98),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u127 Z3164 127),Z4296⟩,⟨⟨Z1063,(R Z6899 u118 118),Z1063,Z1063⟩,(R u38 Z2366 38),Z3439,(R (R Z4783 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4794,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1075,Z6913,Z1075,Z1075⟩,(R u112 Z2378 112),Z3456⟩,⟨⟨(R u65 Z227 65),(R (R Z5193 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1328 92),(R (R Z7131 u34 34) u98 98),(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R Z2695 u84 84),Z3708⟩,⟨⟨(R u65 Z452 65),(R (R Z5304 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1786,(R (R Z7442 u94 94) u118 118),Z1786,Z1786⟩,Z2977,(R Z4052 u76 76)⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z6559 u34 34) u98 98),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z2108,(R (R Z7765 u34 34) u98 98),Z2108,Z2108⟩,Z3184,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4920 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1114 88),(R Z6966 u44 44),(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R u113 Z2529 113),Z3503⟩,⟨⟨Z294,(R (R Z5214 u20 20) u84 84),Z294,Z294⟩,⟨Z1382,(R Z7170 u118 118),Z1382,Z1382⟩,(R u38 Z2767 38),Z3773⟩,⟨⟨(R Z510 u106 106),Z5379,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1828,(R (R Z7583 u44 44) u94 94),Z1828,Z1828⟩,(R Z3016 u106 106),Z4160⟩,⟨⟨(R u15 Z759 15),(R Z6743 u44 44),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2219,(R (R (R Z3227 u94 94) u118 118) u128 128),Z4510⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4952 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z7004 u44 44),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,(R u49 Z2548 49),Z3560⟩,⟨⟨(R u79 Z344 79),(R (R Z5237 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1492,(R Z7245 u94 94),Z1492,Z1492⟩,(R u127 Z2849 127),Z3848⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5559 u106 106),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1920 u102 102),(R (R (R (R Z7692 u34 34) u44 44) u94 94) u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3063 127),(R (R Z4214 u20 20) u84 84)⟩,⟨⟨Z907,Z6812,Z907,Z907⟩,Z2312,Z3317,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5072 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1288,(R (R Z7058 u34 34) u98 98),Z1288,Z1288⟩,(R u113 Z2632 113),Z3649⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5271 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1520,Z7291,Z1520,Z1520⟩,(R u49 Z2920 49),Z3877⟩,⟨⟨Z680,(R (R Z5991 u34 34) u98 98),Z680,Z680⟩,⟨(R u104 Z2009 104),(R (R (R Z7743 u34 34) u44 44) u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3118 u128 128),(R (R Z4248 u20 20) u84 84)⟩,⟨⟨(R Z965 u84 84),Z6871,(R Z965 u84 84),(R Z965 u84 84)⟩,(R Z2344 u111 111),Z3397,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4819 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1083,(R Z6921 u94 94),Z1083,Z1083⟩,(R u63 (R u15 Z2417 15) 63),Z3464⟩,⟨⟨(R u65 Z238 65),(R (R Z5198 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z7135 u34 34) u98 98) u118 118),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2699 u84 84),Z3721⟩,⟨⟨Z472,(R (R Z5311 u20 20) u84 84),Z472,Z472⟩,⟨Z1791,(R (R Z7447 u34 34) u98 98),Z1791,Z1791⟩,Z2986,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z727 15),Z6713,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2133 u106 106),(R Z7774 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3196,Z4412⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),(R Z6988 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2533 113),Z3521⟩,⟨⟨(R Z298 u102 102),(R (R Z5220 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u92 Z1424 92),(R (R Z7192 u34 34) u98 98),(R u92 Z1424 92),(R u92 Z1424 92)⟩,Z2775,Z3813⟩,⟨⟨(R u15 Z519 15),(R Z5402 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1853,(R (R (R Z7592 u34 34) u44 44) u98 98),Z1853,Z1853⟩,(R u63 Z3025 63),Z4188⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6747,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2235,(R u63 Z3234 63),Z4568⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5057 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z7030 u44 44),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,(R u113 Z2576 113),Z3578⟩,⟨⟨Z364,(R (R Z5244 u20 20) u84 84),Z364,Z364⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7249 u34 34) u98 98),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2859,Z3859⟩,⟨⟨(R u15 Z622 15),Z5585,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1933 38),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R Z3093 u28 28),(R (R Z4224 u20 20) u84 84)⟩,⟨⟨(R Z912 u84 84),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z912 u84 84),(R Z912 u84 84)⟩,Z2326,Z3321,Z4700⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5087,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1296,(R Z7096 u94 94),Z1296,Z1296⟩,(R u113 Z2636 113),Z3671⟩,⟨⟨(R u1 Z414 1),(R (R Z5276 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1526 u32 32),(R Z7344 u94 94),(R Z1526 u32 32),(R Z1526 u32 32)⟩,(R u49 Z2932 49),Z3881⟩,⟨⟨Z691,(R (R Z6131 u34 34) u98 98),Z691,Z691⟩,⟨(R u112 (R u104 Z2061 104) 112),(R (R Z7747 u34 34) u98 98),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u63 Z3140 63),Z4260⟩,⟨⟨Z1023,Z6878,Z1023,Z1023⟩,(R u38 Z2353 38),Z3417,(R (R Z4770 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,(R (R Z6936 u34 34) u98 98),Z1093,Z1093⟩,(R (R u112 (R (R Z2503 u80 80) u111 111) 112) u128 128),Z3489⟩,⟨⟨(R u38 Z262 38),(R (R Z5203 u20 20) u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1366 u28 28),(R Z7147 u44 44),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u49 Z2719 49),Z3742⟩,⟨⟨Z483,Z5332,Z483,Z483⟩,⟨Z1809,(R (R (R Z7451 u34 34) u98 98) u118 118),Z1809,Z1809⟩,Z2998,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z733 15),(R Z6726 u44 44),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z2146,(R Z7811 u44 44),Z2146,Z2146⟩,Z3200,Z4424⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1161 88),(R (R Z6992 u34 34) u98 98),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2537 113),Z3534⟩,⟨⟨(R u15 Z308 15),(R (R Z5225 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1447,(R Z7216 u94 94),Z1447,Z1447⟩,(R u63 Z2815 63),Z3828⟩,⟨⟨(R u79 Z555 79),Z5417,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1868 u98 98),Z7604,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u127 Z3045 127),(R (R Z4194 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6761,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z2240 u111 111),(R u63 Z3247 63),(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5061 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,(R Z7036 u118 118),Z1259,Z1259⟩,(R u49 Z2597 49),Z3601⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5250 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1506,(R (R Z7254 u34 34) u98 98),Z1506,Z1506⟩,(R (R Z2882 u24 24) u40 40),Z3863⟩,⟨⟨(R u79 Z645 79),Z5671,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z7730 u94 94) u118 118),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R (R Z3097 u28 28) u44 44),(R (R Z4232 u20 20) u84 84)⟩,⟨⟨Z917,(R (R Z6840 u34 34) u98 98),Z917,Z917⟩,Z2330,Z3327,(R (R (R Z4734 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z194,Z5114,Z194,Z194⟩,⟨Z1306,Z7104,Z1306,Z1306⟩,(R Z2670 u20 20),Z3680⟩,⟨⟨(R u65 Z434 65),(R (R Z5290 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7365 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2947 113),Z3886⟩,⟨⟨Z696,(R (R Z6411 u34 34) u98 98),Z696,Z696⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R (R Z7757 u34 34) u98 98) u118 118),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u127 Z3154 127),Z4284⟩,⟨⟨Z1048,(R (R Z6891 u34 34) u98 98),Z1048,Z1048⟩,(R u38 Z2357 38),Z3434,(R (R Z4779 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4909 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u24 24),(R Z6944 u118 118),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u113 Z2525 113),Z3496⟩,⟨⟨Z275,(R (R Z5208 u20 20) u84 84),Z275,Z275⟩,⟨(R u92 Z1375 92),(R (R Z7165 u44 44) u118 118),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u113 Z2744 113),Z3763⟩,⟨⟨(R Z506 u76 76),Z5337,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1814,(R (R Z7481 u44 44) u118 118),Z1814,Z1814⟩,(R Z3012 u106 106),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u79 Z747 79),Z6731,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2212 u44 44),(R Z7851 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3209,Z4484⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1181 u95 95),(R (R Z6997 u34 34) u98 98),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u49 Z2542 49),Z3553⟩,⟨⟨(R u79 Z334 79),(R (R Z5232 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1465,Z7226,Z1465,Z1465⟩,(R u127 Z2840 127),Z3832⟩,⟨⟨Z567,Z5522,Z567,Z567⟩,⟨Z1887,Z7631,Z1887,Z1887⟩,(R u127 Z3056 127),(R (R Z4202 u20 20) u84 84)⟩,⟨⟨(R Z886 u20 20),(R Z6782 u94 94),(R Z886 u20 20),(R Z886 u20 20)⟩,Z2276,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z4648⟩⟩,⟨⟨⟨Z141,(R (R Z5067 u20 20) u84 84),Z141,Z141⟩,⟨Z1283,Z7044,Z1283,Z1283⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5256 u20 20) u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1510,(R (R Z7285 u44 44) u118 118),Z1510,Z1510⟩,(R u104 Z2891 104),Z3873⟩,⟨⟨(R u79 Z656 79),(R Z5818 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2002 u40 40),(R (R (R Z7736 u34 34) u44 44) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3111,(R (R Z4242 u20 20) u84 84)⟩,⟨⟨Z960,(R (R Z6845 u34 34) u98 98),Z960,Z960⟩,Z2340,Z3392,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5152,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1317 92),(R (R Z7126 u94 94) u118 118),(R u92 Z1317 92),(R u92 Z1317 92)⟩,Z2684,Z3686⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2956 113),(R (R Z3984 u20 20) u84 84)⟩,⟨⟨Z706,(R (R Z6539 u34 34) u98 98),Z706,Z706⟩,⟨Z2084,(R (R (R (R Z7761 u34 34) u44 44) u98 98) u118 118),Z2084,Z2084⟩,(R u127 Z3165 127),Z4304⟩,⟨⟨Z1070,Z6902,Z1070,Z1070⟩,Z2367,Z3451,Z4785⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19994 ok19994)
