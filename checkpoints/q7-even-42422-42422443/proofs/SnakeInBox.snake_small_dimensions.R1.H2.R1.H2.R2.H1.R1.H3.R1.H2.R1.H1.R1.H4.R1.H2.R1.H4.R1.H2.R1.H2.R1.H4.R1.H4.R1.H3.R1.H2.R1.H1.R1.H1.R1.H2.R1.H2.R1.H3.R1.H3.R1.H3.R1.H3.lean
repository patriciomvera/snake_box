import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s20755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963856087935844376) (lf 90117) (lf 90117)) (node (lf 64324987412501) (lf 1008922872280514644) (lf 64324987412501) (lf 64324987412501)) (node (lf 794649) (lf 909808495837659156) (lf 794649) (lf 794649)) (lf 8658067577)) (node (node (lf 11745239183) (lf 756690504405811228) (lf 11745239183) (lf 11745239183)) (node (lf 581699) (lf 1004411578487455764) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 115455969345604) (lf 141302345474257) (lf 141302345474257)) (lf 3506497)) (node (node (lf 84626873552489231146975240) (lf 8265105207707556298792) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 59928551710733) (lf 1004423676470984774) (lf 59928551710733) (lf 59928551710733)) (lf 13429788191944845590604) (lf 113262784528408)) (node (node (lf 15302197380) (lf 1117012562409111604) (lf 15302197380) (lf 15302197380)) (node (lf 133605361361107) (lf 9002902895471056437256) (lf 133605361361107) (lf 133605361361107)) (lf 113643749955258445950943288) (lf 7822176171160722800656))) (node (node (node (lf 4630585349) (lf 927837185984806936) (lf 4630585349) (lf 4630585349)) (node (lf 135801968418983) (lf 1135043453861691504) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 108856349327402) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 114358941237384) (lf 819740899189112860) (lf 114358941237384) (lf 114358941237384)) (node (lf 1035945575865442498) (lf 1044957720237375526) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925315) (lf 1044946171472969802) (lf 1925315) (lf 1925315)) (lf 3162451)) (node (node (lf 10478164980977407000588) (lf 954858784151732270) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912858300615) (lf 120953527591004) (lf 114912858300615) (lf 114912858300615)) (lf 7718199347) (lf 1008913531397734458)) (node (node (lf 2751782921) (lf 102262098198586) (lf 2751782921) (lf 2751782921)) (node (lf 51132995624981) (lf 990893079265738764) (lf 51132995624981) (lf 51132995624981)) (lf 8255135803) (lf 9297942718657935556624))) (node (node (node (lf 13355835527) (lf 963870381587218456) (lf 13355835527) (lf 13355835527)) (node (lf 3825639449) (lf 891817738707189768) (lf 3825639449) (lf 3825639449)) (node (lf 53332555702301) (lf 936849882932084792) (lf 53332555702301) (lf 53332555702301)) (lf 3424537)) (node (node (lf 14161436819) (lf 8265105201110486532124) (lf 14161436819) (lf 14161436819)) (node (lf 7047094341) (lf 1004411580500721714) (lf 7047094341) (lf 7047094341)) (lf 16040927463) (lf 3178861)) (node (node (lf 1564833) (lf 8265096203806836424750) (lf 1564833) (lf 1564833)) (node (lf 44535523155985) (lf 6789068426640514777096) (lf 44535523155985) (lf 44535523155985)) (lf 64328208916533) (lf 1135024766928781398)) (node (node (lf 10994736874783047434250) (lf 116555749425228) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134704470319253) (lf 936859778536783884) (lf 134704470319253) (lf 134704470319253)) (lf 139105067245789) (lf 927820693310636048))) (node (node (node (lf 2885787659) (lf 963886874261880856) (lf 2885787659) (lf 2885787659)) (node (lf 1414197357163462682) (lf 12818350092) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1008927827197329564) (lf 909835981346619460) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3309875)) (node (node (lf 116558702747780) (lf 954855485616848936) (lf 116558702747780) (lf 116558702747780)) (node (lf 120410416439435) (lf 114362027737156) (lf 120410416439435) (lf 120410416439435)) (lf 136904835899561) (lf 3219847)) (node (node (lf 2214797329) (lf 1116992771199516724) (lf 2214797329) (lf 2214797329)) (node (lf 123159329751184) (lf 828737102790721544) (lf 123159329751184) (lf 123159329751184)) (lf 2023543) (lf 963849490866044944)) (node (node (lf 925737) (lf 138546787516492) (lf 925737) (lf 925737)) (node (lf 712789) (lf 801722102096216084) (lf 712789) (lf 712789)) (lf 14093889000144529899614) (lf 954842293356625936)))) (node (node (node (node (lf 1106053) (lf 783718697226534936) (lf 1106053) (lf 1106053)) (node (lf 11363716797751741530132) (lf 1135023662652325972) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398278219) (lf 9002956945263654748180) (lf 51133398278219) (lf 51133398278219)) (lf 8658034801)) (node (node (lf 11745222791) (lf 8264898035527627112476) (lf 11745222791) (lf 11745222791)) (node (lf 1663171) (lf 1099000914557960212) (lf 1663171) (lf 1663171)) (node (lf 1153045214564941984) (lf 127550597431364) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227973)) (node (node (lf 10537361555) (lf 8265123222106065813544) (lf 10537361555) (lf 10537361555)) (node (lf 59929625501773) (lf 1099000917913403462) (lf 59929625501773) (lf 59929625501773)) (lf 16040943823) (lf 123158389325848)) (node (node (lf 100617059377319) (lf 138546787516468) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056162730178) (lf 936823496532164616) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 141303956283625) (lf 9150341744470226436112))) (node (node (node (lf 10000343173) (lf 95665028186136) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925142) (lf 122604673400840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 1044943972181000234) (lf 68725987057755) (lf 68725987057755)) (lf 3326211)) (node (node (lf 1204243) (lf 981870486714155036) (lf 1204243) (lf 1204243)) (node (lf 8486466157489704943750) (lf 122607492284458) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 9003056057440805912656) (lf 7852597349) (lf 7852597349)) (lf 3391835)) (node (node (lf 14832345237) (lf 1135002771930906670) (lf 14832345237) (lf 14832345237)) (node (lf 131405666967695) (lf 134155384815724) (lf 131405666967695) (lf 131405666967695)) (lf 16443662515) (lf 117660831105100)) (node (node (lf 12416524455) (lf 9150566947541339553850) (lf 12416524455) (lf 12416524455)) (node (lf 6241820741) (lf 108856349327372) (lf 6241820741) (lf 6241820741)) (lf 16846315739) (lf 927820693310439440))) (node (node (node (lf 7305658333200028598407) (lf 102259682131992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8120639529) (lf 1004417075240370184) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 101162318069816) (lf 68725718556701) (lf 68725718556701)) (lf 3490077)) (node (node (lf 46731190542357) (lf 9298140883638609985564) (lf 46731190542357) (lf 46731190542357)) (node (lf 7046995977) (lf 1099000916571226162) (lf 7046995977) (lf 7046995977)) (lf 16040911047) (lf 3285391)) (node (node (lf 1564827) (lf 8265105211006091182126) (lf 1564827) (lf 1564827)) (node (lf 62127843434513) (lf 8117233999950018412552) (lf 62127843434513) (lf 62127843434513)) (lf 136905641320661) (lf 1135030264486920288)) (node (node (lf 3154468879) (lf 1008923970718318668) (lf 3154468879) (lf 3154468879)) (node (lf 134154714497172) (lf 111057922768908) (lf 134154714497172) (lf 134154714497172)) (lf 17249050869) (lf 1008885487811264528))) (node (node (node (lf 13624270987) (lf 1135023662652096536) (lf 13624270987) (lf 13624270987)) (node (lf 138001260109979) (lf 127556167467020) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232471708) (lf 1098987168514752580) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3359031)) (node (node (lf 5838921751) (lf 8264979106917989695528) (lf 5838921751) (lf 5838921751)) (node (lf 981897982089117834) (lf 120952655151172) (lf 981897982089117834) (lf 981897982089117834)) (lf 136355080093864) (lf 3506557)) (node (node (lf 6509830161) (lf 117653516156980) (lf 6509830161) (lf 6509830161)) (node (lf 15034097808) (lf 8560117987306438590472) (lf 15034097808) (lf 15034097808)) (lf 16712130791) (lf 1116971880478343184)) (node (node (lf 32439284441139) (lf 963883577471844430) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120967255) (lf 7748461254658811691028) (lf 8120967255) (lf 8120967255)) (lf 2105567) (lf 9150548910053085855760)))) (node (node (node (node (lf 1138823) (lf 954855485616750616) (lf 1138823) (lf 1138823)) (node (lf 11437233557518980268054) (lf 9150593984532266614870) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 138003542139091) (lf 1098959680724369428) (lf 138003542139091) (lf 138003542139091)) (lf 1056881)) (node (node (lf 1140973581) (lf 783712102170083356) (lf 1140973581) (lf 1140973581)) (node (lf 1630279) (lf 860288695038050342) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 8117504250012521594950) (lf 1892581) (lf 1892581)) (lf 3342663)) (node (node (lf 12550627475) (lf 9150593959243499175976) (lf 12550627475) (lf 12550627475)) (node (lf 51132458639373) (lf 122609103372362) (lf 51132458639373) (lf 51132458639373)) (lf 16040714415) (lf 963877533110681628)) (node (node (lf 127005875314855) (lf 963870381587398710) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206034056095482002) (lf 81368424022028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153058410315284712) (lf 6862972500923845558288))) (node (node (node (lf 2617319431) (lf 5100699672) (lf 2617319431) (lf 2617319431)) (node (lf 3825655861) (lf 1004393985495842824) (lf 3825655861) (lf 3825655861)) (node (lf 51133398294557) (lf 909824986230325298) (lf 51133398294557) (lf 51133398294557)) (lf 3260685)) (node (node (lf 10134659219) (lf 1134992876326453276) (lf 10134659219) (lf 10134659219)) (node (lf 4765294601) (lf 14965833770) (lf 4765294601) (lf 4765294601)) (node (lf 7852564549) (lf 1099005860212736104) (lf 7852564549) (lf 7852564549)) (lf 3375457)) (node (node (lf 778273) (lf 954858784151928878) (lf 778273) (lf 778273)) (node (lf 8191291231262545068174) (lf 74771354189832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315699) (lf 1117005970372755534)) (node (node (lf 128105521160359) (lf 981897974504865868) (lf 128105521160359) (lf 128105521160359)) (node (lf 5704818709) (lf 120952453627916) (lf 5704818709) (lf 5704818709)) (lf 16846119099) (lf 1008885487811067920))) (node (node (node (lf 2751668233) (lf 117653516156952) (lf 2751668233) (lf 2751668233)) (node (lf 136351858475176) (lf 74774039224328) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 9002902921859335503928) (lf 123709890977949) (lf 123709890977949)) (lf 3490079)) (node (node (lf 83418980840614172431630340) (lf 783718697629237288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 860169) (lf 105015709368376) (lf 860169) (lf 860169)) (lf 15503777959) (lf 3178869)) (node (node (lf 1826967) (lf 1008901981559586862) (lf 1826967) (lf 1826967)) (node (lf 62128917192781) (lf 747672309497905160) (lf 62128917192781) (lf 62128917192781)) (lf 136905641205973) (lf 756683904919994384)) (node (node (lf 130854635823246) (lf 1008926169741606988) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839151175) (lf 114356457701388) (lf 5839151175) (lf 5839151175)) (lf 1056891) (lf 7822347307946563190800))) (node (node (node (lf 9887580933094851559428) (lf 1117012562409111576) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16980074653) (lf 134155384815628) (lf 16980074653) (lf 16980074653)) (node (lf 778327) (lf 1044946171204288580) (lf 778327) (lf 778327)) (lf 3359035)) (node (node (lf 14429642887) (lf 92366493548584) (lf 14429642887) (lf 14429642887)) (node (lf 44535388921925) (lf 127558314950724) (lf 44535388921925) (lf 44535388921925)) (lf 7315742763) (lf 107212047581200)) (node (node (lf 15100813457) (lf 1008919572671742004) (lf 15100813457) (lf 15100813457)) (node (lf 63228026216531) (lf 909801896486141960) (lf 63228026216531) (lf 63228026216531)) (lf 16577880247) (lf 702640710196887568)) (node (node (lf 133603213631667) (lf 1008919573745631310) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885273) (lf 909808493555908628) (lf 8120885273) (lf 8120885273)) (lf 2056415) (lf 1008885488885170192)))) (node (node (node (node (lf 1597579) (lf 1116985074618007576) (lf 1597579) (lf 1597579)) (node (lf 101717107957927) (lf 1008926170815397978) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 1044926380263669798) (lf 138003542139035) (lf 138003542139035)) (lf 17249018081)) (node (node (lf 5435957257) (lf 85767007666204) (lf 5435957257) (lf 5435957257)) (node (lf 127008023109831) (lf 1004411579695415334) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 1098987168515063878) (lf 1925351) (lf 1925351)) (lf 3490125)) (node (node (lf 1286173) (lf 9298275998224501112872) (lf 1286173) (lf 1286173)) (node (lf 100344827939109294114897932) (lf 1004423677276291154) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7584161873) (lf 123158389325876)) (node (node (lf 1035927981128999046) (lf 1116992771199696950) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7852433491) (lf 1044926379994693644) (lf 7852433491) (lf 7852433491)) (lf 1153058410315186360) (lf 8043564121643404345360))) (node (node (node (lf 10134560903) (lf 7516618776) (lf 10134560903) (lf 10134560903)) (node (lf 3825655833) (lf 1004403881100640264) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767885) (lf 1044932977064706098) (lf 53332555767885) (lf 53332555767885)) (lf 3227925)) (node (node (lf 12013723795) (lf 954848890426392604) (lf 12013723795) (lf 12013723795)) (node (lf 860231) (lf 14966161450) (lf 860231) (lf 860231)) (lf 1892455) (lf 3539297)) (node (node (lf 10551960966120767406094) (lf 1116988373153185838) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1712209) (lf 990866690986311688) (lf 1712209) (lf 1712209)) (lf 68727597867093) (lf 1117009268907638868)) (node (node (lf 15637749897) (lf 1135020364117164108) (lf 15637749897) (lf 15637749897)) (node (lf 64327672045589) (lf 909835981346619404) (lf 64327672045589) (lf 64327672045589)) (lf 14020102025499227619436) (lf 819734302119346192))) (node (node (node (lf 79174032212100) (lf 136347495530520) (lf 79174032212100) (lf 79174032212100)) (node (lf 1531963) (lf 105015306240012) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 8560226100085774745656) (lf 123709890928797) (lf 123709890928797)) (lf 3309867)) (node (node (lf 85771907383428) (lf 8264925063722461151272) (lf 85771907383428) (lf 85771907383428)) (node (lf 99740291179273090748661770) (lf 122608834625604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584161833) (lf 3424633)) (node (node (lf 2214830105) (lf 100060658843700) (lf 2214830105) (lf 2214830105)) (node (lf 6510223377) (lf 74771354435592) (lf 6510223377) (lf 6510223377)) (lf 1135043461982863572) (lf 837748699420622864)) (node (node (lf 385041) (lf 123152819290188) (lf 385041) (lf 385041)) (node (lf 1108007568553951382) (lf 127550597431308) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1007735) (lf 9150512881256066826256))) (node (node (node (lf 5301739535) (lf 136347495825432) (lf 5301739535) (lf 5301739535)) (node (lf 1564855) (lf 801722103908155412) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 1044949469739221060) (lf 1827031) (lf 1827031)) (lf 3375425)) (node (node (lf 31337759285257) (lf 8265096200508301541416) (lf 31337759285257) (lf 31337759285257)) (node (lf 59928551710789) (lf 134148203995204) (lf 59928551710789) (lf 59928551710789)) (lf 137454927306954) (lf 13086654488)) (node (node (lf 417827) (lf 1117009263874179124) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 1098953083654275080) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9150697582724241866934) (lf 702640714223419408)) (node (node (lf 133053122240658) (lf 963886876006727764) (lf 133053122240658) (lf 133053122240658)) (node (lf 991317) (lf 1044916484390289428) (lf 991317) (lf 991317)) (lf 1958111) (lf 783712100156669976))))) (node (node (node (node (node (lf 286725) (lf 1008892084880637976) (lf 286725) (lf 286725)) (node (lf 64325255864341) (lf 9150593983432754987092) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967193) (lf 936830093601931284) (lf 8120967193) (lf 8120967193)) (lf 8658067569)) (node (node (lf 13892722831) (lf 7822176177757792567324) (lf 13892722831) (lf 13892722831)) (node (lf 614467) (lf 1004413777510744084) (lf 614467) (lf 614467)) (node (lf 123709890896033) (lf 1098993765584617540) (lf 123709890896033) (lf 123709890896033)) (lf 3522881)) (node (node (lf 3959660571) (lf 963862686750916648) (lf 3959660571) (lf 3959660571)) (node (lf 51132727140421) (lf 1044943978019749958) (lf 51132727140421) (lf 51132727140421)) (lf 1957999) (lf 116561319460888)) (node (node (lf 1368103) (lf 123152819290164) (lf 1368103) (lf 1368103)) (node (lf 133604958691475) (lf 7674755336560062316552) (lf 133604958691475) (lf 133604958691475)) (lf 136905775554793) (lf 8043537100045640073232))) (node (node (node (lf 1409392645) (lf 954858784151683096) (lf 1409392645) (lf 1409392645)) (node (lf 135801968320663) (lf 105014501302310) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 114354578554922) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 114359947894926) (lf 837755297698627612) (lf 114359947894926) (lf 114359947894926)) (node (lf 963883583311200390) (lf 105014501408806) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990851) (lf 1098989367538319434) (lf 1990851) (lf 1990851)) (lf 3277139)) (node (node (lf 10478164982626875768844) (lf 1008901980485484590) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 131405666967755) (lf 122610311331932) (lf 131405666967755) (lf 131405666967755)) (lf 16577896691) (lf 1116999922454822970)) (node (node (lf 7046766631) (lf 1116994970222952506) (lf 7046766631) (lf 7046766631)) (node (lf 64327135158341) (lf 1044936275599491084) (lf 64327135158341) (lf 64327135158341)) (lf 16980599027) (lf 819734300642934800))) (node (node (node (lf 11208417415) (lf 1008906378532012056) (lf 11208417415) (lf 11208417415)) (node (lf 8120639541) (lf 1004411577682149384) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 945857082321043512) (lf 68725987057693) (lf 68725987057693)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 963856089681149980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5436383241) (lf 1004413779524010034) (lf 5436383241) (lf 5436383241)) (lf 16577798375) (lf 3244397)) (node (node (lf 1826977) (lf 954858786031042606) (lf 1826977) (lf 1826977)) (node (lf 6510223439) (lf 666607516205088776) (lf 6510223439) (lf 6510223439)) (lf 112434676557187077582389332) (lf 1008926176385433690)) (node (node (lf 10994736881380117200906) (lf 1117009263874179148) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206549) (lf 945866977925742604) (lf 134705007206549) (lf 134705007206549)) (lf 16980599029) (lf 954842291477512208))) (node (node (node (lf 5033271307) (lf 1008922871206674456) (lf 5033271307) (lf 5033271307)) (node (lf 1414197357163397146) (lf 6375899148) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 9298167940976811344028) (lf 936857579513495620) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3375413)) (node (node (lf 1237015) (lf 1008898681950601256) (lf 1237015) (lf 1237015)) (node (lf 129206509461643) (lf 114355585286212) (lf 129206509461643) (lf 129206509461643)) (lf 136355080093924) (lf 3375485)) (node (node (lf 270361) (lf 102259682132020) (lf 270361) (lf 270361)) (node (lf 14027440272) (lf 7305739390291907379208) (lf 14027440272) (lf 14027440272)) (lf 8121147447) (lf 981863889643962384)) (node (node (lf 925713) (lf 1135043453861691468) (lf 925713) (lf 925713)) (node (lf 8120885333) (lf 828743699860488212) (lf 8120885333) (lf 8120885333)) (lf 2105595) (lf 9150539902853831098384)))) (node (node (node (node (lf 1138821) (lf 92362466721816) (lf 1138821) (lf 1138821)) (node (lf 1387172460663054356) (lf 8265123247394833252438) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 104576584825608357357961242) (lf 8560280123490093989908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034785)) (node (node (lf 13892706439) (lf 756690506821730332) (lf 13892706439) (lf 13892706439)) (node (lf 1728707) (lf 105014500868134) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005126304) (lf 1099005860212703300) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342661)) (node (node (lf 10537361547) (lf 981877085260431400) (lf 10537361547) (lf 10537361547)) (node (lf 51132727140365) (lf 1004418179181199434) (lf 51132727140365) (lf 51132727140365)) (lf 16040943791) (lf 13087146008)) (node (node (lf 96218610196615) (lf 1135043453861691444) (lf 96218610196615) (lf 96218610196615)) (node (lf 8043744303020015894674) (lf 1044909887589253128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141303956283577) (lf 9297915697060171284496))) (node (node (node (lf 1122437) (lf 1116988373152940056) (lf 1122437) (lf 1122437)) (node (lf 9076653869361651826838) (lf 666607518017028104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 828760192534904882) (lf 53332555816989) (lf 53332555816989)) (lf 3293449)) (node (node (lf 3422724115) (lf 1008892084881031196) (lf 3422724115) (lf 3422724115)) (node (lf 5436399685) (lf 105015708942378) (lf 5436399685) (lf 5436399685)) (node (lf 7047258181) (lf 1098992666073202768) (lf 7047258181) (lf 7047258181)) (lf 3473755)) (node (node (lf 990879889489084564) (lf 819750797209681966) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717255) (lf 666607512983797768) (lf 131405532717255) (lf 131405532717255)) (lf 16577880275) (lf 123158389325900)) (node (node (lf 11342766217) (lf 1008908578629353530) (lf 11342766217) (lf 11342766217)) (node (lf 7852499029) (lf 111055641018380) (lf 7852499029) (lf 7852499029)) (lf 16846315707) (lf 954842291477315600))) (node (node (node (lf 1122313) (lf 102262098051096) (lf 1122313) (lf 1122313)) (node (lf 8120639513) (lf 1004423672310235144) (lf 8120639513) (lf 8120639513)) (node (lf 68725718491165) (lf 1098979471933341752) (lf 68725718491165) (lf 68725718491165)) (lf 3522845)) (node (node (lf 46732801155093) (lf 1008892085954936860) (lf 46732801155093) (lf 46732801155093)) (node (lf 860241) (lf 1004411580903374904) (lf 860241) (lf 860241)) (lf 16040911015) (lf 3408241)) (node (node (lf 1826971) (lf 963865985285799982) (lf 1826971) (lf 1826971)) (node (lf 6510223437) (lf 8559955857719852957704) (lf 6510223437) (lf 6510223437)) (lf 139104664576213) (lf 136347495825443)) (node (node (lf 131403384938639) (lf 117655261069388) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 1098989367538040844) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249050845) (lf 79172354015248))) (node (node (node (lf 13624369291) (lf 1008923970718318616) (lf 13624369291) (lf 13624369291)) (node (lf 1126004372998078618) (lf 127550328922124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 936859778536783940) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 12282159251) (lf 954855485617045544) (lf 12282159251) (lf 12282159251)) (node (lf 1053955576127045770) (lf 122610311200836) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 136355080077480) (lf 3539325)) (node (node (lf 794657) (lf 7516815412) (lf 794657) (lf 794657)) (node (lf 1728595) (lf 828737105475076104) (lf 1728595) (lf 1728595)) (lf 16712130775) (lf 1134986279256260624)) (node (node (lf 30240126951443) (lf 9150548944137946316878) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510272537) (lf 8560117993903508357140) (lf 6510272537) (lf 6510272537)) (lf 2105535) (lf 9298122862643030704144)))) (node (node (node (node (lf 1204359) (lf 963862685005709336) (lf 1204359) (lf 1204359)) (node (lf 11437512781245968695334) (lf 1117010363386036310) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733439131) (lf 801731997700866086) (lf 121510733439131) (lf 121510733439131)) (lf 1056865)) (node (node (lf 1140973577) (lf 7822203199355556839452) (lf 1140973577) (lf 1140973577)) (node (lf 5839118407) (lf 1004403883113906214) (lf 5839118407) (lf 5839118407)) (node (lf 1925349) (lf 8560226107782356140102) (lf 1925349) (lf 1925349)) (lf 3162443)) (node (node (lf 14698111123) (lf 9298167911833444024360) (lf 14698111123) (lf 14698111123)) (node (lf 59928551661581) (lf 1099000918181838922) (lf 59928551661581) (lf 59928551661581)) (lf 1076488969238724782) (lf 1008913529384468508)) (node (node (lf 819750800968704134) (lf 981884780365316150) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1744981) (lf 909808493555515404) (lf 1744981) (lf 1744981)) (lf 9445854497302812360888) (lf 783705505100316688))) (node (node (node (lf 4764803079) (lf 116553870114840) (lf 4764803079) (lf 4764803079)) (node (lf 31339772813337) (lf 122604673646600) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 936846584397201458) (lf 68725718605901) (lf 68725718605901)) (lf 3293453)) (node (node (lf 10403094675) (lf 7896161312436369653788) (lf 10403094675) (lf 10403094675)) (node (lf 663623) (lf 122609103093802) (lf 663623) (lf 663623)) (lf 16443580645) (lf 3408225)) (node (node (lf 221207) (lf 981880382318805038) (lf 221207) (lf 221207)) (node (lf 8781650092566125297806) (lf 891787497707765768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16309182643) (lf 963886881576763476)) (node (node (lf 128104447402121) (lf 1008919572671742028) (lf 128104447402121) (lf 128104447402121)) (node (lf 7852433429) (lf 127550328700940) (lf 7852433429) (lf 7852433429)) (lf 9298289549712696230074) (lf 79172353818640))) (node (node (node (lf 79790579942186610048679940) (lf 119852807847960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16644513974) (lf 1099000913752653832) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766869) (lf 8117477220718175928376) (lf 139103053766869) (lf 139103053766869)) (lf 3211559)) (node (node (lf 83418980840616371454885892) (lf 783718699239850024) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1663051) (lf 122607895412792) (lf 1663051) (lf 1663051)) (lf 9076870068535266164902) (lf 3228021)) (node (node (lf 1564815) (lf 9150593962542034059310) (lf 1564815) (lf 1564815)) (node (lf 53331750395921) (lf 8560036922513145774088) (lf 53331750395921) (lf 53331750395921)) (lf 139104664461525) (lf 783705503086870544)) (node (node (lf 1071961176664227982) (lf 119854284357708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 1098992666072973324) (lf 135804116164807) (lf 135804116164807)) (lf 1056887) (lf 7896134284241535614992))) (node (node (node (lf 9887797105876965343236) (lf 123152819290136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 2072733) (lf 860278798225293332) (lf 2072733) (lf 2072733)) (node (lf 778319) (lf 111057922768964) (lf 778319) (lf 778319)) (lf 3391803)) (node (node (lf 14429905047) (lf 1116985074618302504) (lf 14429905047) (lf 14429905047)) (node (lf 59928820162635) (lf 12818677828) (lf 59928820162635) (lf 59928820162635)) (lf 7181262891) (lf 954870333050617872)) (node (node (lf 123156108116112) (lf 1117005965339246644) (lf 123156108116112) (lf 123156108116112)) (node (lf 50033618214931) (lf 936823494653018120) (lf 50033618214931) (lf 50033618214931)) (lf 16577781975) (lf 702640711807500304)) (node (node (lf 133603213598867) (lf 1117005965339525198) (lf 133603213598867) (lf 133603213598867)) (node (lf 794709) (lf 936830091722784788) (lf 794709) (lf 794709)) (lf 2023663) (lf 1116971880479064080)))) (node (node (node (node (lf 1597587) (lf 1134999473395925016) (lf 1597587) (lf 1597587)) (node (lf 135802102669491) (lf 9150593986731289870426) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 9003056034351061729318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304157634784)) (node (node (lf 114908697059465) (lf 1008892084880834588) (lf 114908697059465) (lf 114908697059465)) (node (lf 118211393151111) (lf 1004413778718703654) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 936859780415881290) (lf 1990887) (lf 1990887)) (lf 3359055)) (node (node (lf 10477894764999764770828) (lf 819750793317351470) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1695823) (lf 115455969452114) (lf 1695823) (lf 1695823)) (lf 111225898279995991999184976) (lf 1008913531129298998)) (node (node (lf 1035927981531652230) (lf 1135007169977614390) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5704933397) (lf 101159633616908) (lf 5704933397) (lf 5704933397)) (lf 1153058410180968632) (lf 8264925050528321617936))) (node (node (node (lf 11208302727) (lf 136347495333912) (lf 11208302727) (lf 11208302727)) (node (lf 8120639543) (lf 105012487815176) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 1098976173398458418) (lf 68725987057749) (lf 68725987057749)) (lf 3277077)) (node (node (lf 14161207443) (lf 9150539909450900865052) (lf 14161207443) (lf 14161207443)) (node (lf 581641) (lf 134155384815658) (lf 581641) (lf 581641)) (lf 7047274567) (lf 3162467)) (node (node (lf 1319067) (lf 7822347324439237607470) (lf 1319067) (lf 1319067)) (node (lf 5436465229) (lf 1044909887320064008) (lf 5436465229) (lf 5436465229)) (lf 68727597867061) (lf 981902379597906006)) (node (node (lf 128105521160329) (lf 963886874261880908) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135043605) (lf 1044943972181000204) (lf 64327135043605) (lf 64327135043605)) (lf 14020102025499227619420) (lf 819734304535265296))) (node (node (node (lf 92368171745412) (lf 138546787221528) (lf 92368171745412) (lf 92368171745412)) (node (lf 32439015923739) (lf 122607492284428) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218653) (lf 936849884811231288) (lf 139103322218653) (lf 139103322218653)) (lf 3326251)) (node (node (lf 954848892909928580) (lf 783718701655769128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99740291233316286277107722) (lf 111063492804676) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8121032745) (lf 3449251)) (node (node (lf 2214830097) (lf 954863182198259764) (lf 2214830097) (lf 2214830097)) (node (lf 7583965201) (lf 891787497708011528) (lf 7583965201) (lf 7583965201)) (lf 1117027414004498644) (lf 79169937670160)) (node (node (lf 925743) (lf 1117015860944044108) (lf 925743) (lf 925743)) (node (lf 1108007568553853078) (lf 134148204101644) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1007727) (lf 9298086833846011674640))) (node (node (node (lf 5301985295) (lf 138546787516440) (lf 5301985295) (lf 5301985295)) (node (lf 1564847) (lf 860288693830090772) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 114356457701444) (lf 1827023) (lf 1827023)) (lf 3408193)) (node (node (lf 1677893641) (lf 954855487496159272) (lf 1677893641) (lf 1677893641)) (node (lf 42336231399437) (lf 134155384815684) (lf 42336231399437) (lf 42336231399437)) (lf 68727060930637) (lf 107214597963800)) (node (node (lf 1384581) (lf 1008923970718318644) (lf 1384581) (lf 1384581)) (node (lf 120410953392339) (lf 7674737322161552801800) (lf 120410953392339) (lf 120410953392339)) (lf 2039929) (lf 6420223621556246741008)) (node (node (lf 133053390676114) (lf 9150548947436481200212) (lf 133053390676114) (lf 133053390676114)) (node (lf 696345) (lf 81371108769812) (lf 696345) (lf 696345)) (lf 1958079) (lf 85765396856856))))) (node (node (node (node (node (lf 548869) (lf 85769423388696) (lf 548869) (lf 548869)) (node (lf 1387139475112869908) (lf 9298167936022699835476) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 991257) (lf 8117513229723985657876) (lf 991257) (lf 991257)) (lf 8658067553)) (node (node (lf 11745222795) (lf 7895963154052764991516) (lf 11745222795) (lf 11745222795)) (node (lf 680003) (lf 1004423673115541524) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 120953527566404) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567)) (node (node (lf 6107144219) (lf 9150548923247225389096) (lf 6107144219) (lf 6107144219)) (node (lf 59928820162629) (lf 1044957722384859206) (lf 59928820162629) (lf 59928820162629)) (lf 7584211023) (lf 117660831105048)) (node (node (lf 88859811120685952419553314) (lf 1117015860944044084) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133605361377491) (lf 909801898767892488) (lf 133605361377491) (lf 133605361377491)) (lf 136905775554745) (lf 8264898028930557345808))) (node (node (node (lf 4630618117) (lf 963865983540641816) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 105012487356424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 127550328700970) (lf 53332555817045) (lf 53332555817045)) (lf 3293443)) (node (node (lf 936836693155233928) (lf 954848888547278876) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1035941177349128326) (lf 1098983323579875366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1089999768121016514) (lf 990906274479308880) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3342675)) (node (node (lf 10537361557) (lf 95665028235310) (lf 10537361557) (lf 10537361557)) (node (lf 114912858300559) (lf 127556167499880) (lf 114912858300559) (lf 114912858300559)) (lf 16846332147) (lf 116553870311459)) (node (node (lf 3825541129) (lf 1135009369000869946) (lf 3825541129) (lf 3825541129)) (node (lf 46734814781461) (lf 101162317971468) (lf 46734814781461) (lf 46734814781461)) (lf 16980599019) (lf 837748699420852240))) (node (node (node (lf 13355901063) (lf 100063074762776) (lf 13355901063) (lf 13355901063)) (node (lf 66524279119897) (lf 1004413776705437704) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556749) (lf 990893079265837112) (lf 68725718556749) (lf 68725718556749)) (lf 3391773)) (node (node (lf 1220629) (lf 8265123215508996046876) (lf 1220629) (lf 1220629)) (node (lf 860229) (lf 105015306715186) (lf 860229) (lf 860229)) (lf 15638257863) (lf 3309933)) (node (node (lf 1269911) (lf 9150539919346505515054) (lf 1269911) (lf 1269911)) (node (lf 7583965263) (lf 7305577260705321746440) (lf 7583965263) (lf 7583965263)) (lf 112434528969722038816768052) (lf 1117012567442522202)) (node (node (lf 1433647) (lf 1135023662652096588) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 990902974870536204) (lf 134155184283858) (lf 134155184283858)) (lf 16980599005) (lf 963849490866470928))) (node (node (node (lf 2885804043) (lf 116555749425176) (lf 2885804043) (lf 2885804043)) (node (lf 12550824091) (lf 14965833740) (lf 12550824091) (lf 12550824091)) (node (lf 1135030266232520860) (lf 1044943972181000260) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3391797)) (node (node (lf 3691192343) (lf 92366493351976) (lf 3691192343) (lf 3691192343)) (node (lf 129207314768011) (lf 115455096930372) (lf 129207314768011) (lf 129207314768011)) (lf 1117020816129425576) (lf 3391869)) (node (node (lf 6509830169) (lf 1116994970222805044) (lf 6509830169) (lf 6509830169)) (node (lf 123159329751184) (lf 7674674271766769500168) (lf 123159329751184) (lf 123159329751184)) (lf 7986667575) (lf 1008885487810838544)) (node (node (lf 1369155862459121680) (lf 8265096221399022469198) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 5839167513) (lf 7453313349478921994260) (lf 5839167513) (lf 5839167513)) (lf 2105591) (lf 8265105194513416765456)))) (node (node (node (node (lf 1204357) (lf 819747494782369816) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 9150566962934502342742) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 9003001981259928535060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056889)) (node (node (lf 13892968591) (lf 9297915703657241051164) (lf 13892968591) (lf 13892968591)) (node (lf 5704884293) (lf 860285396503117862) (lf 5704884293) (lf 5704884293)) (node (lf 1153045214564843680) (lf 134148204101700) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260743)) (node (node (lf 12550643867) (lf 9298140890235679752232) (lf 12550643867) (lf 12550643867)) (node (lf 59928820162573) (lf 1004423676739420234) (lf 59928820162573) (lf 59928820162573)) (lf 16040911055) (lf 136352529055768)) (node (node (lf 127005338443943) (lf 837769591349788726) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929188018558074372242) (lf 9003056017858387312648) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641238713) (lf 783705503489703952))) (node (node (node (lf 1220741) (lf 1135002771930857496) (lf 1220741) (lf 1220741)) (node (lf 9076653868811560468630) (lf 1004384089891045384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 9002839868166017318962) (lf 51133398294605) (lf 51133398294605)) (lf 3178765)) (node (node (lf 5570207763) (lf 85769423781916) (lf 5570207763) (lf 5570207763)) (node (lf 581701) (lf 122607894986794) (lf 581701) (lf 581701)) (node (lf 7852630117) (lf 9003002015344788996178) (lf 7852630117) (lf 7852630117)) (lf 3490139)) (node (node (lf 270363) (lf 7822257252446690033710) (lf 270363) (lf 270363)) (node (lf 113813078204559) (lf 747672307484426248) (lf 113813078204559) (lf 113813078204559)) (lf 16577880243) (lf 136352529055820)) (node (node (lf 15637749927) (lf 954876376337989708) (lf 15637749927) (lf 15637749927)) (node (lf 6241820693) (lf 114354578554892) (lf 6241820693) (lf 6241820693)) (lf 16846250203) (lf 963849490866274320))) (node (node (node (lf 1677860873) (lf 113254932774936) (lf 1677860873) (lf 1677860873)) (node (lf 136901614297257) (lf 1044940126038065160) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890978005) (lf 8560181064089500958776) (lf 123709890978005) (lf 123709890978005)) (lf 3359007)) (node (node (lf 46732801187861) (lf 9150593952646429409308) (lf 46732801187861) (lf 46732801187861)) (node (lf 663561) (lf 1004418177973239864) (lf 663561) (lf 663561)) (lf 16577781959) (lf 3457393)) (node (node (lf 1237135) (lf 9150548926545760272430) (lf 1237135) (lf 1237135)) (node (lf 7583965261) (lf 9002677715489687502856) (lf 7583965261) (lf 7583965261)) (lf 139104933028069) (lf 1135043458626453624)) (node (node (lf 104465350049934) (lf 1117010363385823308) (lf 104465350049934) (lf 104465350049934)) (node (lf 134155184283796) (lf 990906273405468684) (lf 134155184283796) (lf 134155184283796)) (lf 16980549853) (lf 1116971880478769168))) (node (node (node (lf 111061010333835) (lf 117655261069336) (lf 111061010333835) (lf 111061010333835)) (node (lf 1532061) (lf 127558314950668) (lf 1532061) (lf 1532061)) (node (lf 794719) (lf 945866977925742660) (lf 794719) (lf 794719)) (lf 3424567)) (node (node (lf 14429642899) (lf 981877083783921704) (lf 14429642899) (lf 14429642899)) (node (lf 1053962173196812426) (lf 127556167467076) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1925227) (lf 3383707)) (node (node (lf 10805813393) (lf 136347495530548) (lf 10805813393) (lf 10805813393)) (node (lf 50033618231379) (lf 9002839845076273135624) (lf 50033618231379) (lf 50033618231379)) (lf 16712130743) (lf 6198808649475800924176)) (node (node (lf 92487031301390908245950482) (lf 9298122896727891165262) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 991319) (lf 828743702544842772) (lf 991319) (lf 991319)) (lf 2056439) (lf 8265123208911926280208)))) (node (node (node (node (lf 1597575) (lf 1008898681950502936) (lf 1597575) (lf 1597575)) (node (lf 11437512781245968695318) (lf 1135024762163953750) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003542139083) (lf 936839987327434790) (lf 138003542139083) (lf 138003542139083)) (lf 17249050873)) (node (node (lf 1140957193) (lf 783712104586002460) (lf 1140957193) (lf 1140957193)) (node (lf 47834057990151) (lf 105014501081126) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990885) (lf 9002947965552190685254) (lf 1990885) (lf 1990885)) (lf 3260747)) (node (node (lf 12550627467) (lf 1116985074618597416) (lf 12550627467) (lf 12550627467)) (node (lf 59929625468941) (lf 1044949469739343952) (lf 59929625468941) (lf 59929625468941)) (lf 7584194665) (lf 1116999920441557020)) (node (node (lf 1035927981531660455) (lf 1008906378532192310) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6241820755) (lf 936830091722391564) (lf 6241820755) (lf 6241820755)) (lf 1153058410315284664) (lf 7822203192758487072784))) (node (node (node (lf 4765048839) (lf 117653515960344) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136309) (lf 1004400582565707784) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 945853783786160178) (lf 51133398229021) (lf 51133398229021)) (lf 3326221)) (node (node (lf 12013707411) (lf 8043735265026314502172) (lf 12013707411) (lf 12013707411)) (node (lf 7047094343) (lf 122610311200810) (lf 7047094343) (lf 7047094343)) (lf 1908965) (lf 3490145)) (node (node (lf 221199) (lf 1008901980485681198) (lf 221199) (lf 221199)) (node (lf 8781650092566125265038) (lf 909801896485683208) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9224480056519836713138) (lf 1008922877850550356)) (node (node (lf 12416524425) (lf 113257214492748) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045637) (lf 7248314380) (lf 64327672045637) (lf 64327672045637)) (lf 2072701) (lf 1116971880478572560))) (node (node (node (lf 92918464454791) (lf 123151745384472) (lf 92918464454791) (lf 92918464454791)) (node (lf 136351858475176) (lf 122605478772748) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 909828287046959160) (lf 121510733455517) (lf 121510733455517)) (lf 3162411)) (node (node (lf 117108525670547) (lf 7822203205952626606120) (lf 117108525670547) (lf 117108525670547)) (node (lf 50033081294923) (lf 108864469516356) (lf 50033081294923) (lf 50033081294923)) (lf 1908841) (lf 3252619)) (node (node (lf 1826959) (lf 1116988373153480750) (lf 1826959) (lf 1826959)) (node (lf 62127843418129) (lf 747672312182259720) (lf 62127843418129) (lf 62127843418129)) (lf 9298276040563618513108) (lf 79168327057424)) (node (node (lf 385065) (lf 1117012562409111628) (lf 385065) (lf 385065)) (node (lf 1108007568553951430) (lf 115455969345548) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056879) (lf 8265069165716397735952))) (node (node (node (lf 9887797112474035109892) (lf 1117015860944044056) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16912957596) (lf 1004393986301149204) (lf 16912957596) (lf 16912957596)) (node (lf 1843423) (lf 1098989367538040900) (lf 1843423) (lf 1843423)) (lf 3506491)) (node (node (lf 963870385950048390) (lf 1134999473396219944) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535388921869) (lf 7248535620) (lf 44535388921869) (lf 44535388921869)) (lf 16040943819) (lf 107212852920344)) (node (node (lf 319523) (lf 1008922871206674484) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 1044909887320522760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577781943) (lf 7822122127965194256400)) (node (node (lf 102266796662930) (lf 1135020364117442638) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120967253) (lf 945837291111743508) (lf 8120967253) (lf 8120967253)) (lf 2023647) (lf 1134986279256981520)))) (node (node (node (node (lf 873778601320824964) (lf 95661001654296) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 101717107859607) (lf 1117012562409291866) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 828760191729549354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162371)) (node (node (lf 114909770817673) (lf 85769423585308) (lf 114909770817673) (lf 114909770817673)) (node (lf 127007486173319) (lf 990896932522786854) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892547) (lf 945866979670638666) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 10478164982626875818004) (lf 837765192095268910) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 100949364644900102929465358) (lf 122609640243282) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679251) (lf 1116999922186387510)) (node (node (lf 1384489) (lf 954863184077553718) (lf 1384489) (lf 1384489)) (node (lf 51132995625029) (lf 909828284765110284) (lf 51132995625029) (lf 51132995625029)) (lf 8389615707) (lf 783705507516235792))) (node (node (node (lf 13355786375) (lf 100060658843672) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136281) (lf 74773166587912) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 891813885987291192) (lf 53332555767837) (lf 53332555767837)) (lf 3293461)) (node (node (lf 12013756563) (lf 9298113862040845713436) (lf 12013756563) (lf 12013756563)) (node (lf 7047012361) (lf 860288695843356722) (lf 7047012361) (lf 7047012361)) (lf 7047274535) (lf 3342691)) (node (node (lf 1319063) (lf 7896161322331974303790) (lf 1319063) (lf 1319063)) (node (lf 53331750412365) (lf 74774038544392) (lf 53331750412365) (lf 53331750412365)) (lf 66528305913909) (lf 1008923977362178134)) (node (node (lf 1044936279962468488) (lf 981901273039798348) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206611) (lf 108858899480588) (lf 134705007206611) (lf 134705007206611)) (lf 14020102025499227553884) (lf 837748700628860944))) (node (node (node (lf 92368641532038) (lf 113257214492696) (lf 92368641532038) (lf 92368641532038)) (node (lf 1414162721943142426) (lf 105015708942348) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 139103053717661) (lf 990893080339775544) (lf 139103053717661) (lf 139103053717661)) (lf 3211569)) (node (node (lf 116558702747794) (lf 9150368779262130241576) (lf 116558702747794) (lf 116558702747794)) (node (lf 99740291233317385788735498) (lf 111057050353732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 108807751488355205487820840) (lf 3473785)) (node (node (lf 270365) (lf 1008906378532012084) (lf 270365) (lf 270365)) (node (lf 123709085573265) (lf 1044909887320309768) (lf 123709085573265) (lf 123709085573265)) (lf 1135041812513980628) (lf 927820693310210064)) (node (node (lf 7583686673) (lf 1135030259721961548) (lf 7583686673) (lf 7583686673)) (node (lf 9076798001593970114710) (lf 8560036929110215540756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007711) (lf 7896161305839299887120))) (node (node (node (lf 9731956875) (lf 6420223628153316507676) (lf 9731956875) (lf 9731956875)) (node (lf 175930450837536) (lf 1004403881905946644) (lf 175930450837536) (lf 175930450837536)) (node (lf 1843297) (lf 1098992666072973380) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 3825410069) (lf 9150539916047970631720) (lf 3825410069) (lf 3825410069)) (node (lf 59929625469003) (lf 1004413780866187334) (lf 59929625469003) (lf 59929625469003)) (lf 13429788193594314408036) (lf 107214866432024)) (node (node (lf 1876137) (lf 117655261069364) (lf 1876137) (lf 1876137)) (node (lf 133605092925651) (lf 8560181037701221892104) (lf 133605092925651) (lf 133605092925651)) (lf 8121131113) (lf 756683905725431824)) (node (node (lf 31339638579221) (lf 8265123246295321624660) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120868889) (lf 1098959680724041748) (lf 8120868889) (lf 8120868889)) (lf 1827007) (lf 85767007469592))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548142616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387172460663054386) (lf 1117009263874408532) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1794139) (lf 945837292856688660) (lf 1794139) (lf 1794139)) (lf 1056893)) (node (node (lf 13892706443) (lf 8043537106642709839900) (lf 13892706443) (lf 13892706443)) (node (lf 1630403) (lf 122605479493652) (lf 1630403) (lf 1630403)) (node (lf 1013431976714698912) (lf 1098999263142838340) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178821)) (node (node (lf 6107389979) (lf 9298122875837170237480) (lf 6107389979) (lf 6107389979)) (node (lf 44535388872717) (lf 108858899685446) (lf 44535388872717) (lf 44535388872717)) (lf 7449731119) (lf 119859854393368)) (node (node (lf 88859811084653856798556166) (lf 136347495825460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361344659) (lf 8560226073697495678984) (lf 133605361344659) (lf 133605361344659)) (lf 136905775456441) (lf 756683909751963664))) (node (node (node (lf 4630683653) (lf 1008901980485435416) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925158) (lf 74773166129160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 7248314410) (lf 53332555817037) (lf 53332555817037)) (lf 3318163)) (node (node (lf 114359947894920) (lf 963856087936237596) (lf 114359947894920) (lf 114359947894920)) (node (lf 1035945575395639430) (lf 1099000915765919782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 1044949470007853136) (lf 7315726437) (lf 7315726437)) (lf 3359067)) (node (node (lf 10805813397) (lf 1116988373152989230) (lf 10805813397) (lf 10805813397)) (node (lf 131405666967751) (lf 127550597431391) (lf 131405666967751) (lf 131405666967751)) (lf 16443662547) (lf 116561319460940)) (node (node (lf 7046766601) (lf 954865383100809274) (lf 7046766601) (lf 7046766601)) (node (lf 64327135158293) (lf 1098979471933243404) (lf 64327135158293) (lf 64327135158293)) (lf 16980599003) (lf 79169937899536))) (node (node (node (lf 13356032135) (lf 1116992771199516696) (lf 13356032135) (lf 13356032135)) (node (lf 3825541145) (lf 936823495659749384) (lf 3825541145) (lf 3825541145)) (node (lf 51132995575837) (lf 1044936275599589432) (lf 51132995575837) (lf 51132995575837)) (lf 3440925)) (node (node (lf 29139004497941) (lf 981870488190664732) (lf 29139004497941) (lf 29139004497941)) (node (lf 565257) (lf 122607492759602) (lf 565257) (lf 565257)) (lf 15638257831) (lf 3342701)) (node (node (lf 1269903) (lf 9298113871936450363438) (lf 1269903) (lf 1269903)) (node (lf 62128917192783) (lf 7674512142180183867400) (lf 62128917192783) (lf 62128917192783)) (lf 139104933028083) (lf 1117015865977405536)) (node (node (lf 3154468903) (lf 981902372551442508) (lf 3154468903) (lf 3154468903)) (node (lf 120960574963860) (lf 1044946171204288524) (lf 120960574963860) (lf 120960574963860)) (lf 141304224719069) (lf 981863889644388368))) (node (node (node (lf 5033517067) (lf 1117009263874179096) (lf 5033517067) (lf 5033517067)) (node (lf 16845856947) (lf 122608834625548) (lf 16845856947) (lf 16845856947)) (node (lf 1135028616763703452) (lf 108858899480644) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3424565)) (node (node (lf 5838675991) (lf 1116985074618105896) (lf 5838675991) (lf 5838675991)) (node (lf 1053962173398212802) (lf 122609640030276) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 128108541542568) (lf 3416479)) (node (node (lf 270353) (lf 116553870311476) (lf 270353) (lf 270353)) (node (lf 123159329751184) (lf 8117396129536604045320) (lf 123159329751184) (lf 123159329751184)) (lf 16712130803) (lf 79172353589264)) (node (node (lf 1466419) (lf 954876378217087054) (lf 1466419) (lf 1466419)) (node (lf 794711) (lf 7674674278363839266836) (lf 794711) (lf 794711)) (lf 2105583) (lf 963849492611383312)))) (node (node (node (node (lf 1597573) (lf 92364077334552) (lf 1597573) (lf 1597573)) (node (lf 31339772796967) (lf 1008923971792142422) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 9003056024455457079316) (lf 121510733439179) (lf 121510733439179)) (lf 8657969249)) (node (node (lf 1187857) (lf 783712100559470620) (lf 1187857) (lf 1187857)) (node (lf 97926681115943859833552900) (lf 1004400584578973734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 909835983628353606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293511)) (node (node (lf 14698127515) (lf 1008898683024703528) (lf 14698127515) (lf 14698127515)) (node (lf 59929625468997) (lf 111057922941002) (lf 59929625468997) (lf 59929625468997)) (lf 16040911023) (lf 138551552344088)) (node (node (lf 100616656707719) (lf 954863182198439990) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206032956583854226) (lf 828743699054886924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 141303956185273) (lf 6715398548333900709904))) (node (node (node (lf 1105927) (lf 100059182432280) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 860278797419986952) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 891810587452407858) (lf 68725718605909) (lf 68725718605909)) (lf 3244301)) (node (node (lf 5570453523) (lf 1116978477548535836) (lf 5570453523) (lf 5570453523)) (node (lf 7047012421) (lf 12818350122) (lf 7047012421) (lf 7047012421)) (node (lf 7315693637) (lf 1098999263142969436) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 270351) (lf 837765195719196718) (lf 270351) (lf 270351)) (node (lf 8781650092566125297862) (lf 828737101985054728) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846315731) (lf 1008919579315667022)) (node (node (lf 101716168335497) (lf 963883575726948428) (lf 101716168335497) (lf 101716168335497)) (node (lf 7852433477) (lf 115454224400396) (lf 7852433477) (lf 7852433477)) (lf 16846250171) (lf 981863889644191760))) (node (node (node (lf 2751602697) (lf 116553870311448) (lf 2751602697) (lf 2751602697)) (node (lf 12416630952) (lf 1044957718224109576) (lf 12416630952) (lf 12416630952)) (node (lf 139103322218715) (lf 891813888537444408) (lf 139103322218715) (lf 139103322218715)) (lf 3440927)) (node (node (lf 83417800140907063963435012) (lf 1116978477548830748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7047094281) (lf 1044936275599810616) (lf 7047094281) (lf 7047094281)) (lf 16577781927) (lf 3482023)) (node (node (lf 1564823) (lf 981880383795314734) (lf 1564823) (lf 1564823)) (node (lf 5436448785) (lf 747672307753074696) (lf 5436448785) (lf 5436448785)) (lf 139104933028053) (lf 702640708586242064)) (node (node (lf 130854635823270) (lf 1135024762163740748) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 1044949469739221004) (lf 1761367) (lf 1761367)) (lf 1153060609606975708) (lf 1134986279256686608))) (node (node (node (lf 42333143965709) (lf 1117010363385823256) (lf 42333143965709) (lf 42333143965709)) (node (lf 2072763) (lf 14966161420) (lf 2072763) (lf 2072763)) (node (lf 778331) (lf 990902974870536260) (lf 778331) (lf 778331)) (lf 3506487)) (node (node (lf 12282159239) (lf 1008898681950797864) (lf 12282159239) (lf 12282159239)) (node (lf 8634058124478159274122) (lf 127550328922180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7315742795) (lf 3506559)) (node (node (lf 15100813469) (lf 138546787221556) (lf 15100813469) (lf 15100813469)) (node (lf 63228026200147) (lf 891787497708224520) (lf 63228026200147) (lf 63228026200147)) (lf 16577880279) (lf 6420169578360718196752)) (node (node (lf 102816619585683) (lf 981897975981359182) (lf 102816619585683) (lf 102816619585683)) (node (lf 712729) (lf 891794094777991188) (lf 712729) (lf 712729)) (lf 2056431) (lf 981863891120898064)))) (node (node (node (node (lf 1204363) (lf 92366493253656) (lf 1204363) (lf 1204363)) (node (lf 11437512781245968597014) (lf 9298276023513268551766) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510733373595) (lf 1044926379994939430) (lf 121510733373595) (lf 121510733373595)) (lf 17249050849)) (node (node (lf 5435957261) (lf 9150368772665060474908) (lf 5435957261) (lf 5435957261)) (node (lf 98531217821735768159698950) (lf 122606687125542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 9003056051943247773766) (lf 1876163) (lf 1876163)) (lf 3293515)) (node (node (lf 14698373275) (lf 1134999473396514856) (lf 14698373275) (lf 14698373275)) (node (lf 100344827939109294114947140) (lf 990907373118521426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584194641) (lf 117660831105076)) (node (node (lf 1035923583082487942) (lf 100063074943030) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5704933445) (lf 81371108376588) (lf 5704933445) (lf 5704933445)) (lf 1121531563521933496) (lf 7895990169053459496976))) (node (node (node (lf 9597689991) (lf 123151745187864) (lf 9597689991) (lf 9597689991)) (node (lf 3825655849) (lf 860288693024784392) (lf 3825655849) (lf 3825655849)) (node (lf 68725718605853) (lf 990889780730953778) (lf 68725718605853) (lf 68725718605853)) (lf 3178773)) (node (node (lf 14161191059) (lf 8265096193911231774748) (lf 14161191059) (lf 14161191059)) (node (lf 5436399625) (lf 127556167467050) (lf 5436399625) (lf 5436399625)) (lf 2007269) (lf 3514795)) (node (node (lf 188431) (lf 95665028431918) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 936823494652559368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007157) (lf 116555749425187)) (node (node (lf 15637881001) (lf 1117005965339246668) (lf 15637881001) (lf 15637881001)) (node (lf 51132995510293) (lf 134148203773964) (lf 51132995510293) (lf 51132995510293)) (lf 68727329366109) (lf 1134986279256490000))) (node (node (node (lf 92918464454789) (lf 7516815384) (lf 92918464454789) (lf 92918464454789)) (node (lf 16644513960) (lf 105014500835340) (lf 16644513960) (lf 16644513960)) (node (lf 139103322218709) (lf 8117504242315940200504) (lf 139103322218709) (lf 139103322218709)) (lf 3195179)) (node (node (lf 117108525670533) (lf 7895990182247599030312) (lf 117108525670533) (lf 117108525670533)) (node (lf 58829979639883) (lf 108858027065412) (lf 58829979639883) (lf 58829979639883)) (lf 8121098345) (lf 3408249)) (node (node (lf 8191210140627507527822) (lf 1135002771931398190) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7584096337) (lf 9002758780282980319240) (lf 7584096337) (lf 7584096337)) (lf 1135043461982863588) (lf 819734300642705424)) (node (node (lf 7583686697) (lf 1135026961187029068) (lf 7583686697) (lf 7583686697)) (node (lf 999917328870719638) (lf 120953527566348) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056863) (lf 927820695592353808))) (node (node (node (lf 1171471) (lf 1135030259721961496) (lf 1171471) (lf 1171471)) (node (lf 1564859) (lf 122605478952980) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 990906273405468740) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 31337759301653) (lf 7896161319033439420456) (lf 31337759301653) (lf 31337759301653)) (node (lf 51132458688581) (lf 14966161476) (lf 51132458688581) (lf 51132458688581)) (lf 16846250187) (lf 107214061027352)) (node (node (lf 352291) (lf 116555749425204) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 74774039003144) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577650871) (lf 7895909104260166680592)) (node (node (lf 133053390700723) (lf 8265105231896812109908) (lf 133053390700723) (lf 133053390700723)) (node (lf 6510256153) (lf 990873288056537108) (lf 6510256153) (lf 6510256153)) (lf 2023615) (lf 756690501989793816)))) (node (node (node (node (lf 872488965) (lf 95662612267032) (lf 872488965) (lf 872488965)) (node (lf 100617327796375) (lf 1117015860944175200) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 97861098684458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 87970662170760) (lf 1116978477548339228) (lf 87970662170760) (lf 87970662170760)) (node (lf 127008023044231) (lf 1044940128051331110) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 990902975944425546) (lf 1990891) (lf 1990891)) (lf 3490127)) (node (node (lf 10478164982626875817996) (lf 95662612316206) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 100949364644900102929432590) (lf 1099000918718709842) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852679219) (lf 963877535123947578)) (node (node (lf 3825541159) (lf 981886979388571706) (lf 3825541159) (lf 3825541159)) (node (lf 64327672045651) (lf 936849882931986444) (lf 64327672045651) (lf 64327672045651)) (lf 8389615675) (lf 9150368766067990708240))) (node (node (node (lf 11208351879) (lf 954863182198259736) (lf 11208351879) (lf 11208351879)) (node (lf 3825639465) (lf 122604673859592) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057741) (lf 909828284765208632) (lf 68725987057741) (lf 68725987057741)) (lf 3375385)) (node (node (lf 14161240211) (lf 8043744272225569259548) (lf 14161240211) (lf 14161240211)) (node (lf 663621) (lf 122607492431922) (lf 663621) (lf 663621)) (lf 6912794663) (lf 3211625)) (node (node (lf 1319055) (lf 8043735274921919152174) (lf 1319055) (lf 1319055)) (node (lf 62127843434573) (lf 6124985639985762959368) (lf 62127843434573) (lf 62127843434573)) (lf 68727329169461) (lf 1117010368419266646)) (node (node (lf 10994736881380318601250) (lf 1008922871206674508) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510330785941) (lf 1098987168514752524) (lf 121510330785941) (lf 121510330785941)) (lf 14020102025498824900700) (lf 837748703044780048))) (node (node (node (lf 92368641532036) (lf 1117005965339246616) (lf 92368641532036) (lf 92368641532036)) (node (lf 1414197357163462698) (lf 122607894986764) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1135030266232520916) (lf 1044936275868319800) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3162419)) (node (node (lf 116558232961156) (lf 819747494782468136) (lf 116558232961156) (lf 116558232961156)) (node (lf 129207314800843) (lf 122609103093828) (lf 129207314800843) (lf 129207314800843)) (lf 136904835915945) (lf 3187075)) (node (node (lf 6509830173) (lf 100063074762804) (lf 6509830173) (lf 6509830173)) (node (lf 15034097870) (lf 801715505026449416) (lf 15034097870) (lf 15034097870)) (lf 1135043461982748884) (lf 954842291477086224)) (node (node (lf 335889) (lf 136347495825484) (lf 335889) (lf 335889)) (node (lf 6510272597) (lf 828743699055067156) (lf 6510272597) (lf 6510272597)) (lf 974959) (lf 8265096187314162008080))) (node (node (node (lf 9731956871) (lf 756690502795198492) (lf 9731956871) (lf 9731956871)) (node (lf 565315) (lf 122605479165972) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 990907372917112900) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3473729)) (node (node (lf 3825410057) (lf 9298113868637915480104) (lf 3825410057) (lf 3825410057)) (node (lf 51132458688525) (lf 1004417079401119814) (lf 51132458688525) (lf 51132458688525)) (lf 13429734148749317144652) (lf 13086851096)) (node (node (lf 1876101) (lf 119854284357684) (lf 1876101) (lf 1876101)) (node (lf 118211795902611) (lf 891787500258377736) (lf 118211795902611) (lf 118211795902611)) (lf 66528306077753) (lf 756683907336044560)) (node (node (lf 64325255864371) (lf 981901274516242516) (lf 64325255864371) (lf 64325255864371)) (node (lf 991329) (lf 8560181044298291658772) (lf 991329) (lf 991329)) (lf 9445859000902036996286) (lf 954848888546885656))))))
set_option maxRecDepth 524288 in
private def p20755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e261fd89788ddf16f435386b28ddb108c24446e7805a1b9625a8180806f00dc01c81568dc302140e646df818214cc0fd45bf8d4e16fa35ec1770d791b6e68981968dab09ec68b46cf9a7632b22dbc4ad0b6d1b3663b8bcc8d7711d469e436d88de0db235bc3011a0d1abe1898d048d5b09fc680465f89e6197a070c14101c11a161448b88837f05dc0df41c182ee070216ec28305b911fe236847e830b05d40c2418782ea061a16cc28305b10a3e13f828e86ef0a141bb429785020a5a1bac28506e91036237840c863b11cc18e46838d0a1a0a09cc6b70271192635b86488d331adc34c469f8d6e1a7a33bc6b70d59001e33b80068c6b19dc31a46258d5e1892319c6af0c651aa636786cc8d3b1b3c34e46678db6199a353c6e70dc91a8637386a88ce71b9c33946658dce1992314c6ed0c511a6e37686a68ce31bb434d46698dda19c232ec6ed0cd118be36a862e8ca31b8432e448f8dbe123a30ec6df0c39193e36f86a08bc31bbc2f0448f8d76123a09cc6510271193632781388c53193409c40078c52001a312c625000d187e30f80068c3b1874003464582be11b423f86b30dce1914081811d0dca167c2dd86b10dda19c41008260881711bc205431f88e60c7a16dc28305b50de61428378996b0ec465a40dd88ee0372694c28b1a5133c62998cf099bb09fc66e4ce582de33920e7c27b039d0cde23d8336883711dc20d42ef85120bba174c28905d10b9e14482e6866311ec198432f88f60cba19ac47b0669089e13c8226845709e4115422d84f208b21c4c28b071109ae13b826a87230a2c1c8438b85160e2a153c287054d0f7623c83dc87b711e41ed43d988f20f62112c279044908a613c822885530a1c15442a5850e0a92150c28705410a8e14382a285d70a2417542ed85120bb21c7c28b071d0f5623c83d487af11e41eb448988ea1222210c4770841107623b841c883f11dc20f448788ea121a242c4750909122e23a848a9a830a1c6a04d238516348a6a2c4b719e51b2623c86c899c309e467046418db619026a1c49b0aad19b636d866c899f133c26385929a83011c26882a89a7f0224042801c9a7b115c2444d3b87320ecc1d78bf49a730574081811c9a6f0e9c63f4d3582be1ae408e864b8d0a192a1b6c1070b420db42054d3387ea0f8c4804d3187fa0fd41f1886a8db31b6c36c4d2f898e13925e5c2f906262f2a656cbfd0736320a1d2cc0d190e0e946564d2d8bca17b42e74d2b85160f2258fca89163e0e9457d46bd89e2018424781c10d7a196e33b865a9a5302dc1c74d279a42349601d81989a4711dc23c83889a43133c26585fe83db05e40f6438d85160e32315c6af0c55347e26381949a3b180429d85ba9a3705b405141d384f6074a68cc06109e201c4688cd110385345e0e78d158a1e142c25241c382ee01840e14bc581fe03ec5c742fd978a0bf45d882f917ad0bf65e282fd05ee2ed2689c1a90452066a17ec2fd178b2f245e2830f17553446351862c9a1f025c04c8b2e92c3211c687823904962582687c847107608ec4174d0d805a0362685c5ed0bc616625ccc1a703422e625aacb5503462e2a684c2770a4a14a41354d0785fe0bec6424d05804a3402681c5590a4e0f1a680c4af051d195618984af09e209fc0bb8061004a070c32a828e99ff12dc2ab463d8d5e18f22d9c499093616ca660c4d1198133f6066811c866711d41ae808306651b2e37286e70d9533ee303827c99f331ac30a85fe99ef0a1c23d8479055133d62c3858f0bfd197e03381c0814f1b7c32f40a1814e04fc0504cf3805a0602678c0c1072133be010801f175933b61ef83eb109d33ae3598c9b8dce1912635c5a50b4612925e8c4f50a252f065e08c7b19d631aa5e0cbc105f60be45e84bc199360c4c5e04b8989ee0b9c2d484a497072dcc5c482f9170533ae18082f91759333e23d808d199d32965b98b8906262cda63bcc7718f60c445e84c77861e0c545d64bcd979a32941898c7699d31a0435ac6b70d69339e2d0810704c1339623a84590911338e0c0802d0799166e29980c103f1165e2cd85e50b2d16de2db83150a01337e34486c38daa1b0a32accdf0ca933862bb80f30451337e36f868699bb12c401383bb051d1b262bb80f307b118ee364863a8d271a4c36f862c99b7160c2c485fe81c304fc09e81d30be608aa06ec5a70839017e070800d01b9017602f800900b9123623a848c843b131c0d8821d19b3010c0cc4cd799a2036266ac4ef05fa1402669c4a50a2614942ff4cd1816602c40ab4ccf8a220cca0e8c27b03a1333623d8511066d332e23d83328d1f1abc34746bf8dbe1a4a351c6df0ca9188e31186a28c43188435f46978c4e1962329c6e10ca5073613d81cc8c4f189c34b4cc98ca61b8432b4cc782da04aa662c0ed01e20072661c0ef01d60072660c047033132fe33886ed0dc532f605a81f88abf015402b801c8ab3157c24a8558908f090c1188241108d32ee1fb83f507be21ba28cc5190a2e317a629c0b50a5207e261fcc3f188a0bec6294c3f85fe0c4461f4c55997631541898c3e99770c0417d8c4883e3126c0f8819a997302d400e84a303f526ce0ed81e30f211f563ea8345869a0d5c1a289b28fab1f544ec83590f951f561a5834f06761f5265bc03f0086055a3cfc1db03c61e7a65ac39707523012659c16b04f9) (ReplayFast.packedGroup 6 0x28bc04f80f90ea9034e52b8aa304a2054c0a081b5036e28bc04f8a9f012a14543d940cf94ae2a8c539825102a605040698a91036a06dc517809f153e025428a8779018e1d9a038c5b7154629cc128827704ea04640be8a8b14ae13c403880cf0c6a1b1c0698a91036e2a7c2538515125213fa069c27704f207f41018980819f24a46e2407194ae16dc0a08149025604642db8aa309e229cc6e0827704f601c406780d3039203dc48e81d91a31072613d866081ef0e4c0b1842314e6288c13c827b0b3e181c3178aa50b76157437486eb0a521a0c5468cfb04b608e407b891b039204e2317ca7307762a52038c0610c6e18e4351862f038207640384981954a2a34316c52903ed16de551862d154a12b42db827704ea16d45458a5709e2018449485010d821b14351863303820764039492986262a522dbcaa30c5a2a2c08c8aa509e204a452b8a9d00c20c542db898100e9198649481db131118b631686611b86017a6e2c06100e919865518dc50c5a0e4c54a84af0d5a1a243618a571516018427886609b8b2a541898a569b77005c06f462d8c6a1b1c13b8a5715462a2c278862d04ea16d42e68a9d1b763714280462d94ae04a454e8dbb151618b43518a5700c22a8c27881c10c6a1b1c0ed84ff1b8b12bc54a4dc3823204a454e8a571b7601d40308a8a9b770c4454a4db98966156a6dbc4c5054d36d61e08db3816e037a330c2770a0201d431ec5b5023209d2128cdb704f209ec6da8daf151a2a546e18db704f22a941288a731b82009c1dd8db90a3e07b433080a70c7a1b440688545049636ca6dccdaf04022a32128caa504ee09e46ba802d1b762a340c081ff096a2a446dc82509b87370c55284b11529370e6db827904f636d66da88df03aa246a6dbc279049e36da6e0c27704f202a405581f5151936de6db8a911b7f08dc11c880a9b7b09e41274dbb954a09e40168181096a2a7c6dc804304a215fc5484db98bd617dc2c84db78bd609e42fb8daf151a36d4552820103fe29cc5488cf304a212d42c84db59b5e2a3413c8d4514e607f46d9c24f152136c601584b7030136be13b827903ee07d424a800d030136b613c827b0076064a493c65d0cf114c629889269b57158c0f48235042536a62cf85bc9b4f34fc0e8415b80de056c08f4da58a96154c68a4da3828a10824b2c07b12c9368635a867708fe04b42064d9f822e16c420e4d9d8c3216526cdc07d00fe00726ccc4591b2f18646834d958aea08b26c9c605085211fa2b2c61906c61232074c56501d2085a6c8c42913a9363e1ed8a129b1b33141ed4d8b847a03942b1821690d7362c43a83ed10d5362e1f78405142136261ff83f310cd361e20083ff100d246626b8918993f100464f43dd81e60f7264fc3ff07ce21ba637c2fd0d6e31bc1898c9e817f02fc05d8156919310fc2208427119122f621f8441087222f26c2c0e501ce2642326c1630c0e090413e4647824e3342275c105086233f2274c4e9092213aa049c37b07b10246081815b0126046c04880950c53193432081008127191c32186410c52024c0804d7d9afa044c0fa4d8386c635c62888d709afb166c6be81f69b03031c0ac811c9aff16742de4d7d8a6210726bdc02900b135e607582248213042406a812a9aef07a46734d75816a07d26b9c0f307b51bbe30286ee9ae302340e94d6f802603626b6c64b023d19d632486749ad7065c1154645888619126b4c183039d359e0c481cf039a17cc0a6822a995b02346564d658c6a1a2a6b0c4d50379357e014803700393576249849f0ab5351e35086b297131924340498b8356073222dc61708b5261e084810b0abd239e08188e6930b0424085801c930318d43634979896a06b4697496d85aa2596283831c924f14b42ff48e78b3e098a41dc5bd0f6b1a9c33d404392da010c6b0816f08ea261c47389790f6a18440ed892704e609b413d80811316259404f84fb0b3e20ec6b2804b02c633ec33e867b0c821a9c2de84230866260408781570256038c062810092f3078c4c34973889e1222376c5a105aa1032021cd5f1a8e2614021861702e21bb42458b891075227e02b80a08ddb357c6a389850086185c0b886ed1a8e26146af835d12e625b444f80430c2e05c41378965107612240818457089e25e44c080c905aa168469c8d5d0819351e4c383571abe261c44f8d471acd0c7e03d831e9acf18440ae88e708fe1ae40ed8683124e32cc6b2c08112c206240e64d5f9abe261a6b1c5b10841010e0218d61930a100441d41f38b5604440f9826a8087261c02185e703b6249c6a58d5e8087261c0218d131abd010e4c5889f04ea010c6afc1e30f69010e4b6847511ce05c41ae89731a9a26040ed8927022e16c413b808103a2055c0e6826b0be6143c02181890b3602e415283d501e9353627d8603089604142ce82d50b7a35342064d5d8d36190a325c64b0dd5346e0408d1a9ab700ec0cb4d59832e08b2377c6ef08fd355e26381969aab043c20f4d538a0a0c726a8c4d1054d353e2ce840c9a9b19dc3744c7781920472473cc7711cd352e04081d088b7116c6834d4980560602674cce908fd34163098d049a8f11044b64ceb823e33ac23f4d3d82e2122268bc02b0dc92e2622b8b889a2705c42464d0782de1222682c24719653406015805a995b14440e84c7783c2261a5e6c59d0815)) (q (ReplayFast.packedGroup 6 0x2a6401d81510bea079c053822903560662053cddd1532018c1b7837106e6080454c837106e612a454c851f03da029c36880ce85b7377416d4371835636c21b7c4d500010a3e23c847b051d07b61068219158202ac0f642db953206bc01d8a9485af0b1416b4295818a0002147cac11a822a3a141c47908f6290c6a08a30829711e423d8acb1a822a4a031c1af1a490006000806281a70e644fd407583f209aa031ca6714c900060008a4f058a37342904007838e1af2002c53d1411000e00b80d88003001c0a58063149e009417f8af715ce129c01280050002000c23c8adf05ae13bc180851501a61b0435f848f05b614741b8836f15f60f0c4fc4063949e018c1628af680c7052c0038a4f0506018c1c983c316262bec18084b880c70a3c18084ef00c6129c06986c50c660a5403a428f88c62c4a141ca4f094e001c0a582ff0506106c5858409050a147428a8adf06260e8c14787370d0e123c2788ab28837293c25384ef0602106c31a86c701a5106e180806308ea11dc03a811908c10a0e527828309de106a141c00702960e4c52784a705fe0a0c5858adf050a145418984ff0d5d0a0e2fa85370bd2001c0a58591149e0bfc1418301058a129c57382d70a3a15f406985150d821d2c2474463825211d423b83c308c50bfe1df8d1e852b046402f414b829629fc1578a4e829729fc5408a4f08f211ec16482a3007a28b2003c1430296001c14a8a85150604ac17f8a89149e17a423a85f50b2215f425d85f7915e10ac4ed44bb88ee275220dc2d1057229145828afc881311e423d84bd09762a6c6a08afc85af11e423d84bd09762a5c6a08ad8852b0a540038a4f0bd211e42fa847b0b220de456f8afb0afa106c2048ae705720b5c56c849b0541148615c8ad8883711d423c84770bee28321bcc2c5149d0dde01d805a86e711e423d8aa71a822c2216bc47908ee354214aca4f05a2292c58282b91601001e527800706f2106c57582fb004a293c2558d231632018c141847908ee11ec29089bb137a26b4392828f06e20dcc16b86870c3a123c017829506ed148669183971631106e1bc85f10a4212ac20d83a90c45070e23a84770862070a311cd2316462c7220dc39d0835148617f8d230be211d423b8ae70812106c4e8843b087a275c13988a886f3348c5858b0d15be0e74188847508ee26f44df84290856271413988a4838710f44e84007800e2a145418a8700c60bfc1c98a4f094e13bc53f8025051e1a1c34586890d7e18d43618928800f0e4c52783c115622c442788007156a09640e186550cb22b9c56f8aeb0c4e288a003c4f1094e01840bb83c107262ae418a837916162b7c5618521004a0a3c343868b0c9e001a1bccb2315ce102451186950c460de455f4b23862a009414786870d161a2435f86350d862c8a55ccb0d15d61adc01284b98a2a33521bbc4b919ee2c02003c3c116160a141c9847908f602bc1bb800707a200bc1518afc956b14a405a81fa95632ac45598ab50956009417d8ddb0d0e1a2c34486bf0c6a1b0c55c8b2380c613bc494c2db00c624a2588c47508f211dc5888b23163a2bdc17d8409138e27441f5885295e306d46a446ad9b8a35943564a4f949e2bc26eec03d19ed2c1623c847b1a31293e52782ad1609376e17d828e9bb3127c1c84dd78b6a155a6eaca0903b6251a6e9c25904e9118e2e684629ba314a40fd4a4f88f211ec16382a3007a293a3dac7b50b71373e23c847719e1373623c847708f60a84151849900220bba6e5c22d04a5372605a8dc784da07ea6e1c47908ee271c21489ce9b8308ac0fb4dbf83b62092536c7b50b75299e5338a6c9aa302dc1c84d1f88f211dc68f4d29816a3432691c5271a45347e05b838a99e30a2c6784d19807a0a8a533c47908f60abc53382c9054600f45144cd589de29062578a409607011c6a84aa5806a061a511c06305fe288a31dc4c5054918c631d86308c5f18bc1ba441b86d6108c20d840905fe26f2551c095153f018c1808072953b117c234810f08410b6603184ef05b12a5610c819895230d74152461f8ca6187a16cc30105b12a3610c81f887bb15dc1ee4a8b8926124419082a514e700441754a57881e34a2107c20f14b9233620288cc949b083c5684379815e14841bc4a41851e13fe66f84fe945f09dc13c8d74944b0c841b14a2388120b6a494c075086e3352010c9290042007c53049299476009451245b78a4e0e32038c07104f209ec49485b6930301845574929835a347a2dbc0710b6e24a45118a2f144624a42db8980945f0abc1648a4094472bb42db8b0312520ac4526498195aa0af451d4929835636b248ec12901b5246e207838891bf36fc46f457f8afe010a375c49f0aad1a36004801301bd1986009819a8c73018403946378f26076c3e5462f8c461a322fbc87107d6286a2dbc27904f6151626880470335096e01e82a680cf019c27982da84a3145427e40cf8afa0ecc2a240718bd609e42fb825100e2033c52b801f145e06d40dc8a910293166442340f7894e034e28a84fe819f01c412880cf037228bc0108a94819f2a7c551851501a609e44af8149152101c62db807101ee09cc06740f794ae2a8c128827b01ee025451781b9153e14540e4c1d9124903de0698a911546094413c80f703722a7c28a895f029308e441c40f781a62a4453981530282) (q (ReplayFast.packedGroup 6 0x2a1c7234e519ca2394e20083ff135113fe27f80a09ca3287c2028e369c9f12cc7014e4d87921182725c0ef07b513fe27f8e49864e0d74723c5f301de327a27fc5e709fe391669e835e9573132415040ef827a2ae2024c07f01de012227fce450d7a13fc4b0887706be115c7188e43808609044d4ce4310f1144e248851289ff383472286bd084617cc1af844f08b6115c6e6826f1c62233c0ae89a909fe047464d867b1b5a18446f188789c8b01fc5884dcb9b9606f270ec1db12891b6e2fd85f31c3a1b6c0de4e4383b620aa720c15d02c620140ed87f889ff010c46784ff019a219a71fc24b048638f641c81db103938ee42b8e3983b6207a71bc87303b6209a15ac2b510a936366fe8d8c993f0f6c435cc9f10d538d60d4822c9c67076c4a64e259c4a2522718c3f907da24f40ed89f8824736b45c48122919f225c0ed88ce9c5f17ec2f785f90bce21a470185138926144a4d4c105020626a208dc15d1b5a2e2408d4e07893a381a70fc5fb0bde17e42f38e1e9c5b09ac13a4e2b89ea0baa714c08306bd287e50f81db12a5389e0ed89229c4b076c5074e238a5233fa710c0410549241648883e71209387e690819a9c3b130426581bc9043208419d881e9c37200c06688368d7705c435d4e09827a382265fccbf1b51386636f82288c97167421b81050c95385e6728de29c2b03244704e1387d221b21c0c4550701384612685949c1f13042734dad82ba09f2155c2ab1b59383624d849f0a25192e08e864b1a39382e114822701de065a704c14d01450df61be83d88dbb182429d84fb0dba1602703c4a10a2533f60818cfc9c0b1b7c3644e038982138a254c50d0951301e603839717f538065f6851517d50e061c087249bff06241268d2281e30f641ea80f1054937f6145828707a937ee1458533094903860c480e09bf31b241274ce982d633a26fbc3f910e937d612080429b9b0f6c6e683d48a7b278c29e896e9be7032c4414a0387f610042028a02911f032c064888e9be3167408285bb1bdf192c08e4deb9bd625146f6c53f008537ae29d85391241276e1ff8858856b10144ed42ab8556322c15a8c6886331114146831884bf19743348211038e097a6f4c0f30459379e6f48de7113937a606380c912ed379e06588b89a6b34d423f44ff818e13fa6f2c13b0839378e20283fb140d37862008405143d377e0b686229bb7115c1e64dcd81da0e3a6d6c2ab18f933a62208ce89b17184c674cce912391b5e35386d69b13113c20f4d7390e60ffc43c4d6587d627e26a8ccd101e934c61ae8d129a4f02f40ab45bf8b7e19ea692cc55174a2e6c17c8b9c96f70ab45bd4b7f96fe0ae45c54d2381e608aa68fc01300b12a9625f8aa49a2f32845ec82fb1911099605e826499ef057467d4b11813e2c4405046a18d4219ea66ac0bf071d332665d8b7f055a2dda65dc2c70576319a096c0c702010486090812d02451916302864499670a9404481cc9953287c43c8ca387d6284a57ecafd044d3166088855e8a33146462d851518b121861f683f910c13256436829310b9306e36f822c92070fc44814b81921e100440b4b55822e09aa591c047032d249e3068163124d2ace2f785e71565001629d8004963b2e045c682af16f1099613281fa963310046c44b13880a010a588c17106bd2c362f385f30b312c2e005801100b52c1601d803904592bf607581fa8c5718ac32c4adf9252017a561ccc9030d2b062888362924f362c493827c950717ec2fc81f903ee099405c81568dbb2a0c36e4ab9829a027a559c4570b9d2ac62f385f30b212a860d38b54953700f431d4a99983606845c64a89812a18e2543c32706bd2a1604081cc95071aa428d4a819502090c12088789503010c125883894ff2454125881694cf04ec0a3809e948b323465182fb17b5288e01e82a4942305b404f4a0d9a2a07424e3cdad1a4d12ee69884ba92db01ec4b646ed820e1bb2167c0ef059d070e22381c29253185c35d46af84fe1aba32fc1770cbd24763098cb2917f07b455048bb80c213c40e048af881e0bb2453c02d123921de2bb8d7290d3130426185fe8e97158c10a4737896a06f2392c10f08391c160b784868d8f011415146c589ea0bba35ec4c905491a562fd85f308f203c41ed86898082055a32ac65506b20d5c1a587ca8cab19543f8834d0f9119561ad834f13b10b3e0c7822a85870b0c50283fb10ed0b0e1f9840110d10b060b6807f02ad0ade16182cf05820af415b42cf858619545b982b516e90b0e16782c105860ada167c65516dd0b0e16082cf18c50ade15b8c7885830b0c34442ab85820abc1558ca88583325c1608c948d1712f40c3468985920ac464942b7859e0adc63246558caa2e1c1578b7a8cab0b041558b7c8c9f06e468b46358a6207ea311c47b0106055a2bfc28709a231aa290c7050949059e0ae816702c61d3a27fc807019622ea25dccbb10ea32ec1f28a10897307a410444a98a121292247c5ef1995106e2f385ef0b9d102630a859086e711e423b84410856271a1b8c47508f211dc45388bf084e23021b7c8f707d223e216dc5290aad0a3e44480c711c50a0e25b81a9030107b615c80a6829706d402d40a7814e0b4414140a7960a2a64053849103563522053c5e90bea13546ee8a99014e0a3c16d814b00020dc41b98593019f080c2bf40a79bba) (ReplayFast.packedGroup 6 0x2ae272fc61909111e263c481e312291b5e36b85b89cbb0f8439c4e5b8936388272cc8fd09ae23ea536c60714da193272bc4f705cd04ce33e86790cda19a409982149cab38146704c1b81e621dc3648b23183539262f185ed0b2138f62f685c1081107b60f68a4e9c0318642464dff898a139a09ac135063921f643e81db1115362605680ab1869348e71e8e0086fb15bc1be4c938b4e3622639c56d1bfd0c7e283831e870316a41c04bc18aee348a591c4d116452eae19386bc91a707840ed88d285e32f041788305061a0bcc5d54b9f98e62e7c182830d17352e7e5cf8313188131ce62d8c49060e2e925e4c31106062e7a2fbc5f713a90bd627a82e685e30bc417a830718e50bc65da82f117910d161a28c63057231e21a2c2c5055a324a1a1ce55068a39241a189b49a770ab416282bf19251b3e3678d3b07620e5c6044d659aca280272ac3451c922762728c1d5126d39261a2834b067627c2723c145083927f621a844113f9390e0ea81e112853906040809e832b132c0ca4d659aca219471fc3df10d935961fb8d649c7b07540f089509c73205c0ed88089c630f944804e258982387625a84e6992f0b241588c969c2f136c26c8a069c2723540ed88fa9c0f2e0c17883051709380648781db11b1241648283ed07fe24024a6c94d1bef0ffc2008818929b205420289108d2b0a8435e8c05129a104c34a4bd186562f424a6c6bd180a004c1c745338a6625324dec42b13790e2e05f838a980b17cc26480f115710e8e60283a317ed280e58c8a031bee218a6f7cb3b17660ac45dd4dc982d6058c0ae88029b8f03041e44d8f8b3e040c6c74da98b3a041421b840a9b1f37bc2de4d5586be346a675c28b001e006c674c0d9078d2e9e05b85348b7f16fc6d6467599ce19d42754b6d96da02545d34cbf887e11fa64cc4f506460b9a63bc74b026704cc1304a8383c62a0a637c4530b9d1ade0b48c7685fb0bf463786b7062a0c446394c9588a2341a63bc06f088233aa2dfc44b0b7d317e5cf809516c930b636f83dc977f112463b4ba389f636a2473ccbf11cd233e09e84888f1f233c3c74afd88a23552091c0c7024528860f18a20950707644ab4a2183b2250a3cac7e103b61e52467c1e3119d26a63098ce892cb076c3b7494d81820e3a4a4c44f0b9d24ae5b682b118951eee3dd824104861da23ddc04304961d523c7c78f0f75122e09d848a919f0764495478f83b61e3a430c8610f1907260f181c890c3076c3d9482183b224da3f8c7a103b61fd2051c0a30ea718a420286088c7f1fc43a987968bf718fc2fd47f183b21fc231fc1e30c7d1fc60f1894a8bf717ec3f8475383b61f9a31fc1d912a118a6314879f03b22552314c79f0fe5182630481e303b61d4a304c76703b220a22fdc1db0f35140e1e483cd06f6119227fc45f12a60fac4a6445f88060fc44a4441f816e0f12155c6df156a0f1a080c27308bd028e27f80550bf617e4080816d083e231c281870b1c7a26a44c38e51014609cc71786bd1c1a144c42b887b0aae14ec155809b02ae09b4425860901e632545df8c6906263262304c253108a2a0c0f48c2c8a07107c08085030bce385a281cde1083f040427f841f12c208bc2818e0901d618a41ae86088c5317cc70681ab1b8e089a304ce1312c1140e2f98e30883f13fc72880a31c5e107c43089a8883f10140808e510bce0fec6728e1c8203231c3048e510146381c70684ff00aa1af471780570bde140c2f98101083e18a471e882910ba39046df867d0d02199c34f81b51c62211431f885704de0cec410884b03ee0c7c15781e9185518fe43d853b040e079c13a8c5904d518a627f8e5100aa028c35e8609080a040220fc1010146381c2818145029a382419c8405105221747208dbf0d021a7c4b2831f05a632540368cc4820317cc4d488cf1b92255408083ef1b1d040605189f300f611cc0ac804b0bde038c0a28e09020218a419c863f0c820414338867d143a0fec4b28cfb140e0b4c5108457083d182672880a31c1a13fc2f98e0104de2bf430448619c72135c0da88219746317a304ce51014613fc43086091c5e140c7208dbf03b619fc3548e251c72208426b851b036a2e8e5d18313188d389620288609c03231c4308e510146381c27f85ef04ea316413581e71c8236fc0ed867d0cce101471e882d0a76081a62cc11518b12bf6117896103562bf471848619b92231c27f8e51014638bc0b88057036a3894700809b10c1028e0b8808306ba028a719c61104f938c60da81ab0455389632781b50a31384e079886a9b7f183413e421181ca0842654c1db1281328e6548ca31c2621ca657c4fb195d328e20183f1141d287e6df8a1f1c4a384c71b4a1f9b7e287c65189a89b7f38c47128e3707d236fa712c40307e23892718ca1f13520fac7194e1f83b624e26e5c2fb17f5372602189a9018e233a377c4fb0ddd2a1e6e48d28918f38fc72144ff89fe179c6898e5090df110421388c689ff13fc7248e2e90c317ec2fc8cd689ff03bc2f384ff1a7a17cc4308327193d21862f384ff1c891b6e36d83ef080a0fec4fd46db90c2219c1f0886e89ff17cc0778a8706ba05c404f807f0d7a0f6c27f86db04ea116471889a91bc60fec70e46db80fe381c0778dcb037a1b6c0bd8e471c3d372e70380ef0be6094c0d48dcb02f6391e0f78d9a950f)))) (q (q (ReplayFast.packedGroup 6 0x4ee24f855c81a7034c2478e9f1536368a098cd6d0b75034e743814f0bca04c46fe833901a60a6c09d85e7065e129416f8330826311c4236848501a7053c30b847108d60b8419589cb139e034c29b85dd0262175c23888510496145c3da8dbe86570a6c199844d06550cce0a786170c320e12170c46b0536053c30b86190bce11c419c8a13142e27341aa84fb0fd205c41998487089a0b844fd446b8536053c30b86190276179406983390fa63a1c2aa429b9ac6034c25b80d30276053c30b829b0af6155a14dc14f1ac60a6c23786191bea21c214dc29b029e17ac2f385e301a611bc235846d1436336c2c582cb159d0a6e0a7846f0c320a6c50e413b829e04ec30c849b092a1c1209dc46d027611bc0a780d30a4e11c450589d1069e1fb42f283391c120f6209dc0d30a4e053c2f185e508e211b429c8d9f083a1c940a286f302761c9c1ec89f71182111c58b839715d11c9e09d814f0bc6034c2938539083a05142f2847108da0f644e4413b829e0ce42f180d30a4e14e420e813b090d1bce069854b04e914e6069846d0a7211342a48e9b056914e60a780d30b8e17ac2f385e308d6156466d8e9e891b031c4ba43318662332a242ca0f08da11c474c43858ab2034a19ac4691b3d048e1208122829f053c6d1889f1d3d053e0a7813f067212340a7833181061952195c32b15d20c14590432b86060c2457a429b869a27520a7c7ef05363a1c19c83350532332c16f828901a611ac19584a50fa2148c0a783d886570a2429384a485c32bd41cb83a91636103c590429b9d0e034c19c829b0a4e17cc6fe84a8853717cc74e83d906560b82069c33915f23a1c4d8829b01a61ddc246813d027e14e42428ae519960cc42f9850d0a120a1c1ec83850949121629c829b06721ddc2468141027e04f44d88485089a344c0698e8708d61bcc1a787270fb11bce37987d9865e1f442f984a9070a0f623e8c5ad0bfe332c2b78ea28a730a6c4d883390eee12142268d1308e614e43e8834f135914e614d83390eee123409e89b1090a113c68980d315f211cc29c856b1cc61fac2c845398fb226dc1aa89f50a7227ca3ecc7db0a721f623bbc33913620a6c06985e50fa61ddc1658af908e61f9c7478da30fd72a6c24747e793ce0d344d647d3889a024c09e84868eef0ce474389b101a617946fe832f05361864382432f89360a64197470589c63a7a069c29b13622be4239847106721c143bb85e70c32185c4f58a17142627341aa84fb0fd205c41998487081e11340698b1a8eef0ce414d847308e2344c3bb829b13620ce4242844d1a2611c43e98e9113751f4e14d83391362344c57c847115ca333c31f4705853626c457c847308e20ce470187050a721f4c242848d089e04fc4f68ae519951f4e57c87050a72380c14d89b108e611c430b89ed139e285457283328eef27a43e98355135d1c1614d89b108e20ce4749844d13de1c1424381710eee1f141ad89ca8eef0d3c23887eb0fce1ddc27d844b16413a4e23889bb069a27e2701c57b053626c457c84710672179c2428d13089e113474b8e91142b15ec29c8e9306aa2852572c3af07560e64574840f15c9000e00580028537368c14d84c51d3d0a6e14d8a23091d0cbe254832f066a0b7c0a68e7f09490a6e14d8da385660afc56b429b853626c474a838505163a1c14c8ea30672333c74a829b07a63a1c2368e9f091e368c66580830bf5368e2f38e0f1c0606ec2ca489f898a096c247c2cd057e28f214dc29b1d290b860a2814d091e108214dc9b106723a7414d85f30bde0cac6d183d885373a7c19c8e9d1d4226c40a68ccb05c203b414d8299050e0074743833909ce227c32a4e9b857e3a6a750c3391d3a0a6414389b11d0e0f642f6856f1d42332c751c2df09493a860a3832d08413a761eb83d5029a17cc19a483b907609f2737cb8904f927be30b8e6e9363358c74e87ef0bce1864743847308de0ce474f84e3098a0cd44d8834d13dd3a7e1658e9e8fdf358c19c846f1a263a843f7834d0f8d3a861a7835b13a53a7e15f8aee9d3b3a74239846f069a0d6c4d880830f8d3a76239846f13de274c041834f0fdd3a6e57a830d14c53a3e1d78aee9ac711b42378e8e822f045c6b14e99869a2722245c61709153a5e4e689cf0a7226ea245c44f0916324a2d6c5a90b5a129270fce1f13bd3a56238846d13920d345074e938fd614e43f44e91869e1f72747c9d1069a28624dcc4c30ade12924dbc9b90a7226da746c6190909052e015814a9d17185c2424e898c3239b2743c2bf096a0b2c5774af9857e2be2742c60f08fd3a0e6a48d5b8922356a6c5c16b1b153a0613c856d0bfd32de2b085f3042e060c0e94047808e3a02610ccb703352d666108c25057a2d62740c4d105492df61568b7c9cff15cc1ed4e7d8a6207da6f6c5391bd939ee297852b0bfd39e64e289670a76270a042c08503a119d60f486749cef149429185fe9ceb12dc2ae4e7381aa035c69f4e718ad2159c2524c1b8aee306a737c457090939b62b585908d272a7c34982d89cd7153c2044e6985c20cda733c6150b9d39962a384089cc715ac1ed46ad86261ab2510c491092a03c46e6838f00260a9246dce6311b607643c3479594421e5255cc2a11572314626685fe925721a42714861925631420e4c1c910c1398e0f181db0ef5398658181d30a22) (ReplayFast.packedGroup 6 0x173473a468f87620ebc608468b90421f2a2eec1b51b610c162ee8bd90bba0c145e74385870a1822182c5dd060a2eca32dc40f0791195e24f86d48ca707840ea81df0f391896041807d05d5188630c856b0b31147604081d289bb00ac02c44bd8ad60f621e7c15f085611fa1ccc6191a6108762bb8de8833f16bc13541858062067a0bac3bd0fb100be19086c6800f0c4c0ba8c13000e00bc5af8031043900be18981751826001c01781b51856307c02dc1a30a2a12f4253869d038e195c3298621030a08ec26e402f800e05d4015805b0626304c017821d983e067e0d1869d038e195c329868a82eb001c180831318620c346198361185e0af45af803b835600ac1bb400786260c04618830d186605d46098315186e30e4003819f098e06b401d8011032e38940e8403b862605d4609830118620c346198361185e087401d865a844713dc20a82ec843b0c4c61c800702ea304c1808c31061a30cc1b081ad062a30dc0cf84c700422afc0cb8199064a103c20a841704460f741cc821d02ae120c3f784b519ea34ba1ccc28900422afc1cc809d02ae00ac6614399813e03bc241818710d50d861908046864b32b4174422386260c046188315186e0c346198c39000e05d4609819f082a105c1b18323064230bc1b484c700422afc24084830bfe055c11182bb19b206cc5af419f97c2053401f83250c5e18ec2078c2f186a067c1b0844d08a20f5c1e8839b116601bc3ee419f807e131c04081ad032d05d6189800717c2008c1868c33062a30dc1808c3102ea067c03483250c5e0bac2078499183e362461a8e2100c20a146178035052f189432c869c833f0c4c60f806106260c34619830118621474191831b073230bc01a84bf050205d40038be1004630e40108abf062a30dc34e81c70cb2195c34786250ca60a5c0548d89154a0f3c207819d033e0e442748c2b0b1e39ea28ec313061a30cc1cc8c2f06c60c046188c1f00c200d41408175000e2f840118c3900422afc18a8c3716221a740e381b90cb2195c27486250ca63624552840f033e326472b8cf518550e661898c39061a30cc0108abf062a30dc1808c31064218ec008804505d2105c0ab848310bd001e1898c39061a30cc1808c310fce0e6428e8007185e0c8431d801105d118be034832505d1001e189839918260c541898c37061a30cc0108abf060230c400384810a3a32643f48c3507a2307c31782e70932124c352865b85762d7a317c035097e0c6c14b865b0d2114761898315186e001c228805e87330c4c609830d1866008455f8315186e0c0461887eb080e103c20a8c350fde21c466d8c3b0a3a0e641af831b064230bc25f803507a218bc14b4871800e280a42fc313061a0d7c61947ef86460d7a3f6c49b092a138a3f5c315062630dc003812908c11fa673d8a568fcf0c4c1ba8c388fb7105472b4375835a131c70e400786260c346198315186e0c0461883c3077e30ec61a84ad0a3a0dd45af8073185e001c3ed8c12800f12fc1428313000e307a3edc029007606cc02d46a58372139a1bac313062a30dc1df8c35078630ec28e8393061a30cc1808c31057630bc19084c5183e18ec02382a10022304c1e782e9080e0dd4352865b8cb61a723ecc527081e0e3a3e9c18903a51ed66168ce08277124c09d478b83c2078c3c546ab9a06155a34ec1c711750d1e34e83471a951a763da8768868f21e41a387d2881b111c67e434790f20d1c0f08818868f0d1c43a812f82e202044c58e40820f0b542d081070dda1034355812f0d3a0c721a3c47d068d1f4e0f18768868f21e40f1876903c2206443a851110be0d1c542818912c221646aa89a9100d1f464b08cfa8f6b078c43c4777879a22bc1e4472781e615dc670822d0312095a206c47f1a8e1032382c5d904c11ade1a986b68dff011c43b46f38c062e8a331c49109361572328c08d1cf63352318c56d0b3117ae2f58bdb176e0c145e9453d9cf237b429e461f8dfe007230ec61d1bea216230ec243049620c2184c30b06122ed22f5c5eb060e0c4c65545eb991a0c3463e45dd8bba0c1c1898ca68bbb32241868c788aab137c27084a48a7335440ab44b191a639444784487860a121a255c4af095612c4658448f848e21e20f2c2430a760822075c27901d6349c0c3c56d0451025e30f8186804329840388555155e2bcc29c88bb0cae194c038815302822a9456a85dd15b600841868ae10642025c04f8362812f2abc57985391176195c3298071154a2b542ee8adb00420c3457083210ca22a6c5768515012e0792010caaf15e614e445d86a30d8213c407b8aed091e0082039c321153500865578af30a7222ec32c8633130228ec010809500e517765578af30a7222ec35186c10cb2189c31984f106020b6407b831b15da2a6c51d8021154515560d081a31476193c5764097811e025c5128ae08a7301c40e38aae891f13140dc8e1c890f1b34183830317ad1216668802901bd11c660383b107363202237c4f10a0111b645289c5088626fa199caeb06660de2235c17700c21872199caeb0c9e0ccc525438584661e3a068c63101a10db623c847b029d0cce23c847b05920ac4527814f16010cc61a88e84865f2b0c0e04235846a07a42cf853b065e081e3318206865f19743348c76865710bc1b642e18ad60f5214dc5510a9212920a7c4c50541)) (q (ReplayFast.packedGroup 6 0x9b406c466f81ba09d2243c339090d194e2d38c6e8c3f06ac741460b8ace3992069c0d315c516fe0698a468ac3034c58a4521801e34fa283c4c90d2912e630385be82bf057c69a44a382b22efa091c1630245128622389fc893b08e449344978e0a08521cdc17112510e5e24b839707362f8a24bcbe90762310a210c16f08b204aa1fac0c9019622621f0c5111c550dbe699836e87bb15a426943d187ba0f4415f8b7a87bb0f445b782b316e50f4615d82cd058e318a1cac65311b50d563f481e303c21e0219ec8bb0efd0b5644f88ae85170d5419f875c8513003c2a4855114190a1e15e8c3c84e32d8c1578b68847b0ac41648c4c84770b2461441dd8ada08aa09acc3f1741041e5228bcb18ea0c045db40db884e0cf4083401b82da390200cc0810fa5005634f8677067e0b5409a8d4e801f006c007828b002a077400c8adb078e031406c828b002a077406d801915b60f1c4fb823b141500660ee80db13ee006211dc0db13ee0a1c14583dd002a006c00780df078a09c429b8961050e0a2c06d83d71bfa038c2b089f707ba08f438e80430e4607a411d8214847b0774143828b01b60f5c07183dd08061bec37c82890df90776143828b01b60f5c09e80151bfa179424480e313ee0f7400d800f0e121d1c38d83fd047a141c1e283c70a6e03140ee874901b21c641388721051307a43a5823b8cd6199425c41dd802a0a2c06d828707ae04f46fe85e509121c244fb874707fa141c1e284a3092e375a08bccb517ee0e6c63f40db802a128c24b84a1093a2abc08b85210e7a036c22d8d9714161cfc1fe873281b7005400d800f051633a455781170e22128424e84970946148400a801b001e0a2c39980db019232d45fb8131872a2fd208bc015022e33ac1f04117802a04c4305845b1416045a098c0151b2e2b0a08bc3ed1cb900661fb83f4802b04c400a86f115b500560ee89f7001e04c400d80150032287469585370a9e045c1f583d10c3d045e21184a3092e128424e87170a421d0408b871108aa295a0eec4a3143a34ac2e68cfe826304c40ee823b15861cf211dc13103ba0a1c144828b07ba37f41eb89f7154a17b42f98145029a1d1c384823d08420cdc3a1872f0e5608ec16a874908ba1c4c384801b001e0a2438c80d9018e094c5f2423b8b6a04c40ee82871bfa0a2414583d70bda051421083930e56119408c823a83bb0774226845708b2108c251801b092e128424e800f01b234ac29b8cff13ee14843a0873b14961c5a098c66f03ba04c2378c4a300360a2c45386910d9d04c625184970942127409889f715ca1cca098ca6d07f204c439f466f8e6a2b5439e89f70e8e0ff4384460b87da1d1a2f0c2cb18c90f46143828b07a2182c33783010de22eba1e8c2870516178457082fb17aa0f445de46f187a22ea2337c28705120a2c567460b86260be430545e1850e0a2c64083d118cd07761f685e10c320f8422b844d0cde0fbc385870f0e0e13ec57082d50e0227ec69886f703ba1bc2337c01b002a006400783ef0c3d182e143828905162ee41e88bc28bc30fbc386450793ea1cd21fac3f50e1908ee1438dfd0be60a2414583d7029a0cdc0a285ed08422a94071856113ee108c38a87090dea1c0c38687070e02284c305845d067a0b54387859d1b4219bc2f085070dee08ec65b4715851627dc25184970e2a100c389873508ba155c09483c88e2b0a1c6fe85f305120a2c1eb814d066e05142f6842113ee0f7439c87470e2a1d14398816508ba1cb43a686b90d061f42098c9f71545045e0b2860508460a2414580c71be21cec08b871f0e52040c2cf86451b1e0c340984aed9b022e243264aeb822e1192572c3fb0a410f861f783e10e052b861438289051632741e88c8e95ab2b5439a8adb93ea1c0a56ac3df07ca1c222ddc5370b752b3e63683d118c12b0e1f78708955f0f9c25184970942127420085208e5b0fdc0b289f508ba1cb43a6833d1b252a96143828b13ee0f7437d84050e392a8e1fd83f90e1929b639c84050e0504760ae8105023929862ce86070b75295e251849709421274290873b0e82292e2ce8a6c943b04a450e4a3b8ada3672512c56d044d287600d800f01b1286e0d68198942f0f242e683c6942b17b42f18594942711cc3804a0b8946125c1458557078927ee28882870512023419b49f78ad637f24fac40307d627d439c856b0e6527d61f58dfd0e6527ce0468ccc93db374436f80bd01b914be2978388871f169c735838e8eff1dfc47846bd9ae21af40e949eb9cf60e3a12dc22b099a15dc12d49e9822a01b24eac15f085634d245acb25062629a221cc427088210e445a49cf858a00824dbc43f087223fa4d8c03d1a0126be0b88e0091a323940ed88d0935b10ec47a4751901207743a8477f83c61dfa3f9c9ad0fe5227e0f0889e8fe71fcc3d949ad83c2078c3be47f583be1fd24c5cde7100a033441c48af915e205a4c0c5e30a6925d62b6895f8c2a1662469cd711c56073a45dc1e103be1f2a375c4930dd51de63bc81d91129208610e80c10d911f663ec8239104122ce1fb8a0e915f077c3b3489f8ea2078c40b487986fe21d607684bc90e3149c1c7485f80d213e2422c5470a9a1292410c23110711fce0ef88e48fd71e240f081df0fe51fa63f081df11f51f9e1bf83c88fb3257c12088448d4b2ff41d58bf68d23) (q (ReplayFast.packedGroup 6 0x15f60ae8241025914e617582e909ee1072022c1570e22080a000c001008914c60008716890b000473e447b800227aa23cc0010a7111de000848481d70004075438b80020e2a23ac0010c69118e000892a87d3000473d43a7800239da1bcc00115710dce0008c2086df000474042c180020b021b6c00110d10cce000853085ff000432340bf800202fa16bc0010df900de0008036852f00044e34295800233d2142c0010df509560008cda8433000437b42038002335a0f6c00119a1070e00085fe82af00040ab417982ba39bc69c417782ee05e447c83eb11ed05e61fb8e3082ef204440983df102905563878594812f000402282a4804f232439d400180020afc00082ad00020de4013847b15362bfc23a847b06bd0006013800108f211ec68c8ad9012e05461f384011069040624d849509cd03e608289d4814f126c2ad4097800211d423c847b12e20a4c4bd40278e8e0542000c0270002025c2fc8155036a193c57888bf03a2356a013c001012e17e40aa8027036e12d40e881810012355c51882c7152d009e04b800102ee17a42fa8a4f0b2222fc05381a904aa08640bc4001830605542fc81d30202025c39e81a1000203ec07c81ed012e1cf40bb8027036e204440483c9038e373c554410183da060c0aa85f903a605dc04b85e908ea11e42fa8101038606d43278a4f0b22080c0d181c711ba23641f488d68387025c39e8177004e070c199847508f211dc51a8cf11c99040604b873d02ee009c2f484790bea11dc0808a2914e2296c0da864f19e2293c2c883c90afa068c47e41018202080e04b873d02ee009c2f484790bea11dc5548a3319e206d432783c9149e16440d1836e8203025c39e8001004604640bb802702020f241b58dcf0e721ab439f410183860ccc23a8477020107b604b873d02ee009c23c847703da2b246788b1e83db025c39e8001004e0e9c1dd873882f3009c15e8a3482a30544527836d14860b1c56c4177812e11d423c8151149e16344354151858a17da0a1c06102ee00c414b40f985a2293a057c58d015706dc12b4027804e025e04b8a4f01f2193c51c836d05762b2a04bc4d50bd211d423c85f50b3221aa013c0af0286293c16b8201015605e42fc815502a206d42ee8d4903a22aec57d849114e2187c030827f004e37745538b09038e068c01a809682a302bc0a18a4f05a20b1451f41438402079c2fc81550c9e12d40db818103a200243a4820303860ccc0a885f50b9a16342ab825509363562057c0f9015e29f4000c0010bf205540a1864f036e28b43e981d114ee295404f81c7034202543bd40af82f203e40e1833305fe0a5439e8acd050a02bc32787d114722b4c5498a5f155a00c400f8061052d05260048d6e81f3050c11781490c9e05540a885f508c6027c0f6822901f228b452a80ff012a07fa07cc151045e17d411481490c9e07f452d8a35012a03e40ffc2310ead07b60a484b50bfa17e42f881550bd207fc39481ad03d907fe0ff8529028605243278155013e054411784750bea11ec11581f900261d241b987d50e822bfa231c1ff0386118c199420394a62bec1588b0883ff054411785f503fe060c11585e90b2a211a0ffc14903860ccc3f4820303fe1f4c3e88a8f016a04a468647d3896a17e40aa87d314e91fa60a484b50bf2055455387d3835a131c0f6c181001207440cb414983da08bc2fa8151030608ac2f481488fa312d40d68cf28e9311e423d87488eff131c50d4749898a0aa23a3c2bb055a28fa3a2c4c709cd1d0615d82b314911cf62b782948bef0ae423c847b15b20b4468c8a3e86df11d423c836f11f90dce23a847b06cd0dc62c685588387070c13983730e8e11dc39e41c386e2108c2f885e903861d243a0437186e611d423b87450bee1d1c1f483708e8b1d1c1b9847704e6370c1f487448e8f0dcc23a85f902aa1d1a3a6c93503b627623a4c54f0b9d1d1e4ec81d103b624d23a2cd9113c510a647a842911d91d0e676885107ee26ea3a0c37308ea11dc39d89dd13a210dc455473b8e7622c421488a88e7f2b1c1008b288e7b370c1f5885b0852214a39dc42b0886275a0e1c37308ee070c212c425087a26f2212c8a9084a229239ccae71b9e2afa1b9c37315ee0c545324373861e0c4453741c388ea11dc0e188b7115610b446241c388ea11dc0e184a1137d0dc61b983708ca3144423d827b0ca11cd6121853b09f612e2091c607089601bc0914733887e362a390cb2310ed15be25a872087af15bc07683d68e6315ac2ca46a1886e1a82397c2ad177516a62d483870e491a26259855c808b0114344472d887e0cc2395c71102551ca60c18d21098e07b2391c35113511a860828bcd0d4233da390c1b719e515be1ea88770ade07e238fc44913b90056219850500291c7630184fb1afd1c6e2f985e70b251c662268489027a024a38bc4c918a1003e00788448caf003c32b4555801e155214dc00f053516b600785ac8e2b003c4dc4713801e39ca388c00f13091c3e0078e708e1b003c62c470b801e261a254c00f09511c260078da48e0f003c6d34705801e366a381c00f14191c060078d148dfb003c6af46d5801e1b5237dc00f19f11be60078c6a8def003c66946f5801e330a378c00f1989157e007855e803b003c00e44a5801e129224bc67d0cf219b43348496810b0c9417a80848d2b) (ReplayFast.packedGroup 6 0x1334115448793d610041f7890088ab15c411342478482115211bc23f048e08dc41742858b12160c14283a70d110eb616382ad16c504c605c81fa822f32d408b83ad02610ea66cf8724860f0ea418343098d9a121c1848c85061a2ec2250c4a1116d21164f4801c901b033406587fc8b5b19042be4111822222ea20ec5ad08390ee613c80b91af10e862f989ba83db12446a1407b80f6354a0eace3903c2075441440b98172290a06fc1ed01bd099632783a1130a0e8402e8265049d0e963e9851c874327dc12b89b114690e761d2839d07720e82318c6190c611156118880c86ef043c22a4265961629540158d4906ee1bd424a826485ef24944684135987e04d452782f71739115622a8cc690132024422830106262fc2459c8b31ac910e64c1883907d625f2132c09d013609e42b6843904ca28b2505c10515d91dde1e483cd0eee103c6ec40bd817a02e450581f694cb1b1417647258e4a09d252fc4511b2d296e6f38864924b078449247518ea2205a518c833048e23824c2c02b0dca26146a4465b8cb60f32506c55d0fa338341d346c589ea1f422ffc5ff0d8a0dba31cc4f10c7124960ea892493ef283451889f694af235c127419986de066252ac9b100561b941594a53816a371a527cc3f173528d651a8c47055a313251ac2b9058a30f247bc6190b2121f647b81e110f923ce1c686ce891f29fc124848e89cf126424984e6917b277c0f088f290ab28d445e8854916722cc71f887291670f94459417783c205da502ce431c250f5646584d9111105d61ed83d501da05d20e9c70103a5278e2f685ef09a523de43e81d511291fa61e683c9089a0e423a1c5f304591a5e47b874313920f9442a40678cbe1a5c033438f8b460e3a38ec4330e39195e24986568d5b0094356472983061ca21c7c5ed071d1a9621d8a05116d0ea61d489e2860f1fa4352430386060c1a4f1c3af13c5192e0ac864a88732c1421c4a4b820636024aec6f504510ede0168cb887430e841db8c828617193c050430392ba0c0c1854a49843a21aa50bc26f0dbe285a523c2430482219a522c2bb1879276e0f48103092d0ad615a840113b5257662d8c41061e315a185c30b1735210e1f483d8906f257441b82311085257611c824112b9290e05e8156804f009c6c5434b869626a237dc6fb030101d600b811500e928fe5b0831316d50c1e1838c44940b111c2258a049473058c41dc60710751806300853b0b01230640183ef118122f61f789c888fb1bc41ec43bb87762cd417c8b3c87770c4c17d8b84874b0e941dd8d37073910ee23e88bd087502fe05f847a887711b421d843d116128d61f3840110a128ce2b5895e8dff1bfc5e04a31849637d2516c09d0136055a514c70f1cd5287603582e885e70bcc5b84a1b874e36e2394c0710e51274636389d0942714c44b849d19646365415047218e4208724dfc14500da1bd239cc4270882221a1a2c43f068910e613c86f5003a055c05e822c806f00dc39c4431884a27444df84311155109621c84248bc3242421a8888868b112c44442b3868a34ec15985e0941b08fc1248042870f15cc26943079792315c1838ba081bb0e1c06e4a0b84ee055a024c04900390bc617582f093fb00440c949fb8dfe08724fbc80b0486206207ac56b01e927d60078ab0915315c411448479152211a4f5c81507ce204a4c5c98b1305254e2b8822c904f15dc435445f904e117c4a9488f911e1fe4066881c915f12cc2e184628b5709ac2d588ae93c71fa460649d7874e0fa41e449d58be6179c2ca45af8b5616bc2aa441b88360a124e3c4c51cfd26f62d5826a937717b44dd42b198922dac1588c4e8b271c3c2c844cf899e164c2b6819a937713e42b849b99bc235ca4c5c873018e232a4c3c5b116a9261625b8596926b04440ab80b904d51d1e00887468c97031c3254333926a0cca0a0c14102a6027a4bdcde7131621924b9c3a719fd25c600082a6926b088410d81bc925717b4133822c924f14e417e48698b8a21a247ec5ed04ce08a247bc743137d236e00082a291af18541b748c99036100448941998e5206621ebc59b07ad0ede1db839c87770e741dd83a48f471d5411c87a28e5f1cbc5d482b917651cbe162872e917f1f343ad849d0f7122ee0f9826b115f16bc25248a9978a03f459548a786c60f4244fc0bf071921a62e581c2908f2f1459748459b963002404cb91172e0be45c947e987620ecc1d68c868aeb14c415242af855e2fe45a582b117fd0abe2ba82c9055e2d122bacb43057a2fba2b8c5750ae212923e9c50f0a160a6c55847d189ee070a3bac5850b16070a3a4cdef05a20ae45994747802e03d23a0c2ff024e049439c423b96b21d0411d8b5a8e830abc1588b5c8e7f32ec5bf473d8e1e164a39dc5ed0bc6164a35ec03d008e1af239cc0f502ad1c5e38782848dfb0e9c25246fb801a0cca37bc0b50039191e32386f70eaa03343a746f78192032c3b846478ebe1eac06387748c73344431c46358df2173a30fc06b02ad055614d815486670ccc0fc45ff89ee0bba068c02301a22a7a2fec115022200722fcc01f151117de11c824b133117d61268d668be3021c03e83668bd3185c4b9441387a6104420981c300022eaa1dac3211a810e8e1ec80ed01bd0e7e0148202873b0e8c1ce8c09076a2fd21cec39d073e2ff21d1c3a31819))))) (q (q (q (ReplayFast.packedGroup 6 0x524126857b035205f46868d29015221e472480b7004e172c2da8a290a0213b442a873f04e20af411d843d0626001c28f85430da21b4c35186c30d3a0944019811088130e840118a6700be09340b88619125216447248567197a38b21dbc5e513010e8605080230742017c129826d0d1a22040d483b714250e860778a6700460e8420481a91a52292412944098582284403e80d48743008c0d4817d07410e9646082528743299c077817102ae01f403f80d51a5202dc226862f04a60e841164023836e008a1c1c9c3080a213a052c17101060d74052432f9406140c4354027804e09d2169c4c917a10a06286886f14e5030e2b584088047008c53380c302da108453a421b877603ec404411185722d4a01ac1c7006a0cba061c02301de299c0d480c302e2376c04f827500fa01fc0be817b003a294c3f381111c5a14bc4f140c380460f2453381a9045e030c1268e490b3638b41d283cd08460f2473584530c1615ac2b4839100260a9c050833910aa362c1388cc9057a0abc00382011c4e10e2061c02307920f340778a670352094c14080c304ea05f40bd892b070609ac051821a81870f3407780c30a3a21a40fbc577143d030e2f98a170459009e39c82528047299c0118cc7142202840be817b0e0a009c7248ab101862464228862f09f1030e0b68a7480f732a45004027835229c2011c1a9045e29f41268ab10a3a2ac472480a101de299c047817d02f6009c0b8835d0c32246404f82cd0b22126424f84f90e0a15ac710891b0c5e1b3c06185e903ee096466482af1baa296c27d8022804f3924050833901de299c03d82751c5a166c25e86cf066a22cc0138ca880f737245588e4906721854204860b1cce164c2b5842309f20b4c48d84610d9e0b7c4598e331b161a044a089e50d3e01ea53eca0302e2027c0d4817b0e0a29c636d882104a515e61e984cd0a5615e22c0c5d90b0114c638087748a0314c4153446b843a365415443bb877629c2140c5cb0c3500ce12882810066140427e8515176611ac612450180660a045da8c2708d7007c235425198ca094463344ad89e21402255ce171cb1129e2898e0e887b12ac25384ad1915029e24880a682bf10f40af4a779716068460c4501895a140466f8cdc935b06546db83d08e93120430d4417882e287231cc9ad060231c2297c14114ce14ba011c749055e008c11d87490c721cfa53aca75014119be6cf866e91d305e44744a759c52027a539c43514310bce1798b7694e32ddc5b8830116610dfe00b837f08f90f5e43b83d694df06246b84125824a0362536cd0904e9295622d805e92bf1c3c4af4a4f90ae1d6e0f1875a933f167c2ce899e868b0d14446844112250a2e14580428a1b21bc46541dd8622077206ec11301b90b2e28682ca8667179419946fb9b5e1bea457c5c9115d050e00f81429473090451c46f1828a053437840d581ae035400e4a4583122f021a4c3490085089611382250bca233a521c7cd03c6277a40ec19104550d26125881c8517092c3fd415392d6078c3d3413f85160d22085c13f02a501b6085806c8f9f1f3c0f189e094832bac13a403f998227cc01f47f58ee211043d846a186d61a823c5c78b0fea245a0ddc1bb04c928fe0068a8d09362a52509c21d0db51f5e0a48d7a8677003468f4267869a0cec1a787d68437086c13381c287c31b841f049eb84da1b7a46dc1b504c9188e0d782648a5f188c46d415182a214ba4e8c6171a7927360408cad1621271e27f8544937f08744e8441f878a107c1c847f195061fc227fccad09fd23167308089011a0a8a0f9c6d503e6148227fc8c5008e1244659445f88be13fc1ff882a93771c1442249b1877e14d220fc41f07990e0e36a83830a4314840e649538346069c5ab492390ca078c3af40b7879a0f1405b8d0c923318642c948f582e23902218c1e31305091e06b8246885b2c0c3648544884b10942168430918b32b402386d51cb60732460cd291a1a02c4116419b833609340cb48018dd6254c12947399c9209aa19bc1cf0daa07342f985ef0a4202d45d342bf87de27320cac2bf032a0b141688b72832b0afc63c82c7170d064e460840107ce200201fcb230326065401f83368bc3314c2cd83c6870f1ce42f042cd9c8a0d8a165c299070d0afe16682bf05962dd2440c00b1b751bc603686f08a5f248c0ed8982890b169c29741f783ea12140fb80b906523832352c0131529128648c891688931284224844711e912864468445110110c621284a1086110b6218842d088e2312236c6a508d902f605e81f8935b0bec1898ca0857b2c7464b8c69057a322a4c2c8ef135a23aa0a9c14702a6284a349c0950d25219e0008157012e021c00e4475816a11d242cc867048620ca0ffc1ff0f450a1e15082a3093229ca138c27116760b145984271858e0b445d9423d850e08f413843f987f60fe442c408b81160a9a492ca3f165d0a1e623828716c124061008c2a917713c45204311829a26fa187c8bb061e0c441898c5c861f2e941878ba091bf20dc0a888d188020f9c420c231108122ee6248c45062a2e6a426ca25046d210e0ee82368e2b271c252871510850e261f48388875b0eb45228b60848f03543834237846e091c46f482f90ae0d263ad83491099162602385888e4b0b445b746cd942a399a363cd0f18bd16265e082a10d8e) (ReplayFast.packedGroup 6 0x1b40c680c7023a02ec04c873704ea06fe0bd81f2831b22b40f187728133047405d8189011a06340c1806d0f9e293c5a0827517be02641fa81cb117e06fc0d6859683972d0404a8b8e837f02ec12c811d031a071414d84ed037e196442386330bf102661c9809880db047405d801b04e61f3c03681cb031206340a9808d048e0bfc1fa80998a7e026217fc0bb0036293c065824707e9026605d8b410d1a15645f6809917ce0bfc5f582c917c50bfe0108ac10509091e12380bb003632b41b14247823a02ec0e581890036091c0c188bf011a1b1a123cd990176006c08e81cb031202340e580bb003604740d68cad06ca1b1c28c87ca8397047412380bb037a35c400d81ca848f02ec08e817b00261482036c0bb0036047403681bd017635c40e68089039718ec453408d8fb210e43ad406d804202ec08e801b00da072c0bd8707016236cc0c5871111021bdc0d6817d031a06240c1827305fe04a40468539048e13e409d873b0811091e2528247076e1cf4204c61d117e14f45b642478042156429183a70c320f6434b41cb8042062c0e5817b11020bfc00e406d823a02ec0c58713048e0354288806d010a0e040be870087eb27040f187c2823b11bc08e857b05690cf62218d8a823b0474712843c823b22f408e833d04ca10a4258846f095e145402f8469081222ac452843b07ea21ba204c469081221bc236843b0e3d14560f088568963099400d80ba895f0cf405d87d31a9511be19e826511ea02ea214c33d04ca02ec47a833d101e23bc214846f07ee23aa237c7d30175047608e843d867a10a66a580ba823b22f405d850b0a1e27d208cc11900be102c29e811c88170464204884f101a20c2204c0c70192259a08ec5590d1902ee21e811d03b6215c05d83ef139502ee05d8429023a076c42b816312d612c414889c104e622b41fb874d04de05c41cc8279134217a44cb867513a50a4630a854f076102ee214811d03b6215c4b584b113c2193433e86810c821a7c20489cb01761d3420088568177215c0b88619135e0e6413c8d3d067226d44cb831f01ca0a441708e630176053404f804b0c9e15f474488ad077a32544384409823a076c1f78856876300842b58e6d0b2a193c0114287801a07bc4ae427f8042283213dc0210c32188439887d10d1109e612686fe823b247c214881f02c624dc308824104fa1a0432484010e9a186408e41a78846397a08ec81f07f634f44988423089a11644998891018e04720d1c02106da1ca40de419d86420a1a088c3af07621a32012c19d04ca09ec13c8025034e09fc20481a30222145418988bb169d102613f8b53034e09e413d81110d5e1a1c351869d16b909fe163827a834f09ec0ce8409034e06841d8827f17b9102613d840908160ec45a5440b833a09fa204c27b033a068c1d88b3f04ff35141d786c284f709ec0d381a1182d09ee5ba81a316a109e65cc8b3b03462cb20e9c1a90a86060208fc10103a60e52068cc990646113c1af40ad886e1674082815d0d0219ec32486770d4e047408f8d4f0816102468e80ad01a109de2c085b883d71634727414380421b4c0de41418fee033440540719b0e23344014021939e008413b80710282050c13c827b039218241c28a5d14f62aac56880cb018e1ab20a1c1b71b7901c613b8141145e008413f827904f615bc327878f039207ac43f823100e22af45558143146d083e2ca84e283d701c41078a588283193c0a0414383d6050a13bc02114d200940388277116a2c9455b84af0d3a196435186330d82371431e846e90ff01c45268ac488f70b445bb440f881e326423d486f9816069c5a44639820605e418a811a8b0317442c042f98c720c0417c8bb28c7318e45e3485984ee24d21bfc00d06fd20d630b88348ae7093413242518ae60942043c0871cd1045608a826a90030b6c400428589660a12199c5f3066521362a78e66908b05c4420c44d1cbd20d62d3894890570b3c00e45698ad216623f4c023049d1f9e04087028e73184430389e08a2f0e4c47944dd89ba06f204cc51701311a561908a228d1b1a345a682c717f910b60e2842c8d1b193c60782c517f91a2e14c82e08c6f142c34644298c6e078c3454427884e244c21988ee884f109c21441258166049230fc02304ad02d605a86951ae902e605c861f108a04c230fc0b9043e187c00e47058e0a37cc43f4705818e385237ec37b089a367a372c1b70dc91b4e0da80228da31b445c682c516f11b4616382d119151b0e4a98a9888f7299400b847a813302643e546a5805a36ca346c5a509f10d261a48243048220aa305c859148e092c02145cb8c9e28422dec0a7096e1bf22c9c5cf0b2616942d185548b271cec2e743678aca0d9a2a1c49509221a94546452f8b36367c6be451f8db61476702821c81eb0dbc07a450d99920eec15d82c718c20c045d4450384ca0282264c45b15bd0efe1df8db2897f089c29484a488c321344fb445f908220d221ece1f080a38ea21cc2390482256201ac4bf0069102630385bc870b0e140e443db889a0dec38c84890bda37921d0c1af1ae10af64eb87e884a30a641ed423b858a0b1c5be41d7995a27f41764111954229da054c90508be075c6514027964626fa011c0230ade009a019ce491ccd009e013816d14ea009c1d080230252365a013c4090742008c533805f0726)) (q (ReplayFast.packedGroup 6 0x28441d08d5480ef012c6cc83fb138901b6139804a80cf026403b804b023a02ec0408a11036a01e2025c067011e038c04c88a1133601b40258cf680db038c04c84390159012e056808f01c60264450815900ce266c036811d017619f434086410cce1924074898d1a9617cc2f3850f0a1610e44ac80c7009606fc4c7853f09d6082417f89928097023c071809912b22284056806d023a02ec6c289910afa0f940258089131d03a63248067011e038c04c899b00da228405680bb023a040c251898f1a96179c0df83ef1321038e036811d0176058407180ad011e26641f8899081c702b4047806700da047405d80ed01d2038c5428189114226644ac81190806192c4ca86fd1325038e071811d0176228c4d1898d19ee062410e867d03ce199c4b180c703c903a6047806d023a02ec0748161114103a607680ad01c6023c074806c81db019c09b896e81d3040c08e80bb19ee1a0432484a3195a352c54285f30bce143c0c48999131e100c4ca871913261a8407840e3823a02ec1178a450bed02b6047806d023a02ec0b0883c811f01b40338739011e047405d818d0ffa216c0ae8831046236b4076867d0d022124333866d0c92352c54285f30bce060c074885103a20e4c0df83470ac602b410b885301c6024a0e8c8310816213c29f84eb04120bfc42941bf81020a241d840898042020414487e90111063605d811d00da08e4033873902c609f433e866d04ea04ce6a58a850bde060c10881e704d61c3453340678266083405d811d00da09bc2da818d00ce25ac418896302ba184421c827d0cfa19b40df8183093a03a4021896903660a44205805f12ce1a341d58178837f2a1405d418d841a02ec3fe88ad114622640b184391c6607a433e866d0422060c542413381760474036813302c30624542413384de2634450883d02662562036c18d00da054a09bc067116101b603385b500da047405d8275035205f40df40e782c21ef2033c13701ce019c13789a3080a212209bc067023a02ec4d287cf150a07440c4899a81cf019c0738137134a1f3c0e8c0bb046205746a58a8513c2216c2f781831c66039433e86410cda15f4108804b03ce299c1354137813202ec30a8137036609bc01080bb01022684424815d046238cc072867d0c8219b42be8cb700961fa42ca41b38a9a151c3f34137826e09bc0b0c1e3134104de13787bc81cf02644c6826f133501de03b87b880cf374c03380e7013220f4099c0e70132047403b87b9132e1844063843902f2108c4e8899507ee0fac4c782911321039e0738133080a2662099c61d04b2047405d81890a3a0afc063860d07e205e44e5842303c61f1420189d11391039e08e80bb107a06245428a4e80cf039c0ae8231027203b40f48103017607140b081b30f9a158c3a58dbf1b5604cc09b86810cf2060c2ed85a10d3e19a46b887c704ba1f04033831d039e0ce43ea83e1091506ce081816103d202ec0e2808f03661a0433c84970d3e19a409b825d1aee098403385d90bb632b41098183039e07341f0814703c6274c4da8c930faa0c720d9c139017636fc1a3416183d219ac32e86730cf209842e8827c827307a4081813881cf07a408180e700da03b409cc159018e03941198497027208542e9827c827307a43358665040903b60f481030176215c0ae82311c6619f433c866d0cd209842ec8a850306084a073c021041a02ec07380ed0272293a076c0bb0a9a151c3f38a4e81cf008411781e9041a040c12c80bb018e039424b80e701da170c2a685470a6103b601080bb045e03b409cc7e90c462a12076c15904b203b40268091145629e419d81f481db38cc3e540e79aea008408e805f0a9e000c30a80bb0ca60c9431b80e709be13842aa858708361be44d840e781760474001805f0a9e185432983250c6e05f45144099823a17d405d408d906208c441e4079804202ec0368081023a01e45088d1b1aaa015c3858a2d0a221c1c076885480f302ec03681610102284468d85cb06ba1af403c8439146901e641e8831046228d2036c06d02a501de0f1899680db01e4036826f0f9e09b40c6816702c2023405d80770a16143c2f385f3149e04740f18e3301ce1ee433e86410db215f4025809900be022445f87cd0306158c6b0860081131664270815480f301b4137873904da06340b0808d149e1f2c4cb80791b5a039402585ad0cf901b60b080770bce17cc527811d00da02240c181b30272265c24e859913bd04e60f1811d00da02240d9818302c201dc2f385f30b3222fa036c16100da01e409c408981760734044811d037213720b0c0bb1ace047203bc11d0176359c52780bb011a01dc0b087cb0f721ef40b182471c6505860e882730f9e01dc0468a4f02c2078c05d8997134233ec123c1e90cfa19b46b4821083a301dc0468a4f031a031c09c81e3132e2684072810303d2024424b85d71b5904e60c68167011a293c3e580e70f721ef44ed8e3280ef023452780bb04da074465681cf02ce063403b8183048e01e43e580e70f721f0471984730cfa1a0409c866d020a08443e382ff83ce261a123c1ab0239039e08e80bb01ca039c3dc8a450f8901e6036818d149e09040f180c702ce047405d8cad1ace26d44cb847300f2039404889a104de1ce404c8dad00be1a04363813906ca04144e981cb930e11342974099949e) (q (ReplayFast.packedGroup 6 0x2f8c12482c7168109263278be3058a2faa107c6e111a507ae29f868c83af0bc40254099973e012a01fc1d7007d020e124824b1035003e7128375001e07aa014c12f03b6223a007c155001e14241af400f8bde179c72784b302aa13042f9829b001e129429380830052083c3f78a9c8053017c0b680288107020c0408098841f13043278e4f096612940078a67198e29b20f5c4c10bce17cc32780230e6e083a0aac15502e20d742f385f30c9e39042538e2f004616520aac17106ba13042f3864f096607ac727848905420d540aa84f505810d561ae81710bce12243278e411c1a1a42150c5e7054a0a846028013077a056443842e384120b8c30c835e868f10fc4844119878a046420f433383522c8a18ac315058e0b145c5431588f6322214fc4cd053e0dfc00e430186420b8c6c642fb87f20e0a16cc2d9058e0aec5f742d996860ab45a242439a4a012a0fdc1e312c901b62e685c303f621342a685290b92090c1b784a904de01b414841fb83f6090e137862c83f707ec12185530db5090e294855b04de2ad450b41fb8d9209bc36f406d8b9a172429481fb13da01b2048c80704861fea036c01705de17fc249806c803f007c04842b98b92170c0444217815a085a0c1c6150b2503de656808481c712cc039c4c509c5007e1b5801f02f2038c07b835500e6007a07bc36b003e012c17d8313161d01de1ed85e500ed000620b87db09061204000818281c7007c1628b2680ef178c03b401f86d6007c18a8ae8803f007c57a40d3836a342a04bc321007a0cca00fc36b08e60d1c00f8a3d012e2b7418082d909de1afc36080f6812f034c3ed835f06c6120413280550572060c56b401f803e0b44577401f81a6007c56e84170fb60d7c24184810576038c04b8ad681ef193c07b8aee803f11cc00f8692868f0dac1a3830100950d1e1a380d2862b2bd418a804a86db00b46da407b813e071403d436b94c60b1453582c70c9e289a1aac0d3058a1584163864f0b7d0d1e1908ad705730ae415d8aef0c9e28f2180c30106262b72039c2ad160e01cc1638a50867f1864398433386be1f6c2408182865308dc0c389f6864b0be468b42ff85f2329a099c13304320ca41b1410d857a0a84076810d0b650b5e4f3896d13fd0afe5f782b917f108ee11d82be8583143402542bf857e0aec15c8b74857f1c9463242bd80020a8a14ac445195d062e5028355038a062a13ec09f0f2909ee1b58da8847314ec063868c8463000431d409f813e062c50241a7884627420c5c09f04ca23d40c581a68367218c24688b6831707840c541a7813e235413281a711ea23e20d3c8eb0102099450888831022058c47d861106a2110474286b90d0609f412088e0831721942008a00825f062c41f82311065027e04f81a7025e06ac00d418b848208e44ad412f834e06ac04f81a7031606243bf809f034e04bc0d48597036609ea148c2fd009509ee040817d0e0614a4292827794ce38b20d3ca85013d04be04f812f140505e6189804a813f09ec14a894102e2027c4a1861110462484120893105220af444980c704ee3754137892d034e05e213bc241097214dc7448276857b09ec14a89411286208c0b182411c6624c433d86a70c32116c4a3871d192a24fa14ac82302c6250c49082411c661a0435a893106a226a4396889304e63752148c9430c22208c27d894704e6224c4908241018e18e4137892c84f725142028822813f208c04f827b0802250213dc8231242090432784d512861844052845b1276224c4988505018e36b419f867f0d5209bc28d86391259027e327809f06e2008a04fc8230c9e027c2008941014a09ec13bc3ef1279027e4118921128e193433d86a70cfa1b6412084d5128618444a28deb052209da014c0df0052027a002c977000a281a148c4fb12610a2644188f9067a23fa010c021081d0a1601087e884f300846ef40df8042037a05cc02101710986010861e84bb00842de425980421b4a011c021004509560108500848f008415e4233804211d210ec0210e2908660108388842f008450d42158042219a109c021050904c6010813084230084532420d8042227a104c0210d89081601087d0833300840cc40bf804202fa101c021145900de010803683eb008443441e5804222ba0e8c02112e1070e0108972837f0084199418d80421d020c1c0210ae90586010877482b30084209415780421c5a022c0210089054e010839e812f008404b40018042000209bc02108f104ce010838a823b0084231411980420fa2078c021074d03b6010837881d300841b940e780420b02071c02106d9037601082d68177008414a40ad8042095204cc0210431023e0108202811300840e140798042055a03bc09306f6391a036c0171aba156c06e82ee80cf0e6413c404b8176019c08e804b00f201b45218405149d019e025811d017601dc0368077045e019c0258a4f02a6058c32687cf08b638cc48e89d880ef01e4025406780ce012c08e80bb00f2293c036c081036a2842033c02100ce19ec353867d0cda199c025811d017603940368607011e01e403b808102da28442e58133011232dc02a805708ee1cac211845111ee267c2dd407787ea054c065853f00ee0822047c04b1b32047405d8079011210044ec81e30f9101de02581e904da039a036c06d00ee10044ee40898102) (ReplayFast.packedGroup 6 0x342c01b827482a70994053809b013a193c6cc81b504ea342c3188036814f0994053854f0136027413981530c9e06d401d85cd00da28941138499041a0a4434a8a35022e04ba106c5470a9e28cc1064227814e09940da854d0c9e257a084c1db0211029e13281b5014e154c143803b0b9a0bec4b08341044d0bee187804a814f029c6ae826500aa027450186db06ba17a454883d713f60bec173896104a63492179c2f317360b1c59742f3861e2e7c62a8001075907ae19083ac8197032c0f5428b946208fc1208810848b044463e83b317e502461458091048a102216dc2db0dd60bca1a5c0af0695032670d80c90196226a1a5c13901f6092218fc3730b4a02b2083c4b3020e138a179c45512c10b6602587f1089607ea16bc5e91b9907662598dfe8273249402540298052017c16c412d9a5a165208dcb831c0e0bca033c3e10fbd00160c583870272019c2da812d000a156402f897b0d19019e09c8a070c1a019c3f0812d117228244bd826f134e040c08d4139825a0764504835910ca04b445c824d12ee267409c826f134d0766432812d1172019c3f089770246012a096c86512ee019c1aa80830fc209cc504864d0cf219ec33486a707de10040ec89f9140209f46f1816f04e6282403386190ad631cc7008e5f192a26741b1842313fe14445308d77011214dc4d385af1c91019e1cd818b10ca058c1c3834b1412027c4bb864d0cfa1a04320869f08020fbc50089f9135e0e6403382d70672279c4ce88b9063e039415d812c85af012c04f8619135e0e6464a833905ad0e6e6f18864870f0e1c432434b90ca0d2c1c3c24112ed0d2e13988b900960d2c500861710ca378c1f78d3d1a2627e42e6856b1d1205540fa435980be25ec124435583be1f8208dc11b00de012a0f8c1f113790d1e07784bc868b017c323824886070c0c028804f0ebd0c0e3c0804d1021018e57885730922018a166c63f07de1822041c08305990ad628589d50a1e0a6a041cb8101060ad4181840b06890c0e22c845706050d16132834486070c0c4454345868a222c6cc848f04ae2d9a1a2c2b511e21e1c0378b388607245c47888e5056a1e1c0918816856b205c15a839e85ef05b40a3807d00fe035409542b5856a0b3647d83fb102d0ad64728b810c32205c6cc839b108a34f444589171216108c505415982b2093a041c08311e107ee0fd877883ab26cc49781d90f7d05060a0835906b621ca0a0c76706ae1d9201bc70d10b200da09ac1d510fa031c17b40a5889a029417441218e0a0502038c1350b9a0d042f286bb026a117403882b5084621ac1e989b9079203143088dad0d0219240908c5500022e7a09ac3410bca1aec18182b5059a0c8409a43038682179435d83028683179435d886b0aee2582192c4b509c5074e0e98009147d043e2198a608213223c13e40dd8e120ae2041c32504e6020c06e84450f15037619280dd0682108c4088d9708dd03761a280dd087e020c23940dd864a23246cc83870825020e04188c901060d1c1aa8325084610fc487810f02da0ddc08480dd03b6006c46c4083868a020c1d084a1088a12aa1d0c423064a05b472f408388460c940b680831cbe104a041c345010611140c54083868a23fc041857b051a13a412b8c46868b0c946cc8413068a0e1e202881a868b0c946cc841308660d14207846d00ee135c48143459b32104c20289f7102e0d341d0432587da069c1a28325111a10cc1c38886864b0fb40d3844b086a0c9448643ed834e1124441844b11fd0c960d38345064a0e1e3fb840707de10f2192c1a7068a112c40d840707de0c920d3c46108c6111c0d3838707da23e2239c78503c6243a1f6c36b1299069e0d383ec88db135c48543ed88c6111c1f6878103c623ea1f6c463086a11b4239807710260dac1f6841288e7118c21a846d06d611be202841288db1e0c0f1890a88c7118c3fb83fb1105118e230888907361db40f1888a88c3110420087f6887b221403b8886864b243403b8906820f07b426184c10571033e08388091a4a033c192443b908627da1b5c54f06d50a1e03682da817b005c14340b9817202f207ac0f5011110e611784608853078c4364131827a053409844139bee24442098914884f041435b441f887e1bba20dc605197d104e3c481db04ca23d446e440f881e205a1d0c3a11015103e26b88188817205c026878681bb2c2c06e429385263242000c32100020d7a046c43901191026120880687f3067c4c382ec87eb1d1436a43e9960608ea1f0c1e314010f760f18a0e846717b447e823304510f6e2a2823a876f1a3c5fd83b31919084e26f821286070c0c15a43098612012a1d8c549095202b21d5c90118950b461dd82d106490e9e023823a8297099402a814a874313ec301853b074e1b7428d85d907410e9e29d85df0bb61b5c30043a18d9616e21cfc40512290e3658683dc871712cc2714073896a01ca1c4c05f04910e0e404804a86f70dec0ed886486f7027c49143798c8e078c4bd42f58d0a287417482f510be01e203bc44d00ed0dce24c849309c50dc641c8a4507de25f21b5c6150ca50bfe17f804a868f109c476834712190d564c28341936e244c22288f88627295c12b413f905e04fc42e83410ecd0bc64f9835e82b321dc36481590a661c8432889fa85431ddc1c6424b972a2fcc1898c028493)))) (q (q (ReplayFast.packedGroup 6 0x8dc2f98e0b099610e2023c27300ae153c0078027008e15b42b5823702ee0d62023c2b900ad003e02b8065008e18542a78599001e084a023c06500ae009c02380e3018a327a023c065005e015c01381bd096e21ac0358361008e0c9c2bf80890b8e0a42062c02f01dd01ae0178e4a80cb015c01785e50bda068c03580c512c215dc1c58064818b01ac02b85e5005e17b40d18523004e0e2c43581bd0aee12dc3f38545047901ae01780570b0615ac032c3e90379015e02d802f00ca015c11780c501de01ac0648341045625e41f440c980ae019430e822f018a09cc6708bc11a5225e413787b50642033a062c065045e258430a873100f7009c46f406b80ca09cc02f822f005e09bc02b89610c1603bc0358d2d1c320e72035c06500ae258411789f71ace182c013806b0aee12ea035c0a303e9015e03585c500ca08bc013805711ae07d42b588de80d71854032822f02590196013802f0672019403d827300d609840628e670b4e10946c540c58672108c6c5407b84e6019419c8d8b084602da035cd8b08461b3458c4065809609cc013802f00ca01ec062898b00d6037c01180c906be003c193873f05f20f5426c88e3018e2052064c02f0191037e0358d2481a7009c07d8e3680d701ec06280650cb601ec0628065005e326403580c980460c4c2e283cc80f70194139802f00f609240018d25061e114c0f582e880f70194017826106d6008c139826f004e348c06f88cb13560a0450c8d390c861a6c3768cad13e101961398027005e034c02f80c9004609bc03d83b700ca037c4c1406584e6009c064802f01a6008c137807b00be1a342a080271a4607142da833901be21cc46589ab088e18e452581030ba2175432186690ce2098c2788cad09fa27c436086a30382197c032831c81bf18440f08889034e23a2069c05f0492032606481b2814f000411d40a5864208ea04fc3db0379027609a82488137201419e887a812f13ec025408d82da009c53a407982da009c0178a7480b7009c1af4057801e1c6a01ac2b51a9500a60b68a11028e04aa013c02700b605c41ae802f1622299c03e803502aa08c402b861900960bcc72f808d00f202943ed845106de00a43ec408d82e200bc1ae803514ce08c41604057805e299c0b8835d006a08c458883730c4a0b0201ac35d005e015c013803480af023411b809709d200bc1ae8171004e015c30c815506de13a472f87db0581025e046802706ba00bc11d8589046d0236046804a812b2da41628b60811b009c035c02f05e5009e0178027004602bc0b8835d00d6023411d406b80d600bc013802306ba094c4fd806d1c4501ae01780270046016c0b8835d0c32161472f806b011202541de8c0505c1025628982050a0e0b5c13f406b804618640b88e5f0b0a02bc71e8347077a1044510827e804f016c0b8835d04ae01ac04a81550176093c60d8877004e09a4118409584ae05c472f806b0c323a246fc83bd02b101ae04a806b005e08ea04ac17106ba00bc046ca67057901e63ed841705d2326431780790022005c07a406b84ae01ac422835d09ce053c173802f058101ae0b882571cbe18641ae802f009601ac0aa80bb029e1f6c286406b847603b415e8e3d08320434233405b82e200bc7204057829e076419f405383c2135c2094035874e06f2018c05b09fe01ac02d864f16e600c462081b70ade0ccc01a8bf3182a03ec0d0880a806301ac3278b7300ae069401880ff0ea100c6035864f16e6069463d81ad182a00c407f8bad19de308c04a869d0c56014a035c06b09fe016a035c08d18f631e402b81c9175a308c0358c4104821822035c1b503522dcc0c28c1480b701ac63182bb00b5023602b839480d70f440dc82b280b709945b94035815e31f42b78bf3175a31ec1008c3303a600d461140578142193c63c8265035630540a58c4118f62eb402d8c22806b305427880610a0602540d08035038e318c27f877a805f027404d826500ae00bc12c864f0b2e00ec0e680a3009602344b0806a811b2f041dc886b0db6023405b83c513d60892046c48108b2023c123406b84ca00bc12c864f061e28d404b8d2480ab0f243678037800a076c04f402f807600dc01780a704ca06d425b82db05f500de053802f19fe148c29282651c4612dc01d81b50ab20f0c16d80370e161084121886b012e05d201bc2750e1a38b2017c037014e00bc09d826500ae026c04e80df0cc6193c0da817d007639d4586870f097e149c078804b072e11c430c87d909f60b0a01bc02f014e198c01b804b04ca193c0da8a350d2a349201bc02f014e04ec3318265045e05f401d870f097e04ba017c2650c9e00bc43c856b0abe00dc03582e304060a6c07980551b3200ec165835e80ab0994053864f0a9209d40698074806f099402b86f107b20ef4148402f8aa215243f3826500aa015c04d809d02a600dc3858203005e0c4409b81b5048620dc046880901fa0f9c22f402f84ca1c2c101805501360274327802f01d60a6c08a81370e8e0ddc1764115849a06441c640eb84ca1c2c101802f09ee13d40b080eb0e8e15b417140eb84ca1c2c10180570dea05443278a3511a220da01bc5490aa20994053805500ae026c04e864f006e0934075856d161a342c2af82750e1a04544f48203017200bc26982e3094900de13281b504ca029c04d809d0c9e) (q (ReplayFast.packedGroup 6 0x1d6204cc00b0f31024e005876e8123002c3c6408d80161e82044c00b0f25021e005879a8103002c3ae407f80161daa03ec00b0fc901ee00587e280f3002c3ee407580161ea2038c00b0f6501ae005879680cb002c3d3405d80161dc202dc00b0ec90166005876080af002c3ab405580161da2024c00b0e9d00f6005879c8077002c1b1403980160d9201bc00b0f5d00d60058762805f0afc15682c517fd00ae015800b00b200f402e81b90566002c01d8d83001600ac02c803d007200bc73182cc805f002c3a94029807a002c6bd400980120da2013c0290c9e009a014cbad058e2cda013cbcf058a2eb2011c2c71759006e03780908027004c43c82a680170024050814b0132002470480a1029600ec18582b304b61f64005834d009500660888b7907662d0a00bc2c70061002e00480310016012c004864f001f0b14182400b814200260058009001e160c2b584c3003217b42f2802f002e042c1538a110292015200bc00b0012003c2c3802f075a002c007856d0ad601ea007c00b0bca002400785ed02fa0472007c4e90013002c2f6800f00f2006c0048023005a00a2004c035002e002c2f985ed0bca003c01381c3096e15ac0c0800903320094243401b802e002c2f985e5001e006c0e184b70ada1bea00dc0791a52005c00585f3005e008c2b68285046e006a011c079002e002c2f9825713ee006e1248d4b0269005e00585ed0bca009c01780170046050c0d1803702da284400d8a6700fe03a42678826806f00dc017800b0bda179400b80230346050c0be852d044206fc3f38660806f002c2f6800f005e09da014c0d9016638b200bc17d001617cc2f2800f005e148c0e180170fce15b404f4019803200bc01b82610052002c0138827005e15e44b0823c806f00a400c8035805e002c2b682850b2d00a600584c31c3a002c014856d0b3600bc533852b001e15540cf807904e900a600584c306490066017800f001614ac73a83c1077a00a453385f30bda17940e1856d0bc238b200bc58519fd002e017808d0015003624d84c71b81002e005800f004e00bc006801708d21fbc23284150112186c05380ad0cb5005e0068383002e00640058423006e04d401381e1006a10041474035804e0ce440a8d8b045e00d44fb4037804e372419c898b0106184c23f86b90d06362c682823f107100660068027005e00644c58037005e03bc00783391072026c402887b045e1f645408645030e0b3c42581ef02f626ea01bc21b0095006600c8017001a00bc07781db006e024c02583bb0436034c1f38824806f003c005802708c9006600b802f01de009c040817d0e060df446282f0802f002c007802708d10036005802d077e34a402f83c3000600341118535004e003c23280d906fe00bc077835f01520b7c00b822f065215542cb4017805a017c06c837f001a067401783ad005a000c02f80d900160dfc054800d004e1fbc111802f0176029a006c00b005a0efc013800f1481002e148800d005e299c077800f004e002c0b68a1104f204ac073807d05ee0bbc016801d0d4a16a41d48a03001e39d472485550dcd002e006802f14ce03bc007800b0922125400c817d096a09d401b80490e361cec6a5826b1a52015c176852f002e08aa02bc0111ad601d2024c02f00320a14533800d001612440be800f04ea05fc01389cd06be2a2c191805705da0fe433780c10a86012202bc02f01de00440018087032e015c1164037805e09844fb82fa802f2c8c00b4019896e002a00bc02f026a0aba005c0190936003c13a8017130e2a1c6cf80c10a5e16c4006802f01de00dc2ab800b049a2072005c00f0aae1574017818100160bac1d880a4806f367c24d802f006e060400582eb04a20a8201bc0231039005e00c800d001e009c176800b0006060400b832f005e008c533800f09be015c39d8e2c802f00341768003002e003c00c849b004e15741e3839100d60a641af4019801a00bc533800f094a29b4006802f14ce003c00c82750b5637ec69483ca8033003402f802f14ce003c01382750b5637ec19a8036801b00bc533800f004e0ce424c8493093e003411782910412186c2c5858f0fce008c671818119e60024663830703360094144400d8522003400c817b005e299c0cf805b05ca367c29780c11055016e24f800d003200bc533819f150e003c0bd805702760f1c2f08cf106021bfa02bc3cd006f14cc1ce8036808f076c0024019892612640178a6701de003c13a816d142209e409582f70d4a107417a8290801b124c6798493001e00bc014818104ea0034004849f092612640178a6701de067c3f38d6b03f1003e02b8019001e151c2a6805a801f003c02b80190b0a0ae200cc057001e01b4017825304ae011c00c818901de1d0a023c057008e003c12b825300da00bc05180651aba179412e4047801e095c129805700da00bc023806581de38d2023c00f00ae154c2a587e704a6009c0fb400f80ae09cc007804713ee019404e855300e2130c27240a9804e21aa038c065001e09cc02389f7013a00bc038823c80cb0194007804713ee09cc02b80dd013b017c1ac818b049207840904065801e011c4fb827300ae04d41c489f7004e04d412483c1000600b423e80a880b712a402d4047801e09cc02b854d0a9e151c02f80470e02027402b85470a9a011c380800f00da) (ReplayFast.packedGroup 6 0x8ea01fc6170b9e169441a8067007e017a033c617119e019a03cc61700f5019e033822900da185c2e78115003620d4299807d00f208a4036839d028e0a2c09c407d80ce08a40368617032201ee0be863480f320d430b8b0b04220a42033c56d0aee019a009c4db0025019e00d86da8073295400dc45700f2012c187806708ae09bc1558617091204f402580790a96154c013803b0952045c22d8961003600e467088a916060c7c397407980ce154c5788457015e01be013803b00d3012c05282fc80cf116c22b80b680bf00ec01340538b9e12141ce404d800a078c033402793de116c015804d0096017c01385eb076e09141d783b3061a2e42026c5cd1d15009e002834d00be014c002834d004e01bc3ff804d1949019e03d80d307e201e2029c12104950116066815e808306241074039944a115411282db08ae3572019c26f02e900c668385e7039d004e0298082802312cc08e400391b602bc11d803106da00b446d8011015e017c0a480d9016200cc00180dd008a0a8c19680e6800700441b6805f005a036405983c30006004c493804a8027004402f83c30062004c0f68e8d06420a42019c37d10ea33fa009c01100be00b425b80d9016200c41418013100100c625b802d0506004408b80310a9600cc01c84a90292036404780410df20374129861710420952020c4cd057100e60088149006200b40088039054a000c14f4039822e00b41418011055213341d24033822e00b41418011029a010469480d904a620846ca808b08d500c602f80118062035c1e08273015e236c14184b7002236640b781ed04a62004364814503a208ea008c8db015e039c0198d45096e00c406b828307820f0c033858b0b0a15241268209094a004406a829d00720c22008c01100d2049c0c6868b029e0c22033c27319fe1bac1c082ed0dc20b4c30d81c28067236c057823a806309cc2ac8585005a36d41d181291b2e00c4459803300fa0f940b9403387ee0f7c0c54031800a019c1bd83eb03c601e2011c06309d1007e08b80328037006c0794019822e165a00bc4df0ad1003e00c804b069e003c0118009002d003e025834f0032002400780308033006400f81170c2a20d405d89291566115c09e8d2d0b9e16442d28085023102ee139805f022e02ec025834f004e091403787fe817709cc02f8117106a18541bd83070d9e1714241813300963a242b5828d037602ec0108153064e1432011c64f0012329200cc01f04e6045c30a8a150e62173c00c80c308ae002c0048193009601bc01140c3822e18542ca8567142a173c4ea873104e6017c00f804b069e0dec08b86150d9e145c122891b0432044c64980088033045c2cb801f04e6030c02f864f00320612061c1170c2a16542b68a150b9e1cc42cb84570016002432788df16c9021630a84b50439007e0618401022e09bc04280f502ce03b4063801f067e0fbc078401f80c608bc126801f01ca03fa042c0c300c610040268273195a021406e80a1068600e40638181106e046c02f802d02aa03640928b6510f20af437282b2823709240da8b46810b045c0428e89118a047a042c117106a0212061c401009a09cc08b8161028620d41f78cad0186021601d804b0c9e021408d40c384e6045c06181e31185060603181170c2a15b4708416184e6078c4654117822e151c2a6858302c20ae208bc54d0332170c0c081170b9a065c2a3819b05721c0409a419b8be615ac387858509f206f418483b5047506660bd8062822f045c2a3854d02c31c040cb813587f603ba08bc19b03320584139854f00be17340cb8135071e045a0cdc54f042609920ccc54f146617340cb827300be04d42db8116832f170c30a81970a9e05841b78273025e06140a841978a9e151c2a6870101f906160f18004814310c405041158bc60612085c0630229028e051810a831710a402c407d87ba01f20c3c351083d06162f7823282ef15c425f417581ea04b429d80ea82db03cc0a8412b805608ea08fc03b05650406004819481f704ac120816c812b00ac0de40638216018c25a817480c702540808ab1039e018c07d4101812a02bc2ee80fb89fe08ea04ac111021a090408882650202047c12480fb0129047e6a2859702030dd432b810102ee17cc260811f096612fc14d823702ff017c0a5824882ef0dd40e741018202047e1ba89d5039d040613983750966040408f855d029a1c4c21d8265069604420bac10107e905ce0f1805a81cf0024073804b00620bfc164811a82e30d3c1a6807082a700ec0a98030828303bc0a1812d01ea08e4075400b801605020b6c00b03fd059e00581d482b3002c16c415580161f5a0a9c00b04cd019e005806682a3002c1a2414f80160d9a0a5c00b06f104ce0058132827f002c09f414780160c0a08fc00b023d050e00581fa8277002c1c2413780161fd209ac00b067504b600587f08257002c3d141218016191a08ac00b0fd5044600582d4821b002c3f9410b80160e5207fc00b0f1d03f6005879481eb002c0e440f380161eea078c00b0c7d03be005860881db002c2fd40eb801618a2074c00b02cd039e005865481c7002c2b240df80161e7a06ec00b02e5034e005875e819f002c3b340c980161e42062c00b0f55030600587a4815b002c3db40a980161eb2050c00b0f61027e0058754813b002c3be409b8016))) (q (ReplayFast.packedGroup 6 0xc60e280ee805f07140764027838a03aa012ccad0015008e36a800a8033073c0054017802e0062010c00907a1004e009810a800f001c025401b804a00660318413080a0442005c04b001603bc72980ed002204b4002801b01be19341f8867b0d4e078c1fe871d006e09f2005c01b004e05ac1ab801900423a1435c8683000a19340f1800a80430064011802680330064013827300410066013801904de00bc018808d0886024a017c027003209bc00d835702d63a1435c868300620234002864d0015007e00489ac8033006c01383570c22007c00c8615022e003c0498103000a011413e8653013203e41e7842b0d62362c33481fd19cd009e00d81e3011200bc0138031010e00d40ac80050016006c27d83fb147209f41f7859d006f01ac03b8098806b366413e83fb001500c60f1801a805f04b4013c011001e021a011c43f0095006e01e802312ae00444a88613004e09f400d827306d622544a78427126d006e01189570022006c4a840279052008c4ab801107ee2542011c023112a009c414803f1b322554002864d0a7619ec35383f1129601dc49b810f129d009e4a884011051008e414803d000a048c49b401980320086200882c8033007c2cf8021007a00640c38088804305a40f1893706a6106c35c868310521934002401f925e078c064401b803609cc44b895506921c8c49c401b84e6100c41487f906921c8c025401982d20594005400d898604c40064017809e014400540138af6004a00ac16f01c5002e005807f019e005c02d860f0096005401a801901de03dc66780810a0a036c137809a8033002400bc01100fe002e02580cf002a00d400580491a9a03bc6568080802b03bc025801500fe09bc04d800b009200440ae805b019e0d442208331002e1acc06980051936103200bc01100b6002c024836b01e626a200ac00b0092033c00a805b002e012c27d80190136261c002873500aa04446568d290bea00ec601852f089a048200cc00b0092012c2258017002a016c0e28407003201dc2268059118a32b4040803b0525006600580490896033c37986e90d32180c27d88e701a60a3418c831700c213cc32f86590c4e0b7418d8152802f32b409f4015819e00540058049022200bc19e400b802e016c005827300fe0ffc02a811101de0084399804a802f004403f800501de044400c80350036034c1368017085e14fc04d8a610dc619a46bb8ce700ae079c63987268037004403f800508b2366402a826d013608d400d805680330444077801901a6007c2f18ce480331144008807f000a14fc6cb8018803f2bf4136809b002201fc0028d9900aa08d402080568033033c1c985b50ab2114414a804a802f033c04b80170a7e001200bc059002e1864136809b0b3e033c30185b90dd219dc1958c950069005e1f18054802b0d440254005802a078c00f80170022262400c8083002a20e4011889d01ea001401387d919ee1a041f7864912fa01dc4bf8437020a056c4b54027849a0dc2011c01710723664002c3fb0009007e0218405107100660ef801580e200540f0809c802b007c00b801900e20044056806509f6009c02e844b03b600540488023006e210422680e101f63172013c065002e004405680191b3203142228a5f006e005600b80f500e20044056806509f6027c0b1859d0e3a20ec37480fb002a29bc03a4023803203d400f8151004317d407d401f845e005c00c809f002202b40108d9900ba33dc34086770046093c1f7801e804708bc00b8019002202b40108d9900ba33dc33d86a700e20934032844b0e3a1bcc01b81cb0181008604f83fb0189007e0548017002202b403b86c904f600da00dc18900610066589809e802f008c00b80ad004e00e402e401781ea043400d822f0042008c06280f30c2a0dac00c82b501ee005c270863702ad006e011801f0036028402680ad067a009c02e404d8046007c00d80a104e6362c09b80648073008c00f801b01420cf408680f5005f08bc6b380fa804f008c13680c1004602840b58273015a007c2cf818700c9008e0f1801e80430fcc050401f8142100441c401b86b605c40324011804e007c24184c9003e185c011801b022e1704008401b809a019c01c8249005e007c013801b0c2e1b3c2ca802110121872026c02f00ce007c0118027089e120c00d86170bda17cc10b86cf017e18bc1c14039805e007c011844f0036185c05786cf007217cc2c382190aee094a01cc01f004e019c01c804a805f009c00f802300ce006c025802f00a6094c01c85770099014e2c3803983ea0344404402f80ce006c124860b025e045c51d40238036116c017804b004e008c01d803912f60b4413281af1ae2042201cc027003e00ac053402f803e009c0258809000200ba011c0670492006400d845b02da078c540401f804e00ec02f8039003e188c011805280bf00e400f8623036201ba029c069004d007e02981171cce16942d1801f0aaa008a029c0390036094c137851e807f04d407e40398072017c00d8617007e045c19f818300a60a2a01fc03900be006c30b806d007e014c305403f80be00fc5e0896080db017c01f806d044a258202fc01b08b605fa01fc03f00be060c4bc803f00be01e4268812a80bf00e402f824900cf006c22d814a80bf019c08b8960807f019c01f81170b86079430b82971982) (q (ReplayFast.packedGroup 4 0x6b43f68023000a09bc1368052800b06b400087ed02fa008c2718073000a0dcc015800d08aa00040138961006e014412482f30562218411a81e9075612b460e400180c6002c0db812b001600040148271062a000c724802d000a093409280b5008209ac01b805103d2001a000c00b036e04ac0058005049a00ac0d48001022e14dc1178041006200dc01f80e5001e09b4028859f03d2097c103400f807e00c40748049018e082c333867d19f500060ca8019079a0004168804a8017002c01582f30095002e00d84e1003a06b40bd800b0086009407d800f04ea0054017401d8036138426f801d035a05ec02286190ada077410481771b39007600d802b035a01142b68bc1059e007a00dc02b0036010411d401b8056006c00e862107d1007600e826d0056006c0228e5507d1007606e817b02fa006c022801d12ea09d200ec56d017a06440c7801d0bfa16ac027821f017208542f882b2805f00e4026803b06be075a00ccab10032011c01880cb07ee00fc008802e8037025400d4057838a231a019c1c5006501560e2817480a707140a0400b9ace002a028c1c502cd013e0e281f0809b1b840054049838a050a022c1c50275010e0f9800a808313fc005403f838a04b201ec337001500ee32b800a807335c40054037838a03fa01ac1c50145) (ReplayFast.packedGroup 3 0x14001800109d2099400b8b8b167605e45ba40058026000e002800300220004015807300410016001801104e60014003815500120ada003c003000a00a400340038016000c01583750475000e0058005005a0004015817d000600f400680ab075a000402b400d8056002c11d4003800a000400181070129002e000800b005601cc02080550da1002e00280010006041c2ac8095078210b40204005800a05f40158001020e065411d8041006a002c08080110d55002e2e687490385001600281b7005608ec02086d10002001c02a4005800a00ac00081bd04761b4458189c7008200cc72a400780220402002c00102fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20755 : (runProg 6 (evenMask 217) (s20755,get4 s20755 0) p20755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h44 h76 h82 h86 h88 h90 h94 h96 h98 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s20755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4915 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1298,(R Z5847 u120 120),Z1298,Z1298⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7150 u118 118),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z334 79),(R Z5064 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2494,(R (R Z7757 u98 98) u118 118),Z2494,Z2494⟩,Z3618⟩,⟨⟨Z586,Z5299,Z586,Z586⟩,⟨Z1934,Z6588,Z1934,Z1934⟩,(R Z2778 u22 22),(R Z4092 u76 76)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5579 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2115,Z6855,Z2115,Z2115⟩,Z3093,Z4777⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4958 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1382,(R Z5872 u120 120),Z1382,Z1382⟩,⟨Z2347,(R (R Z7444 u85 85) u98 98),Z2347,Z2347⟩,Z3320⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5118 u102 102),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1812 u100 100),Z6284,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2535 113),(R Z7815 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3697⟩,⟨⟨(R Z696 u30 30),(R Z5424 u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2004,(R Z6695 u118 118),Z2004,Z2004⟩,(R u49 Z2932 49),Z4500⟩,⟨⟨(R u24 Z976 24),(R (R Z5677 u102 102) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2143,(R Z6978 u70 70),Z2143,Z2143⟩,(R u63 Z3140 63),Z4812⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4985 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1406 32),Z5994,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2363,(R Z7645 u98 98),Z2363,Z2363⟩,Z3434⟩,⟨⟨(R u65 Z452 65),Z5179,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1830 36),Z6416,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u113 Z2621 113),Z3810⟩,⟨⟨(R u79 Z745 79),Z5490,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2034,Z6736,Z2034,Z2034⟩,Z2985,Z4692⟩,⟨⟨(R Z1046 u22 22),(R (R Z5799 u102 102) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2172,(R Z7009 u70 70),Z2172,Z2172⟩,Z3209,(R Z4868 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5036 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z6062 u70 70) u98 98),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2396 u102 102),(R Z7733 u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3560⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5228 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1912,(R Z6542 u98 98),Z1912,Z1912⟩,Z2688,Z3868⟩,⟨⟨(R u15 Z763 15),(R Z5519 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6819 u98 98),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3018,(R Z4745 u76 76)⟩,⟨⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5815 u102 102) u120 120),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7097 u98 98),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u63 (R Z3247 u31 31) 63),(R Z4886 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4922 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1311 u30 30),(R Z5851 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2300,Z7162,Z2300,Z2300⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z343 79),Z5069,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2503 u108 108),(R (R Z7766 u98 98) u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3635⟩,⟨⟨(R u79 Z645 79),Z5303,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1938,Z6600,Z1938,Z1938⟩,(R u127 Z2846 127),(R Z4108 u76 76)⟩,⟨⟨Z948,(R (R Z5585 u90 90) u120 120),Z948,Z948⟩,⟨Z2130,(R Z6867 u118 118),Z2130,Z2130⟩,Z3108,Z4782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4963 u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1390,(R Z5956 u70 70),Z1390,Z1390⟩,⟨Z2351,(R Z7458 u85 85),Z2351,Z2351⟩,Z3327⟩,⟨⟨Z406,(R Z5160 u102 102),Z406,Z406⟩,⟨Z1817,(R Z6300 u85 85),Z1817,Z1817⟩,⟨(R u49 Z2543 49),Z7831,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3735⟩,⟨⟨(R u94 Z716 94),(R Z5430 u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2013,(R Z6712 u118 118),Z2013,Z2013⟩,(R u113 Z2947 113),(R Z4600 u102 102)⟩,⟨⟨(R u82 Z998 82),Z5700,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u44 Z2147 44),(R (R Z6992 u70 70) u98 98),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3162 127),(R Z4818 u90 90)⟩⟩,⟨⟨⟨Z139,(R (R Z4993 u76 76) u102 102),Z139,Z139⟩,⟨(R u32 Z1412 32),Z6004,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2367,(R (R Z7650 u98 98) u118 118),Z2367,Z2367⟩,Z3456⟩,⟨⟨Z472,Z5186,Z472,Z472⟩,⟨(R u36 Z1834 36),Z6448,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u113 Z2632 113),Z3823⟩,⟨⟨(R u79 Z749 79),Z5495,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2040,Z6744,Z2040,Z2040⟩,Z2994,Z4720⟩,⟨⟨(R u24 Z1132 24),(R Z5803 u102 102),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z7014 u70 70) u118 118),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,(R u94 Z3216 94),(R Z4872 u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5041 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1492,(R Z6090 u70 70),Z1492,Z1492⟩,⟨(R Z2400 u102 102),(R Z7740 u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3572⟩,⟨⟨(R u15 Z531 15),Z5254,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1919 u102 102),(R Z6555 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2698 u100 100) u120 120),Z3878⟩,⟨⟨(R u15 Z767 15),(R (R Z5553 u90 90) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6826,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R u127 Z3049 127),(R Z4749 u76 76)⟩,⟨⟨Z1236,(R Z5825 u120 120),Z1236,Z1236⟩,⟨(R u44 Z2248 44),Z7112,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3251 127),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4930 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1362 u31 31),Z5858,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2327,(R Z7172 u118 118),Z2327,Z2327⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u24 Z356 24),(R Z5093 u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1765,Z6246,Z1765,Z1765⟩,⟨(R u113 Z2525 113),Z7778,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3651⟩,⟨⟨(R u79 Z656 79),Z5308,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1942,(R Z6624 u118 118),Z1942,Z1942⟩,(R u127 Z2852 127),Z4168⟩,⟨⟨Z952,(R Z5619 u102 102),Z952,Z952⟩,⟨Z2135,(R (R Z6891 u70 70) u98 98),Z2135,Z2135⟩,(R Z3118 u108 108),Z4801⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1395 32),Z5968,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2355,(R Z7589 u98 98),Z2355,Z2355⟩,Z3376⟩,⟨⟨(R u65 Z434 65),(R Z5164 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u36 Z1822 36),(R (R Z6312 u85 85) u98 98),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2549 49),(R Z7852 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3758⟩,⟨⟨(R u15 Z730 15),(R Z5474 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2025,(R (R Z6721 u70 70) u98 98),Z2025,Z2025⟩,(R u113 Z2956 113),Z4644⟩,⟨⟨Z1005,(R Z5791 u102 102),Z1005,Z1005⟩,⟨(R u44 Z2151 44),(R (R Z6997 u70 70) u98 98),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3166 127),(R Z4822 u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5023 u76 76) u102 102),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6023 u118 118),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2378,Z7659,Z2378,Z2378⟩,Z3465⟩,⟨⟨Z483,(R Z5208 u90 90),Z483,Z483⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6486 u118 118),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u113 Z2636 113),Z3842⟩,⟨⟨(R u79 Z753 79),(R Z5503 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2044,(R Z6769 u98 98),Z2044,Z2044⟩,Z3005,(R Z4734 u76 76)⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z5807 u102 102),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u44 Z2191 44),(R (R Z7020 u70 70) u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3232 63),Z4876⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5049 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u94 Z1536 94),(R Z6100 u70 70),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7745 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3589⟩,⟨⟨(R u79 Z556 79),(R (R Z5282 u102 102) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1925,(R Z6560 u98 98),Z1925,Z1925⟩,(R u49 Z2707 49),(R Z3976 u76 76)⟩,⟨⟨(R u79 Z793 79),(R Z5562 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2095,(R Z6840 u98 98),Z2095,Z2095⟩,(R u127 Z3057 127),(R Z4754 u90 90)⟩,⟨⟨Z1274,(R Z5832 u120 120),Z1274,Z1274⟩,⟨(R u44 Z2252 44),(R Z7129 u98 98),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3255 127),(R Z4898 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4935 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1369,(R Z5863 u120 120),Z1369,Z1369⟩,⟨Z2331,(R Z7395 u118 118),Z2331,Z2331⟩,(R u127 Z3296 127)⟩,⟨⟨(R u24 Z372 24),(R (R Z5106 u90 90) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1808,Z6260,Z1808,Z1808⟩,⟨(R u113 Z2530 113),(R Z7796 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3677⟩,⟨⟨Z671,Z5312,Z671,Z671⟩,⟨Z1950,Z6660,Z1950,Z1950⟩,(R u24 Z2878 24),(R Z4408 u90 90)⟩,⟨⟨(R Z967 u81 81),(R Z5623 u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u44 Z2139 44),(R Z6929 u70 70),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R Z3122 u108 108),Z4808⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1400 32),Z5984,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2359,(R Z7594 u98 98),Z2359,Z2359⟩,Z3415⟩,⟨⟨(R u65 Z446 65),(R Z5175 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z6344 u85 85) u118 118),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2594,Z3764⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5479 u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2030,(R Z6727 u70 70),Z2030,Z2030⟩,Z2977,Z4668⟩,⟨⟨(R u82 Z1012 82),(R Z5795 u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2155,(R Z7001 u70 70),Z2155,Z2155⟩,(R Z3199 u30 30),(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5027 u76 76) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1447,(R Z6050 u70 70),Z1447,Z1447⟩,⟨Z2387,Z7670,Z2387,Z2387⟩,Z3524⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5218,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1894,(R Z6536 u98 98),Z1894,Z1894⟩,(R u36 Z2666 36),Z3860⟩,⟨⟨(R u15 Z759 15),(R (R Z5512 u90 90) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z2048 36),(R (R Z6783 u85 85) u98 98),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R Z3014 u90 90),(R Z4739 u76 76)⟩,⟨⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5811 u102 102) u120 120),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R Z2238 u108 108),(R (R Z7034 u70 70) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3237 63),Z4881⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5054 u76 76) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6119,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7751 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3614⟩,⟨⟨Z579,Z5294,Z579,Z579⟩,⟨Z1930,(R Z6567 u98 98),Z1930,Z1930⟩,(R (R Z2750 u85 85) u118 118),(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5570 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,(R Z6847 u98 98),Z2108,Z2108⟩,Z3068,(R Z4765 u120 120)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z5840 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7134 u98 98),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,(R u127 Z3260 127),(R Z4906 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4917 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1304,Z5848,Z1304,Z1304⟩,⟨(R u44 Z2261 44),(R Z7156 u118 118),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z335 79),Z5066,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2495,(R Z7758 u98 98),Z2495,Z2495⟩,Z3619⟩,⟨⟨(R u15 Z621 15),(R Z5300 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1935,Z6590,Z1935,Z1935⟩,Z2806,(R Z4096 u76 76)⟩,⟨⟨Z917,(R (R Z5581 u90 90) u120 120),Z917,Z917⟩,⟨Z2119,Z6856,Z2119,Z2119⟩,Z3099,Z4779⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4959 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1387,Z5891,Z1387,Z1387⟩,⟨Z2348,(R (R Z7446 u85 85) u98 98),Z2348,Z2348⟩,Z3324⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z5129 u102 102),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1813 u100 100),(R Z6286 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2537 113),(R Z7817 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3703⟩,⟨⟨(R Z697 u30 30),(R Z5427 u90 90),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2006,(R Z6696 u118 118),Z2006,Z2006⟩,(R u113 Z2940 113),Z4508⟩,⟨⟨(R u24 Z977 24),(R Z5678 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2144,(R Z6979 u70 70),Z2144,Z2144⟩,(R u127 Z3151 127),(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4987 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1407 32),Z5996,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2364,(R Z7646 u98 98),Z2364,Z2364⟩,Z3451⟩,⟨⟨Z455,(R Z5180 u120 120),Z455,Z455⟩,⟨(R u36 Z1831 36),Z6420,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u113 Z2622 113),Z3813⟩,⟨⟨(R u79 Z746 79),(R Z5491 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z2035 36),(R Z6738 u98 98),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2986,Z4696⟩,⟨⟨(R Z1048 u22 22),(R Z5800 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2181,(R Z7010 u70 70),Z2181,Z2181⟩,(R u94 Z3210 94),(R Z4869 u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5038 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z6063 u70 70) u98 98),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2397,(R Z7734 u98 98),Z2397,Z2397⟩,Z3563⟩,⟨⟨Z512,(R Z5231 u90 90),Z512,Z512⟩,⟨Z1913,(R Z6543 u98 98),Z1913,Z1913⟩,(R (R Z2694 u100 100) u120 120),Z3873⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5523 u90 90) u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6820,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R u63 Z3025 63),(R Z4746 u76 76)⟩,⟨⟨(R u32 (R u24 Z1202 24) 32),(R Z5816 u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u44 Z2245 44),(R Z7108 u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3248 127),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4923 u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1314 u18 18) u30 30),Z5853,(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2318,Z7167,Z2318,Z2318⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z344 79),(R Z5070 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6234 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2504,(R Z7767 u98 98),Z2504,Z2504⟩,Z3641⟩,⟨⟨(R u79 Z646 79),(R Z5304 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1939,Z6608,Z1939,Z1939⟩,(R u127 Z2847 127),(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z949,(R Z5586 u90 90),Z949,Z949⟩,⟨Z2131,(R Z6881 u118 118),Z2131,Z2131⟩,Z3110,Z4783⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4964 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1392,Z5959,Z1392,Z1392⟩,⟨Z2352,(R Z7568 u98 98),Z2352,Z2352⟩,Z3357⟩,⟨⟨(R u1 Z414 1),(R Z5161 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u36 Z1819 36),(R Z6302 u85 85),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2544 49),(R Z7832 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3738⟩,⟨⟨(R Z719 u70 70),(R Z5440 u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2015,(R Z6713 u70 70),Z2015,Z2015⟩,(R u113 Z2952 113),(R Z4608 u102 102)⟩,⟨⟨(R u82 Z999 82),(R Z5702 u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u44 Z2148 44),(R (R Z6993 u70 70) u98 98),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3163 127),(R Z4819 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4999 u76 76) u120 120),Z141,Z141⟩,⟨(R u32 Z1413 32),Z6016,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2368,(R Z7651 u98 98),Z2368,Z2368⟩,Z3458⟩,⟨⟨Z475,(R Z5187 u120 120),Z475,Z475⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6460,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u113 Z2633 113),Z3827⟩,⟨⟨(R u79 Z750 79),(R Z5496 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z2041 36),Z6745,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2997,(R Z4721 u120 120)⟩,⟨⟨Z1174,(R (R Z5804 u102 102) u120 120),Z1174,Z1174⟩,⟨(R Z2187 u98 98),(R Z7015 u70 70),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u94 Z3219 94),(R (R Z4873 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5043 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1499 u85 85),(R Z6091 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,(R Z7741 u98 98),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u79 Z550 79),(R Z5278 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1920 u102 102),(R Z6556 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2699 u100 100) u120 120),Z3879⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2083,(R Z6827 u118 118),Z2083,Z2083⟩,(R u127 Z3050 127),(R Z4750 u76 76)⟩,⟨⟨Z1238,Z5826,Z1238,Z1238⟩,⟨(R u44 Z2249 44),Z7115,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3252 127),Z4893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4931 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1363 u31 31),(R Z5860 u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2328,(R Z7322 u98 98),Z2328,Z2328⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u24 Z359 24),Z5095,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u36 Z1770 36),Z6248,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2526 113),Z7779,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3661⟩,⟨⟨(R u79 Z657 79),Z5309,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1943,Z6628,Z1943,Z1943⟩,(R Z2855 u120 120),Z4176⟩,⟨⟨(R Z964 u81 81),(R Z5620 u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2136,(R Z6893 u70 70),Z2136,Z2136⟩,Z3119,(R Z4804 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4972 u76 76) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1397,(R Z5972 u85 85),Z1397,Z1397⟩,⟨Z2356,(R Z7590 u98 98),Z2356,Z2356⟩,Z3378⟩,⟨⟨(R u65 Z437 65),Z5172,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6320 u85 85),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u113 Z2569 113),Z3759⟩,⟨⟨(R u15 Z731 15),(R Z5476 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2027,(R Z6722 u70 70),Z2027,Z2027⟩,(R u113 Z2958 113),Z4652⟩,⟨⟨Z1006,(R Z5792 u102 102),Z1006,Z1006⟩,⟨(R u44 Z2152 44),(R (R Z6998 u70 70) u98 98),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3175,(R (R Z4823 u90 90) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R Z5024 u76 76) u102 102),Z162,Z162⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6028,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2380,Z7663,Z2380,Z2380⟩,Z3500⟩,⟨⟨Z484,(R Z5213 u102 102),Z484,Z484⟩,⟨Z1871,(R Z6488 u118 118),Z1871,Z1871⟩,Z2645,Z3845⟩,⟨⟨(R u79 Z754 79),Z5504,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2045,Z6776,Z2045,Z2045⟩,Z3008,(R Z4736 u76 76)⟩,⟨⟨(R Z1180 u88 88),(R (R Z5808 u102 102) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,(R Z7021 u70 70),Z2229,Z2229⟩,(R u63 Z3233 63),Z4877⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5051 u76 76) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z6106,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7746 u98 98) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3591⟩,⟨⟨(R u79 Z557 79),(R Z5283 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1927,(R (R Z6562 u98 98) u118 118),Z1927,Z1927⟩,(R u49 Z2719 49),Z4024⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5564 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2096,(R Z6841 u98 98),Z2096,Z2096⟩,(R u127 Z3061 127),(R Z4759 u102 102)⟩,⟨⟨Z1280,(R Z5835 u120 120),Z1280,Z1280⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7130 u98 98),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R u127 Z3257 127),(R Z4901 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4936 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1371,Z5864,Z1371,Z1371⟩,⟨Z2342,Z7396,Z2342,Z2342⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z386,(R Z5111 u90 90),Z386,Z386⟩,⟨Z1809,Z6264,Z1809,Z1809⟩,⟨(R u113 Z2531 113),(R Z7801 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3680⟩,⟨⟨(R Z692 u30 30),(R Z5418 u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1977,(R Z6667 u118 118),Z1977,Z1977⟩,Z2880,Z4456⟩,⟨⟨(R Z969 u81 81),(R Z5624 u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u44 Z2140 44),(R (R Z6972 u70 70) u98 98),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3123 u108 108),Z4809⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4977 u76 76) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1401 32),(R Z5990 u98 98),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2360,(R Z7596 u98 98),Z2360,Z2360⟩,Z3417⟩,⟨⟨(R u65 Z447 65),Z5176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6348 u85 85),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u49 Z2597 49),Z3765⟩,⟨⟨(R u79 Z742 79),Z5481,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z2031 36),(R Z6728 u70 70),(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z2978,Z4676⟩,⟨⟨Z1016,(R Z5796 u102 102),Z1016,Z1016⟩,⟨Z2156,(R Z7006 u70 70),Z2156,Z2156⟩,(R Z3200 u30 30),(R Z4835 u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5028 u76 76) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1464,(R Z6052 u70 70),Z1464,Z1464⟩,⟨Z2390,(R Z7671 u118 118),Z2390,Z2390⟩,Z3525⟩,⟨⟨(R Z507 u76 76),(R Z5219 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1896,(R Z6538 u98 98),Z1896,Z1896⟩,(R u36 Z2667 36),Z3861⟩,⟨⟨(R u15 Z760 15),(R Z5514 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z2049 36),(R Z6784 u85 85),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R Z3015 u90 90),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R u32 (R u24 Z1191 24) 32),(R Z5812 u102 102),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2240 u108 108),(R (R Z7036 u70 70) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3238 63),Z4882⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5055 u76 76) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6122,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7752 u98 98) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3615⟩,⟨⟨(R u44 Z580 44),(R Z5295 u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1931,(R Z6568 u98 98),Z1931,Z1931⟩,Z2767,(R Z4072 u76 76)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5573 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2110,Z6849,Z2110,Z2110⟩,Z3071,Z4769⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z5841,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z7135 u98 98) u118 118),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,(R u127 Z3261 127),(R (R Z4907 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4918 u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1309 u18 18) u30 30),Z5849,(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7159,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z340 79),Z5067,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2501 u108 108),(R (R Z7764 u98 98) u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3620⟩,⟨⟨(R u15 Z622 15),Z5301,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1936,Z6592,Z1936,Z1936⟩,(R u63 Z2814 63),(R Z4100 u76 76)⟩,⟨⟨Z939,(R Z5582 u90 90),Z939,Z939⟩,⟨Z2121,(R Z6861 u118 118),Z2121,Z2121⟩,Z3101,Z4780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4960 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1388,(R Z5954 u70 70),Z1388,Z1388⟩,⟨Z2349,(R (R Z7450 u85 85) u98 98),Z2349,Z2349⟩,Z3325⟩,⟨⟨(R Z404 u88 88),(R Z5158 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1814 u100 100),Z6290,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7828 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3706⟩,⟨⟨(R u94 Z703 94),(R (R Z5428 u90 90) u120 120),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2007,(R Z6702 u118 118),Z2007,Z2007⟩,(R u113 Z2943 113),(R Z4593 u102 102)⟩,⟨⟨(R u24 Z987 24),(R Z5679 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2145,(R (R Z6980 u70 70) u118 118),Z2145,Z2145⟩,(R u127 Z3152 127),(R Z4814 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4988 u76 76) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1410,Z6000,Z1410,Z1410⟩,⟨Z2365,(R Z7648 u98 98),Z2365,Z2365⟩,Z3452⟩,⟨⟨Z459,Z5183,Z459,Z459⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6442 u118 118),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u113 Z2623 113),Z3816⟩,⟨⟨(R u79 Z747 79),Z5492,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z2036 36),Z6739,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z2989,Z4704⟩,⟨⟨Z1129,(R Z5801 u102 102),Z1129,Z1129⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z7012 u70 70),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,(R u94 Z3213 94),(R Z4870 u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5039 u76 76) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1479 94),(R (R Z6064 u70 70) u98 98),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2398 u102 102),(R Z7738 u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3564⟩,⟨⟨(R u15 Z518 15),(R (R Z5232 u90 90) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1917,(R Z6547 u98 98),Z1917,Z1917⟩,(R Z2695 u120 120),Z3874⟩,⟨⟨(R u15 Z765 15),(R Z5530 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6822,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u63 Z3037 63),(R Z4747 u76 76)⟩,⟨⟨(R u24 (R Z1205 u22 22) 24),Z5819,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u44 Z2246 44),Z7110,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3249 127),Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4924 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z5855,Z1341,Z1341⟩,⟨Z2319,Z7169,Z2319,Z2319⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u79 Z346 79),Z5072,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u36 Z1723 36),Z6242,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2505 u108 108),(R (R Z7768 u98 98) u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3647⟩,⟨⟨(R u79 Z647 79),Z5306,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1940,Z6616,Z1940,Z1940⟩,(R u127 Z2849 127),(R Z4116 u76 76)⟩,⟨⟨Z950,(R Z5589 u102 102),Z950,Z950⟩,⟨Z2133,Z6882,Z2133,Z2133⟩,Z3112,(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4965 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1393,Z5960,Z1393,Z1393⟩,⟨Z2353,Z7577,Z2353,Z2353⟩,Z3372⟩,⟨⟨(R u1 Z415 1),(R (R Z5162 u102 102) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6304 u85 85),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2546 49),Z7839,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3739⟩,⟨⟨(R u15 Z726 15),Z5447,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2016,(R Z6715 u70 70),Z2016,Z2016⟩,(R u113 Z2953 113),(R Z4616 u102 102)⟩,⟨⟨(R u82 Z1000 82),(R Z5789 u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u44 Z2149 44),(R (R Z6994 u70 70) u98 98),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3164 127),(R Z4820 u90 90)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5021 u76 76) u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1429,Z6018,Z1429,Z1429⟩,⟨Z2375,Z7657,Z2375,Z2375⟩,Z3460⟩,⟨⟨Z478,Z5188,Z478,Z478⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6472,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u113 Z2634 113),Z3829⟩,⟨⟨(R u79 Z751 79),Z5497,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2042 36),Z6747,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3002,Z4732⟩,⟨⟨(R (R Z1176 u85 85) u88 88),(R Z5805 u102 102),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z7018 u70 70),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,(R u94 Z3222 94),(R Z4874 u102 102)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z5044 u76 76) u120 120),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6092 u70 70),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7742 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3575⟩,⟨⟨(R u79 Z551 79),(R Z5280 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1922 u102 102),(R Z6558 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2700,Z3881⟩,⟨⟨(R u79 Z786 79),(R (R Z5557 u90 90) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2084,Z6828,Z2084,Z2084⟩,(R u127 Z3051 127),Z4751⟩,⟨⟨Z1259,Z5827,Z1259,Z1259⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z7116 u118 118),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u127 Z3253 127),Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4933 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1364 u31 31),(R Z5861 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2329,(R Z7355 u98 98),Z2329,Z2329⟩,(R u127 Z3291 127)⟩,⟨⟨(R u24 Z365 24),(R Z5099 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1783,(R Z6254 u98 98),Z1783,Z1783⟩,⟨(R u113 Z2527 113),Z7781,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3666⟩,⟨⟨(R u79 Z658 79),(R Z5310 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1944,Z6643,Z1944,Z1944⟩,(R u24 Z2872 24),Z4184⟩,⟨⟨(R Z965 u81 81),(R Z5621 u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u44 Z2137 44),(R Z6894 u70 70),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R Z3120 u108 108),Z4806⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4973 u76 76) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1398,Z5980,Z1398,Z1398⟩,⟨Z2357,(R Z7591 u98 98),Z2357,Z2357⟩,Z3380⟩,⟨⟨(R u65 Z440 65),Z5173,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u36 Z1824 36),(R Z6336 u85 85),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u113 (R u82 Z2571 82) 113),Z3762⟩,⟨⟨(R u15 Z732 15),(R Z5477 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2028,(R Z6723 u70 70),Z2028,Z2028⟩,Z2961,Z4660⟩,⟨⟨(R u82 Z1010 82),(R (R Z5793 u102 102) u120 120),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2153,(R (R (R Z6999 u70 70) u98 98) u118 118),Z2153,Z2153⟩,Z3177,(R Z4824 u90 90)⟩⟩,⟨⟨⟨Z173,(R (R Z5025 u76 76) u102 102),Z173,Z173⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6032 u70 70),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2381,(R Z7665 u118 118),Z2381,Z2381⟩,Z3517⟩,⟨⟨Z492,Z5215,Z492,Z492⟩,⟨Z1873,(R Z6534 u98 98),Z1873,Z1873⟩,Z2647,Z3854⟩,⟨⟨(R u79 Z755 79),(R Z5506 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2046,(R Z6777 u118 118),Z2046,Z2046⟩,Z3012,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u32 (R u24 Z1187 24) 32),(R Z5809 u102 102),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R Z2236 u108 108),(R (R Z7025 u70 70) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3234 63),Z4879⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5052 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),Z6108,(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7747 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3595⟩,⟨⟨(R Z562 u76 76),(R Z5284 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1928,(R (R Z6563 u98 98) u118 118),Z1928,Z1928⟩,(R u113 Z2738 113),(R Z4052 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5568 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,(R Z6845 u98 98),Z2104,Z2104⟩,(R u127 Z3062 127),Z4761⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5836 u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2254 44),(R Z7131 u98 98),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 Z3258 127),(R Z4902 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4952 u76 76) u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1375,(R Z5866 u120 120),Z1375,Z1375⟩,⟨Z2344,(R Z7411 u85 85),Z2344,Z2344⟩,Z3317⟩,⟨⟨Z397,(R (R Z5112 u90 90) u120 120),Z397,Z397⟩,⟨Z1810,Z6278,Z1810,Z1810⟩,⟨(R u113 Z2532 113),(R Z7806 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3684⟩,⟨⟨(R Z694 u30 30),(R Z5419 u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2001,(R Z6668 u118 118),Z2001,Z2001⟩,(R u49 Z2920 49),Z4464⟩,⟨⟨Z970,(R Z5635 u120 120),Z970,Z970⟩,⟨Z2141,(R Z6974 u70 70),Z2141,Z2141⟩,(R u63 Z3127 63),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4982 u76 76) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1404,(R Z5991 u98 98),Z1404,Z1404⟩,⟨Z2361,(R Z7643 u98 98),Z2361,Z2361⟩,Z3418⟩,⟨⟨(R u65 Z449 65),Z5177,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1828 36),Z6402,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u49 Z2598 49),Z3774⟩,⟨⟨(R u79 Z743 79),Z5488,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2032,(R (R Z6729 u70 70) u118 118),Z2032,Z2032⟩,Z2981,Z4680⟩,⟨⟨(R Z1021 u88 88),(R Z5797 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2168,(R (R Z7007 u70 70) u118 118),Z2168,Z2168⟩,(R Z3201 u30 30),(R Z4840 u102 102)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5033 u76 76) u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1468 u30 30) u31 31),(R Z6054 u70 70),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨Z2393,(R Z7683 u118 118),Z2393,Z2393⟩,Z3546⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5220,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1897,(R Z6539 u98 98),Z1897,Z1897⟩,Z2669,Z3862⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5517 u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2065,(R Z6790 u85 85),Z2065,Z2065⟩,(R Z3016 u90 90),(R Z4743 u76 76)⟩,⟨⟨(R u24 Z1192 24),(R Z5813 u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2241,Z7065,Z2241,Z2241⟩,(R u63 Z3239 63),Z4883⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5058,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z6124,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨Z2454,(R Z7753 u98 98),Z2454,Z2454⟩,Z3616⟩,⟨⟨(R u44 Z581 44),Z5296,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1932,Z6572,Z1932,Z1932⟩,(R Z2775 u22 22),(R Z4076 u76 76)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z5574 u90 90) u120 120),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2112,Z6853,Z2112,Z2112⟩,(R u44 Z3085 44),(R Z4770 u90 90)⟩,⟨⟨Z1291,Z5843,Z1291,Z1291⟩,⟨(R u44 Z2258 44),(R Z7136 u98 98),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3262 127),(R (R Z4912 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4919 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5850 u120 120),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2295,(R Z7161 u118 118),Z2295,Z2295⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z341 79),Z5068,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6164 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2502 u108 108),(R Z7765 u98 98),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3632⟩,⟨⟨(R u15 Z634 15),Z5302,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1937,(R Z6595 u118 118),Z1937,Z1937⟩,(R u63 Z2826 63),(R Z4104 u76 76)⟩,⟨⟨Z940,(R (R Z5584 u90 90) u120 120),Z940,Z940⟩,⟨Z2128,Z6866,Z2128,Z2128⟩,Z3106,(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4962 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1389,(R Z5955 u70 70),Z1389,Z1389⟩,⟨Z2350,(R (R (R Z7451 u85 85) u98 98) u118 118),Z2350,Z2350⟩,Z3326⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5159 u102 102),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1815 u100 100),Z6292,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2542 49),(R Z7830 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3733⟩,⟨⟨(R u94 Z709 94),(R Z5429 u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2009,(R Z6703 u118 118),Z2009,Z2009⟩,(R u113 Z2946 113),(R Z4596 u102 102)⟩,⟨⟨(R u24 Z989 24),(R Z5690 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2146,(R Z6981 u70 70),Z2146,Z2146⟩,(R u127 Z3153 127),(R (R Z4817 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4989 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1411 32),Z6003,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2366,(R Z7649 u98 98),Z2366,Z2366⟩,Z3454⟩,⟨⟨Z471,(R Z5184 u120 120),Z471,Z471⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6444 u118 118),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u113 Z2624 113),Z3817⟩,⟨⟨(R u79 Z748 79),Z5493,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2038,Z6741,Z2038,Z2038⟩,Z2992,Z4716⟩,⟨⟨(R u24 Z1130 24),(R Z5802 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z7013 u70 70),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3215,(R Z4871 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5040 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1480 94),(R Z6068 u70 70),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2399 u102 102),(R (R Z7739 u98 98) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3566⟩,⟨⟨(R u15 Z519 15),(R Z5233 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1918 u102 102),(R Z6548 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z2696 u100 100) u120 120),Z3875⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5552 u90 90) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6825,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u127 Z3045 127),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨Z1235,(R Z5820 u120 120),Z1235,Z1235⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7111,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u127 Z3250 127),(R Z4891 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4928 u76 76) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1343,(R Z5857 u120 120),Z1343,Z1343⟩,⟨Z2326,Z7171,Z2326,Z2326⟩,(R u63 Z3272 63)⟩,⟨⟨Z353,(R Z5088 u90 90),Z353,Z353⟩,⟨Z1737,Z6244,Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R Z7774 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩,⟨⟨(R u79 Z648 79),(R Z5307 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1941,(R Z6623 u118 118),Z1941,Z1941⟩,(R u127 Z2850 127),(R Z4120 u76 76)⟩,⟨⟨Z951,(R Z5618 u102 102),Z951,Z951⟩,⟨Z2134,(R Z6889 u70 70),Z2134,Z2134⟩,Z3115,Z4800⟩⟩,⟨⟨⟨Z88,(R (R Z4966 u76 76) u90 90),Z88,Z88⟩,⟨Z1394,Z5966,Z1394,Z1394⟩,⟨Z2354,(R Z7588 u98 98),Z2354,Z2354⟩,Z3375⟩,⟨⟨(R u1 Z426 1),(R Z5163 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1821 36),(R (R Z6310 u85 85) u98 98),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2547 49),(R Z7851 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3756⟩,⟨⟨(R u15 Z728 15),(R Z5451 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2024,(R Z6719 u70 70),Z2024,Z2024⟩,(R u113 Z2955 113),Z4636⟩,⟨⟨Z1004,(R Z5790 u102 102),Z1004,Z1004⟩,⟨(R u44 Z2150 44),(R (R Z6995 u70 70) u98 98),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3165 127),(R Z4821 u90 90)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5022 u76 76) u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6020,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2377,(R Z7658 u118 118),Z2377,Z2377⟩,Z3463⟩,⟨⟨Z480,(R Z5190 u120 120),Z480,Z480⟩,⟨(R u36 Z1837 36),Z6483,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u113 Z2635 113),Z3830⟩,⟨⟨(R u79 Z752 79),(R Z5500 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z2043 36),(R Z6764 u85 85),(R u36 Z2043 36),(R u36 Z2043 36)⟩,Z3003,(R Z4733 u76 76)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z5806 u102 102),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2189,(R Z7019 u70 70),Z2189,Z2189⟩,(R Z3224 u118 118),(R Z4875 u102 102)⟩⟩,⟨⟨⟨Z262,(R Z5045 u76 76),Z262,Z262⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6096 u70 70) u118 118),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7744 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3578⟩,⟨⟨(R u79 Z555 79),(R Z5281 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1923,(R Z6559 u98 98),Z1923,Z1923⟩,(R u49 Z2706 49),Z3885⟩,⟨⟨(R u79 Z788 79),(R (R Z5558 u90 90) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2089,(R Z6839 u98 98),Z2089,Z2089⟩,(R u127 Z3056 127),Z4753⟩,⟨⟨Z1273,(R Z5829 u120 120),Z1273,Z1273⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z7128 u98 98),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,(R u127 Z3254 127),(R Z4895 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4934 u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1366 u31 31),Z5862,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2330,(R Z7359 u98 98),Z2330,Z2330⟩,(R u127 Z3293 127)⟩,⟨⟨(R u24 Z369 24),Z5100,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1791,(R Z6256 u98 98),Z1791,Z1791⟩,⟨(R u113 Z2528 113),Z7795,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3668⟩,⟨⟨(R u79 Z660 79),(R Z5311 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1945,Z6659,Z1945,Z1945⟩,(R u24 Z2875 24),(R Z4400 u90 90)⟩,⟨⟨(R Z966 u81 81),(R (R Z5622 u102 102) u120 120),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u44 Z2138 44),(R (R Z6899 u70 70) u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R Z3121 u108 108),Z4807⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4975 u76 76) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1399 32),Z5982,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2358,(R Z7593 u98 98),Z2358,Z2358⟩,Z3412⟩,⟨⟨(R u65 Z441 65),Z5174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u36 Z1825 36),(R Z6338 u85 85),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u113 (R u82 Z2576 82) 113),Z3763⟩,⟨⟨(R u15 Z735 15),(R (R Z5478 u102 102) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,(R Z6724 u70 70),Z2029,Z2029⟩,Z2965,(R Z4661 u120 120)⟩,⟨⟨(R u82 Z1011 82),(R Z5794 u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2154,(R (R Z7000 u70 70) u98 98),Z2154,Z2154⟩,Z3194,(R Z4825 u90 90)⟩⟩,⟨⟨⟨Z179,(R (R (R Z5026 u76 76) u102 102) u120 120),Z179,Z179⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6038 u70 70),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2386,Z7669,Z2386,Z2386⟩,Z3519⟩,⟨⟨Z503,Z5216,Z503,Z503⟩,⟨Z1885,(R Z6535 u98 98),Z1885,Z1885⟩,(R u36 Z2664 36),Z3859⟩,⟨⟨(R u79 Z757 79),(R Z5507 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z2047 36),Z6778,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R Z3013 u90 90),(R Z4738 u76 76)⟩,⟨⟨(R u24 Z1189 24),(R Z5810 u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2237 u108 108),(R (R Z7032 u70 70) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3235 63),(R Z4880 u120 120)⟩⟩,⟨⟨⟨Z300,(R Z5053 u76 76),Z300,Z300⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6112 u85 85),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7750 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3613⟩,⟨⟨Z568,Z5292,Z568,Z568⟩,⟨Z1929,(R (R Z6564 u98 98) u118 118),Z1929,Z1929⟩,(R u113 Z2743 113),(R Z4064 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5569 u90 90) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,(R (R Z6846 u98 98) u118 118),Z2107,Z2107⟩,(R u127 Z3063 127),Z4762⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z5839,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2255 44),(R Z7133 u98 98),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u127 Z3259 127),(R Z4904 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4957 u76 76) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1381,(R Z5869 u120 120),Z1381,Z1381⟩,⟨Z2345,(R (R Z7413 u85 85) u98 98),Z2345,Z2345⟩,Z3319⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5113 u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1811,Z6282,Z1811,Z1811⟩,⟨(R u113 Z2534 113),(R Z7813 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3686⟩,⟨⟨(R Z695 u30 30),(R (R Z5422 u90 90) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2002,Z6672,Z2002,Z2002⟩,(R u49 Z2921 49),Z4492⟩,⟨⟨(R u24 Z975 24),(R Z5675 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2142,(R Z6975 u70 70),Z2142,Z2142⟩,(R u63 Z3128 63),Z4811⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4984 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1405 32),(R Z5992 u98 98),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2362,(R Z7644 u98 98),Z2362,Z2362⟩,Z3432⟩,⟨⟨(R u65 Z450 65),Z5178,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6412 u98 98),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u49 Z2610 49),Z3794⟩,⟨⟨(R u79 Z744 79),Z5489,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2033,Z6732,Z2033,Z2033⟩,Z2984,Z4688⟩,⟨⟨(R Z1045 u22 22),(R Z5798 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2169,(R Z7008 u70 70),Z2169,Z2169⟩,(R Z3203 u30 30),(R Z4846 u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5034 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z6056 u70 70),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2395 u102 102),(R Z7685 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3553⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5222 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1911,(R Z6540 u98 98),Z1911,Z1911⟩,Z2682,Z3866⟩,⟨⟨(R u15 Z762 15),(R (R Z5518 u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z6808 u98 98),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R Z3017 u90 90),(R Z4744 u76 76)⟩,⟨⟨(R u32 (R u24 Z1199 24) 32),(R (R Z5814 u102 102) u120 120),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u44 Z2243 44),(R Z7070 u85 85),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3241 63),Z4885⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5059 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6132 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,(R Z7755 u98 98),Z2478,Z2478⟩,Z3617⟩,⟨⟨(R u44 Z585 44),Z5297,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1933,Z6576,Z1933,Z1933⟩,(R Z2776 u22 22),(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R (R Z5578 u90 90) u120 120),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2113,(R Z6854 u118 118),Z2113,Z2113⟩,Z3086,(R Z4775 u102 102)⟩,⟨⟨Z1292,(R Z5844 u120 120),Z1292,Z1292⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7142,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,(R u127 Z3263 127),(R Z4914 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20755 ok20755)
