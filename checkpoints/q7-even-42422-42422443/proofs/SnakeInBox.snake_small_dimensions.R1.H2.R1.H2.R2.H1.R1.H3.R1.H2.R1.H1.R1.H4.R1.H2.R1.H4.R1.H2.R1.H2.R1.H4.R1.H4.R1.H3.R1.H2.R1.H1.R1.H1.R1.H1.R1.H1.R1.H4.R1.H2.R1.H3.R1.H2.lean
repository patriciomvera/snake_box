import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s26704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393368) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 85769423847452) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1099000914557960212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130803) (lf 7748479288848530505784) (lf 16712130803) (lf 16712130803))) (node (node (lf 1006739467) (lf 136350381572148) (lf 1006739467) (lf 1006739467)) (node (lf 33538661834773) (lf 900814488306352172) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248573974) (lf 6789203534629336137736) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9335178535360133824700) (lf 8707809066472044118084) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 85767544340504) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446281242) (lf 927841584031383604) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12987084341976450695248) (lf 936830091722522644) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3195173)) (node (node (lf 221199) (lf 136347495596056) (lf 221199) (lf 221199)) (node (lf 56630687899719) (lf 1135009369000935482) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250187) (lf 936856480001851428) (lf 16846250187) (lf 16846250187)) (lf 3391835))) (node (node (node (lf 1204363) (lf 1008913529384468508) (lf 1204363) (lf 1204363)) (node (lf 7315234859) (lf 8264916056523206393896) (lf 7315234859) (lf 7315234859)) (node (lf 44535523156041) (lf 1004413778987139114) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905775554745) (lf 8117477220718175928376) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 81000834017453136196747268) (lf 109964249628744) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733373595) (lf 8707800026287440527368) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 134153707094086) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345582600) (lf 94561490010136) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504349) (lf 1008916274136809524) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 9002839851673342902292) (lf 942183) (lf 942183)) (lf 3424565)) (node (node (lf 794657) (lf 9297915703657241051164) (lf 794657) (lf 794657)) (node (lf 8486466157489704943750) (lf 113257214492748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16913375466) (lf 14764703780) (lf 16913375466) (lf 16913375466)) (lf 3342691))) (node (node (node (lf 13221568645) (lf 878301994438541356) (lf 13221568645) (lf 13221568645)) (node (lf 129754989961386) (lf 837761894768394280) (lf 129754989961386) (lf 129754989961386)) (node (lf 63227757764691) (lf 1004418178241675324) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315707) (lf 8117450201319434911804) (lf 16846315707) (lf 16846315707))) (node (node (lf 10738565256) (lf 113262784577614) (lf 10738565256) (lf 10738565256)) (node (lf 1107986675685179542) (lf 9298059827641410191404) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398229021) (lf 101164465455116) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249018081) (lf 120960238452816) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 5637570584) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332482716) (lf 123151745450036) (lf 103916332482716) (lf 103916332482716)) (node (lf 7315693605) (lf 8707800032884510294036) (lf 7315693605) (lf 7315693605)) (lf 3506497)) (node (node (lf 1368103) (lf 85767544537116) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 138546787516492) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852679219) (lf 9002947947960004640806) (lf 7852679219) (lf 7852679219)) (lf 3473785))) (node (node (node (lf 13356032135) (lf 94565516730412) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 1134999473396219944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 16376389748) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139105067180221) (lf 134153036005436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 1008900880974118956) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295962) (lf 114358605185036) (lf 138553499295962) (lf 138553499295962)) (lf 3293461)) (node (node (lf 103914654638221) (lf 1008916274136809496) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412161093) (lf 963870381587398710) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503794345) (lf 891810587452260388) (lf 15503794345) (lf 15503794345)) (lf 3342667)) (node (node (lf 1384489) (lf 900805693018800156) (lf 1384489) (lf 1384489)) (node (lf 59928820162635) (lf 1117015860944175200) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528305913909) (lf 7231970451485188653106) (lf 66528305913909) (lf 66528305913909)) (lf 3539327)))) (node (node (node (node (lf 155655) (lf 138551552344088) (lf 155655) (lf 155655)) (node (lf 11611234443) (lf 981870488190664732) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 122608834625572) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880279) (lf 9002857885863061717048) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033517067) (lf 107214598144054) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 963864884029063212) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 6936804508817045258248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056879) (lf 134153572876356) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 1134992876326060056) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 100063074762804) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450596896) (lf 6789203541226405904404) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326245)) (node (node (lf 1319063) (lf 1117015860944044056) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 1008916274136842312) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722712141) (lf 1098986069003108388) (lf 62129722712141) (lf 62129722712141)) (lf 3539291))) (node (node (node (lf 1089541) (lf 774711505823563816) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 819747494782468136) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434569) (lf 1004406082942500914) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712114361) (lf 8117504242315940200504) (lf 16712114361) (lf 16712114361))) (node (node (lf 95118293049483) (lf 981894683016511560) (lf 95118293049483) (lf 95118293049483)) (node (lf 11437233557518980268054) (lf 7379535393577343860780) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9224371956933029675162) (lf 134149546344456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 8707800062571324244042) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 927836086473162776) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 113254932774964) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 8117414150532183326740) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 303139) (lf 7379472334386467536924) (lf 303139) (lf 303139)) (node (lf 44535120453641) (lf 7516880972) (lf 44535120453641) (lf 44535120453641)) (node (lf 16913375404) (lf 1099008059235991588) (lf 16913375404) (lf 16913375404)) (lf 3285391))) (node (node (node (lf 882786900221427845) (lf 927836092177694764) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1392806) (lf 900812289551695912) (lf 1392806) (lf 1392806)) (node (lf 63227623530515) (lf 1004418178912763974) (lf 63227623530515) (lf 63227623530515)) (node (lf 2072701) (lf 9002902924058358759484) (lf 2072701) (lf 2072701))) (node (node (lf 13959954568) (lf 113262784806990) (lf 13959954568) (lf 13959954568)) (node (lf 31339772813337) (lf 981879282807177260) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555767837) (lf 7453367388276404027404) (lf 53332555767837) (lf 53332555767837)) (node (lf 3318163) (lf 9003002014245277368400) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 136347495333912) (lf 51131384569877) (lf 51131384569877)) (node (lf 499769) (lf 1117012562409111604) (lf 499769) (lf 499769)) (node (lf 6912794663) (lf 9002956945263654748180) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 10847144912192706764834) (lf 1134992876326256668) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 58829979607051) (lf 963883577471844430) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846332147) (lf 6936804527508742930474) (lf 16846332147) (lf 16846332147)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 1135014320024813612) (lf 40134926082057) (lf 40134926082057)) (node (lf 133603213631667) (lf 92366493614120) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 7231790284410349322248) (lf 64327672045651) (lf 64327672045651)) (node (lf 141304224719037) (lf 7748542345840383574084) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 29139004497941) (lf 1135026965952036954) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279021593) (lf 8043744281021662281772) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297944732) (lf 9002956940865608237068) (lf 138553297944732) (lf 138553297944732)) (lf 3424537)) (node (node (lf 121508719730837) (lf 5637767192) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681079912863791333380) (lf 1116992771199696950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15436677288) (lf 846777889042399268) (lf 15436677288) (lf 15436677288)) (lf 3162451)) (node (node (lf 3825541159) (lf 927827290380402716) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 1004400582834143244) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434528969722038816768052) (lf 7674728338052042227762) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107213658325016)))) (node (node (node (node (lf 1138821) (lf 107212853116956) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 1116978477548830748) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967755) (lf 129757338239012) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577650871) (lf 107764488110136) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 107214598438966) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 1116987273641361452) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 7674692286165279014920) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889000144529899614) (lf 7674755370644922777670) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14429905047) (lf 837761893560287256) (lf 14429905047) (lf 14429905047)) (node (lf 1126003273486450842) (lf 102260219002932) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1013431976714698912) (lf 97866467393556) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162411)) (node (node (lf 1826967) (lf 6346436651858344083484) (lf 1826967) (lf 1826967)) (node (lf 127007486189767) (lf 927851481917931592) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722466349) (lf 13556596772) (lf 62129722466349) (lf 62129722466349)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 900827139132686376) (lf 1409392645) (lf 1409392645)) (node (lf 7315234829) (lf 92364614303784) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192781) (lf 14966734898) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389615707) (lf 9002956965054864048184) (lf 8389615707) (lf 8389615707))) (node (node (lf 95118293049477) (lf 113262784528460) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957927) (lf 900814488574951468) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 9395535884) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 129755928952906) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 94565516541976) (lf 14698127515) (lf 14698127515)) (node (lf 4094009373) (lf 123151745384500) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 7748515297854340235284) (lf 1925315) (lf 1925315)) (lf 3440955)) (node (node (lf 1368227) (lf 7895981168451274506268) (lf 1368227) (lf 1368227)) (node (lf 14027399367) (lf 117655261069388) (lf 14027399367) (lf 14027399367)) (node (lf 1958123) (lf 103365233573926) (lf 1958123) (lf 1958123)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 963877534184423468) (lf 4764803079) (lf 4764803079)) (node (lf 15973302438) (lf 9298059825442386935848) (lf 15973302438) (lf 15973302438)) (node (lf 102158438020455122562727954) (lf 1062972121162809418) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329366077) (lf 8707773033276978577468) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570453523) (lf 119859854393428) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 1135001672419475500) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556749) (lf 8707745985290935238668) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293449) (lf 134154512400466) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280084) (lf 100061195714584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 136347495825460) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 9003001981259928535060) (lf 1892519) (lf 1892519)) (lf 3342661)) (node (node (lf 11342766215) (lf 837755297698627612) (lf 11342766215) (lf 11342766215)) (node (lf 129207314800843) (lf 1008926169741606996) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 108863060230186) (lf 16577880243) (lf 16577880243)) (lf 3441021))) (node (node (node (lf 9740205152083657170950) (lf 13086851124) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1089973376620322978) (lf 1008898683024703528) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158293) (lf 9002677715489687502856) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664527069) (lf 9002920942854914785348) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840614172431630340) (lf 136352529055856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16644513974) (lf 9298122878036193493036) (lf 16644513974) (lf 16644513974)) (node (lf 778331) (lf 8707854071681992327180) (lf 778331) (lf 778331)) (lf 3391773)) (node (node (lf 8117414157133615939732) (lf 7516815384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 109964384813188) (lf 1116992771199991862) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315742763) (lf 1062950674377408548) (lf 7315742763) (lf 7315742763)) (lf 3391829)) (node (node (lf 2751766537) (lf 1008892084881031196) (lf 2751766537) (lf 2751766537)) (node (lf 51132727140421) (lf 1062972117002059788) (lf 51132727140421) (lf 51132727140421)) (node (lf 138555110105330) (lf 9002902918560800620594) (lf 138555110105330) (lf 138555110105330)) (lf 107214597963800)))) (node (node (node (node (lf 1138823) (lf 927848736091652124) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 774711499985092648) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200842) (lf 1004413778718703654) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1693419988264583224) (lf 7674737348549831868472) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1155085) (lf 107214866645050) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 819749695282135084) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439179) (lf 107761266884616) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 8707800060372300988486) (lf 2105567) (lf 2105567))) (node (node (lf 84626873552489231146975240) (lf 1008898681950502936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124085) (lf 1135009369000722484) (lf 4094124085) (lf 4094124085)) (node (lf 843877) (lf 7674674278363839266836) (lf 843877) (lf 843877)) (lf 3195187)) (node (node (lf 270365) (lf 756690504942682140) (lf 270365) (lf 270365)) (node (lf 8486466157489772093634) (lf 113255335444556) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016824881924623630434348) (lf 990906273405468708) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 981891932425502760) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884139) (lf 819747496258879528) (lf 130304812884139) (lf 130304812884139)) (node (lf 15101206729) (lf 1004418177973239864) (lf 15101206729) (lf 15101206729)) (node (lf 16980599019) (lf 8707854095871248138296) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805682313) (lf 123158389325900) (lf 10805682313) (lf 10805682313)) (node (lf 100617327796375) (lf 8043681230626878980140) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 6936804511016068513804) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056881) (lf 9003074068540780544074) (lf 1056881) (lf 1056881))) (node (node (lf 14698111115) (lf 102258474123288) (lf 14698111115) (lf 14698111115)) (node (lf 103916399599773) (lf 113255335444532) (lf 103916399599773) (lf 103916399599773)) (node (lf 1597603) (lf 108861583835156) (lf 1597603) (lf 1597603)) (lf 3375425)) (node (node (lf 88255274414894044227608610) (lf 9297933718055750565916) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490495625) (lf 1135026961187029068) (lf 13490495625) (lf 13490495625)) (node (lf 7584194641) (lf 108862791794726) (lf 7584194641) (lf 7584194641)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 1008900880973979692) (lf 11208302727) (lf 11208302727)) (node (lf 925737) (lf 981877083783921704) (lf 925737) (lf 925737)) (node (lf 133605092909203) (lf 1062972121699680338) (lf 133605092909203) (lf 133605092909203)) (node (lf 114852675792889672121417788) (lf 9002947960054632546364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161191059) (lf 138551552344148) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 927836088755142700) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218715) (lf 111060070252556) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244301) (lf 134155183489116) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 102259682131992) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 900819986133090358) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1062942977795899428) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 15503646887) (lf 9150422815860589019164) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173196812426) (lf 8265123247394833252438) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224480056519836713138) (lf 7674674294856513683506) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))) (node (node (node (lf 11342520453) (lf 119859854393396) (lf 11342520453) (lf 11342520453)) (node (lf 31339638579237) (lf 1134999473396514856) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 9127100424) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345131228) (lf 8707800059272789360708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10470203538) (lf 774704900767711256) (lf 10470203538) (lf 10470203538)) (node (lf 33539064487979) (lf 9298167914032467279916) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 828743699055018004) (lf 1827035) (lf 1827035)) (lf 3359007)) (node (node (lf 270363) (lf 113257214492696) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 102262098198586) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 12616957988) (lf 15906726091) (lf 15906726091)) (lf 3473751)) (node (node (lf 12416524455) (lf 8265069172313467502620) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1004411578487455764) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023543) (lf 134152364916786) (lf 2023543) (lf 2023543)) (lf 113262784528408))))) (node (node (node (node (node (lf 90117) (lf 13087146008) (lf 90117) (lf 90117)) (node (lf 10994736873683535806474) (lf 1116978477548601372) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59929625468941) (lf 122606955348004) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130791) (lf 103366441533496) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885787659) (lf 136352529055796) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 94563100688428) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 6936777487219280986120) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872510601273245884) (lf 9002956971651933814852) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3691192343) (lf 1008892084880637976) (lf 3691192343) (lf 3691192343)) (node (lf 11585104750433446215706) (lf 100061195714612) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12986944728738600452128) (lf 9932406804) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227941)) (node (node (lf 188431) (lf 1117010363385823256) (lf 188431) (lf 188431)) (node (lf 47833655336967) (lf 1008908578629353530) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846250155) (lf 13153894436) (lf 16846250155) (lf 16846250155)) (lf 3440987))) (node (node (node (lf 1597579) (lf 107212853608476) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 774711502401011752) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 1004418177033715754) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130745) (lf 8707773031077955321912) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887797121271134789636) (lf 927851487487967304) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1499191) (lf 819749697698054188) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 115457848393736) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023647) (lf 7748569370736682729546) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 819749693805658136) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 109958679560244) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 7453331363877431509012) (lf 942187) (lf 942187)) (lf 3359031)) (node (node (lf 1319069) (lf 774704901304713244) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 117653516222540) (lf 1646665) (lf 1646665)) (node (lf 138554371817644) (lf 15838576676) (lf 138554371817644) (lf 138554371817644)) (lf 3178861))) (node (node (node (lf 10000375941) (lf 900814494413422636) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303820) (lf 837761895305265192) (lf 129753983303820) (lf 129753983303820)) (node (lf 47834460741651) (lf 14966816828) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846250203) (lf 8707746011679214305340) (lf 16846250203) (lf 16846250203))) (node (node (lf 114359947853960) (lf 963883583041880142) (lf 114359947853960) (lf 114359947853960)) (node (lf 1107986125593821334) (lf 927836086473424940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 8117396131735627300876) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 117653515960344) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198956) (lf 7516880948) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564549) (lf 9002947938064399990804) (lf 7852564549) (lf 7852564549)) (lf 3522881)) (node (node (lf 30239321546759) (lf 1008892084880834588) (lf 30239321546759) (lf 30239321546759)) (node (lf 58829979623499) (lf 1135043453861691468) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255332403) (lf 115459861659686) (lf 8255332403) (lf 8255332403)) (lf 3506553))) (node (node (node (lf 891803995751907463) (lf 107213927350316) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 92487031319405306755432466) (lf 8265069178910537269288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 666607514057605128) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105067049149) (lf 8707854098070271393852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14161436819) (lf 1008926176385433690) (lf 14161436819) (lf 14161436819)) (node (lf 3825541145) (lf 94565516869676) (lf 3825541145) (lf 3825541145)) (node (lf 123160135155868) (lf 8707800028486463782924) (lf 123160135155868) (lf 123160135155868)) (lf 3326229)) (node (node (lf 121506840682637) (lf 109958679560216) (lf 121506840682637) (lf 121506840682637)) (node (lf 42336097181701) (lf 981884780365316150) (lf 42336097181701) (lf 42336097181701)) (node (lf 16711753897) (lf 936846584397053988) (lf 16711753897) (lf 16711753897)) (lf 3359055)) (node (node (lf 2751782949) (lf 8265042150715703230492) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 1135030259722092640) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727329169461) (lf 7305757427780161077298) (lf 68727329169461) (lf 68727329169461)) (lf 107213926793251)))) (node (node (node (node (lf 155659) (lf 878294296783290396) (lf 155659) (lf 155659)) (node (lf 15772000427) (lf 9298140883638609985564) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465358) (lf 122609103093796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 7453367412465659838520) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403029131) (lf 927848737836482614) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 981879282806980652) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 7674674271766769500168) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007735) (lf 8707854102468317904964) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 774711497837576216) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 1116992771199516724) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345474257) (lf 6936777493816350752788) (lf 141302345474257) (lf 141302345474257)) (lf 3162407)) (node (node (lf 1826977) (lf 136347495825432) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 109958679593032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722662989) (lf 13288128548) (lf 62129722662989) (lf 62129722662989)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 878296496611885096) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 837761893560385576) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 1004411580500721714) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018041) (lf 8707800052675719594040) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537246853) (lf 1008916280780783688) (lf 10537246853) (lf 10537246853)) (node (lf 11437512781245968695334) (lf 837764093791649836) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956933029609626) (lf 81373255860236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 115462277578826) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 94563637493784) (lf 10537361555) (lf 10537361555)) (node (lf 4094074925) (lf 5637767220) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 9002857866071852417044) (lf 1892547) (lf 1892547)) (lf 3522871)) (node (node (lf 319523) (lf 774704902915325980) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 136347495596108) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 7674674288259443916838) (lf 1957999) (lf 1957999)) (lf 3441009))) (node (node (node (lf 1006706695) (lf 927848737165393964) (lf 1006706695) (lf 1006706695)) (node (lf 15973302438) (lf 7600959370658021179432) (lf 15973302438) (lf 15973302438)) (node (lf 63228026216531) (lf 14966898758) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727732084797) (lf 7674755365147364638780) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1204243) (lf 1117005970372755534) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 1008900880974053420) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 7674728317161321299980) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 9003074071839315427408) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 138546787024920) (lf 51131384569869) (lf 51131384569869)) (node (lf 1441222253529727008) (lf 123152819290164) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1958119) (lf 120956211920916) (lf 1958119) (lf 1958119)) (lf 3227973)) (node (node (lf 10847144904496058220550) (lf 819740899189112860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291179273090748661770) (lf 1008919573745631310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662547) (lf 101166478721066) (lf 16443662547) (lf 16443662547)) (lf 3375485))) (node (node (node (lf 9740061028098481635332) (lf 107214597963828) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133602945163411) (lf 1116985074618368040) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 7453151213295266594824) (lf 51132995624981) (lf 51132995624981)) (node (lf 141304224653533) (lf 111063828348996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 46731190542357) (lf 123158389456992) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 8265105209906579554348) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553499295900) (lf 120955675049996) (lf 138553499295900) (lf 138553499295900)) (lf 3490073)) (node (node (lf 121508719730829) (lf 117653516156952) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115941660810297348) (lf 1135007169977614390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16644636840) (lf 891813885987192868) (lf 16644636840) (lf 16644636840)) (lf 3227987)) (node (node (lf 2751782921) (lf 85767544733724) (lf 2751782921) (lf 2751782921)) (node (lf 59929625469003) (lf 1004417075508805644) (lf 59929625469003) (lf 59929625469003)) (node (lf 112434676543674628493180980) (lf 107764085456946) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 94568939094040)))) (node (node (node (node (lf 1204357) (lf 878301993364799516) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 774711498374479912) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967751) (lf 134155384815652) (lf 131405666967751) (lf 131405666967751)) (node (lf 2039929) (lf 8117450199120411656248) (lf 2039929) (lf 2039929))) (node (node (lf 13624369291) (lf 1116999922186387510) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864357) (lf 1135001672419278892) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626072694859) (lf 103363220307976) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 7748542346939895201862) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 900812289282998296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126003273486385306) (lf 1008908577555300404) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1153045214564941984) (lf 9002812830075578630164) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309867)) (node (node (lf 122056529363094) (lf 756690502795198492) (lf 122056529363094) (lf 122056529363094)) (node (lf 113812943986823) (lf 109958679658568) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792233005) (lf 990902974870536228) (lf 68726792233005) (lf 68726792233005)) (lf 3473761))) (node (node (node (lf 2483134469) (lf 107213658619944) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 1008898681950601256) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192777) (lf 1062972119552196658) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389615675) (lf 120958627840056) (lf 8389615675) (lf 8389615675))) (node (node (lf 774704907278172292) (lf 13086916684) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107957911) (lf 7600959372857044434988) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 1062926485121433612) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034785) (lf 134153975529546) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 1116987273641295896) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 7516815412) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 107762072190996) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 1400995) (lf 8264916049926136627228) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 1117010363385823308) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 9002857875967457067046) (lf 16040911055) (lf 16040911055)) (lf 3277173))) (node (node (node (lf 2617368583) (lf 981891932693938220) (lf 2617368583) (lf 2617368583)) (node (lf 368681) (lf 927833887450169384) (lf 368681) (lf 368681)) (node (lf 102158438020456222074355730) (lf 1099000918181838922) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68726792364093) (lf 9002920938456868274236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10134659219) (lf 123158389325908) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 927836086876094508) (lf 31339772715033) (lf 31339772715033)) (node (lf 51132995575837) (lf 9002893890470824935436) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326217) (lf 8707854110164899299410) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280076) (lf 1008906378532012056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 138546787516468) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 936839987327189028) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 15503532199) (lf 837755298235498524) (lf 15503532199) (lf 15503532199)) (node (lf 1053962173398212802) (lf 123152819290196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 129753781469226) (lf 16846315731) (lf 16846315731)) (lf 3506557))) (node (node (node (lf 9740205152083657170948) (lf 113262784528436) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1089971177395601554) (lf 9150593959243499175976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045637) (lf 801715503818375176) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664527037) (lf 7748569367438147846212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 83418980840616371454885892) (lf 138551552344176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136351858475176) (lf 981879284283686956) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 9003001976861882023948) (lf 778327) (lf 778327)) (lf 3440925)) (node (node (lf 8117414157133615939724) (lf 136347495530520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 109964384813188) (lf 102260219150394) (lf 109964384813188) (lf 109964384813188)) (node (lf 7181262891) (lf 1098979471933243428) (lf 7181262891) (lf 7181262891)) (lf 3359063)) (node (node (lf 31338833158153) (lf 85769423781916) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 122605478903828) (lf 59928820162629) (lf 59928820162629)) (node (lf 16645005554) (lf 7748569357542543196210) (lf 16645005554) (lf 16645005554)) (lf 109964249595928)))) (node (node (node (node (lf 1204359) (lf 107212853379100) (lf 1204359) (lf 1204359)) (node (lf 3020251173) (lf 7600833269868454576168) (lf 3020251173) (lf 3020251173)) (node (lf 1071978771065200838) (lf 1004418176765280294) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1693423836756623416) (lf 108863999754296) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 42334217805837) (lf 107214866874426) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299797) (lf 7600878308063751618604) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 108860778528776) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 115462009143366) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598996) (lf 92366493253656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094124077) (lf 109956263641140) (lf 4094124077) (lf 4094124077)) (node (lf 876645) (lf 7748461254658811691028) (lf 876645) (lf 876645)) (lf 3309875)) (node (node (lf 6509830173) (lf 8264898035527627112476) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 963883575726948428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016824868412175078228012) (lf 1062963868517138468) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 1008913530189774888) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 8264961092519480180776) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751240) (lf 14966784056) (lf 123159329751240) (lf 123159329751240)) (node (lf 16980599003) (lf 7453367414664683094076) (lf 16980599003) (lf 16980599003))) (node (node (lf 14026907785) (lf 13087146060) (lf 14026907785) (lf 14026907785)) (node (lf 828762948696850582) (lf 8265042159511796252716) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605909) (lf 7231952416195958210572) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056865) (lf 115462680232016) (lf 1056865) (lf 1056865))) (node (node (lf 14698373275) (lf 109955995041816) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 1008919572671742004) (lf 139100906021037) (lf 139100906021037)) (node (lf 1089999768120737954) (lf 9002902902068126203924) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3408193)) (node (node (lf 88255274378863047984037892) (lf 837755296490618908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399305) (lf 123152819290188) (lf 14027399305) (lf 14027399305)) (node (lf 13577380161132323242064) (lf 7674755353052736733222) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3375481))) (node (node (node (lf 13355786375) (lf 1008913530458210348) (lf 13355786375) (lf 13355786375)) (node (lf 167133283975208) (lf 1008898681950797864) (lf 167133283975208) (lf 167133283975208)) (node (lf 133605361344659) (lf 1099000918718709842) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067245805) (lf 115461338054716) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 9150512896649229615148) (lf 3825639449) (lf 3825639449)) (node (lf 123709890977949) (lf 8117477196528920117260) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293453) (lf 134156257230956) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 1116994970222805016) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 8265042165009354391606) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 828760191729549348) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 15503515783) (lf 9297996768450533867548) (lf 15503515783) (lf 15503515783)) (node (lf 8634058124478159274122) (lf 1008923971792142422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 101167015591986) (lf 2007157) (lf 2007157)) (lf 3408255))) (node (node (node (lf 13490004101) (lf 123158389325876) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579221) (lf 9298275998224501112872) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509764628) (lf 1098953083654012936) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445872513900345131196) (lf 9002947964452679057476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10000416900) (lf 85765396856856) (lf 10000416900) (lf 10000416900)) (node (lf 67624059232307) (lf 1116987273641852972) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 846758097832935444) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 270359) (lf 1117005965339246616) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 1116994970222952506) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 990895278289027108) (lf 15906726059) (lf 15906726059)) (lf 3490135)) (node (node (lf 11342766217) (lf 927827292662120476) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162573) (lf 1004413777510744084) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147479) (lf 7231970454783723536440) (lf 8121147479) (lf 8121147479)) (lf 13086916632))))) (node (node (node (node (node (lf 155653) (lf 136350381572120) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 1134992876326518812) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 122607492284452) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 8117414170323392626744) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033271307) (lf 138551552344116) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 927836086473228332) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 97865662087176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056891) (lf 120959433146436) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 85769423388696) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 963870381587218484) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 1098959680723779604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260709)) (node (node (lf 10551960966120767406094) (lf 1117012562409111576) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 56629748359175) (lf 927851479636213832) (lf 56629748359175) (lf 56629748359175)) (node (lf 15772246187) (lf 990899676335603748) (lf 15772246187) (lf 15772246187)) (lf 3473755))) (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 9150359772062875484200) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 1062972119015325738) (lf 62127843434573) (lf 62127843434573)) (node (lf 17249018101) (lf 7748569360841078079544) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537246859) (lf 109964249694280) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 120955406614536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 114362765934666) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 900814488306286616) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 1117002666804314164) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 7674692292762348781588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408183)) (node (node (lf 15100813469) (lf 6715389547731715719196) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453701) (lf 119852807913548) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906717868) (lf 16375513124) (lf 15906717868) (lf 15906717868)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 900827139401121836) (lf 13221601413) (lf 13221601413)) (node (lf 129754989961356) (lf 8264979106917989695528) (lf 129754989961356) (lf 129754989961356)) (node (lf 63228026200147) (lf 1004417079266902084) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846250171) (lf 9002893916859104002108) (lf 16846250171) (lf 16846250171))) (node (node (lf 13959790728) (lf 981897981551394894) (lf 13959790728) (lf 13959790728)) (node (lf 1515577) (lf 94563637755948) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 8707691942095406694412) (lf 53332555767885) (lf 53332555767885)) (node (lf 3187075) (lf 134154378182736) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521685) (lf 123151745187864) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551150198940) (lf 136347495596084) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 115458653700116) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 56628540153895) (lf 85769423585308) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 1008919572671791182) (lf 58829979639883) (lf 58829979639883)) (node (lf 7718199347) (lf 129753513033766) (lf 7718199347) (lf 7718199347)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1116987276527599660) (lf 1122313) (lf 1122313)) (node (lf 92487031319406406267060242) (lf 927833889731887144) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056095482002) (lf 6567707497755597504520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224719085) (lf 108864805060676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 119859854573658) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1116987273641623596) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520860) (lf 9002947933666353479692) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3375385)) (node (node (lf 103914386137229) (lf 1117002666804314136) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943860034904130) (lf 1008906378532192310) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16644882632) (lf 11945787428) (lf 16644882632) (lf 16644882632)) (lf 3457359)) (node (node (lf 31338833174565) (lf 900805694897848348) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688581) (lf 14966390792) (lf 51132458688581) (lf 51132458688581)) (node (lf 64328208916533) (lf 103366038880306) (lf 64328208916533) (lf 64328208916533)) (lf 13087146019)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708756574732316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 1008892085954936860) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 122609640030244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781975) (lf 7674728341350577111096) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476770955) (lf 107214598209590) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 1008900880973856812) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 101164197019656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 9003002007648207601732) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 92362466721816) (lf 12282159239) (lf 12282159239)) (node (lf 846779546229620890) (lf 900822184887795764) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890896033) (lf 7231925398996240449556) (lf 123709890896033) (lf 123709890896033)) (lf 3211559)) (node (node (lf 1269911) (lf 138546787516440) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 1135017065582264392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930637) (lf 1098987168514752548) (lf 68727060930637) (lf 68727060930637)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 107213658423336) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 900812289283096616) (lf 7315234853) (lf 7315234853)) (node (lf 53331750395977) (lf 1004413779524010034) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284664) (lf 9002947957855609290808) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11610988677) (lf 109964249923656) (lf 11610988677) (lf 11610988677)) (node (lf 11437512781245968695318) (lf 837764094328520748) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224371956382669815962) (lf 765688905285795852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 9002956974950468698186) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 963864884028997656) (lf 10537361547) (lf 10537361547)) (node (lf 4094074909) (lf 117653516156980) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 7305793440084505690132) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 352291) (lf 7600833263271384809500) (lf 352291) (lf 352291)) (node (lf 1477224663142154248) (lf 138546787287116) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7584211023) (lf 101166210285606) (lf 7584211023) (lf 7584211023)) (lf 3457393))) (node (node (node (lf 1543577607) (lf 94568939421740) (lf 1543577607) (lf 1543577607)) (node (lf 1949866) (lf 8265042157312772997160) (lf 1949866) (lf 1949866)) (node (lf 50033618214931) (lf 1004418179181199434) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926889558125) (lf 111063291478076) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3422724115) (lf 1135020368882270286) (lf 3422724115) (lf 3422724115)) (node (lf 3825655849) (lf 94565516804140) (lf 3825655849) (lf 3825655849)) (node (lf 53332555702301) (lf 107761535320076) (lf 53332555702301) (lf 53332555702301)) (node (lf 3178761) (lf 120960372670546) (lf 3178761) (lf 3178761))) (node (node (lf 85835946946058649289785356) (lf 900819985864507416) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 1117015860944044084) (lf 1597507) (lf 1597507)) (node (lf 2023655) (lf 129752305074196) (lf 2023655) (lf 2023655)) (lf 3260741)) (node (node (lf 88859811120682653817520134) (lf 819740899725983772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 1117005965339525198) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443662515) (lf 103365502009386) (lf 16443662515) (lf 16443662515)) (lf 3391869))) (node (node (node (lf 9740205152082650513412) (lf 107214866432052) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133603213598867) (lf 1134999473396285480) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 81372987424776) (lf 64327135158341) (lf 64327135158341)) (node (lf 141304224653501) (lf 8117477227315245695044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 46732801155093) (lf 1117015865977405536) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416630952) (lf 963864885774172204) (lf 12416630952) (lf 12416630952)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (lf 3522841)) (node (node (lf 6936696433977169445004) (lf 119852807847960) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115943859833552900) (lf 927841586313281590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 936849882931986468) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 31338833174537) (lf 963856087936237596) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688525) (lf 1004418175020449804) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028083) (lf 9002893911361545863218) (lf 139104933028083) (lf 139104933028083)) (lf 107213926793240)))) (node (node (node (node (lf 1335429) (lf 900827138327379996) (lf 1335429) (lf 1335429)) (node (lf 15771984011) (lf 6715389554328785485864) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125297862) (lf 1004396186532397094) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693423836756623476) (lf 8707746009480191049784) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13624500363) (lf 1135014320695902262) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 6863008545114027376684) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 8117414143935113560072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 111063962566726) (lf 2105591) (lf 2105591))) (node (node (lf 31337759301641) (lf 92364077334552) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126002723126591642) (lf 102262098051124) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9445746397716005126304) (lf 6936804515414115024916) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178801)) (node (node (lf 1318945) (lf 7379454319987958022172) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1008916275210747976) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630956) (lf 1062960569982205988) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 927848736896958504) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 92366493351976) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 1099000916571226162) (lf 14027448521) (lf 14027448521)) (node (lf 8255135803) (lf 129754720993336) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301723147) (lf 117660831105100) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669491) (lf 900814489111822380) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 91268860657676) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056889) (lf 8707854105766852788298) (lf 1056889) (lf 1056889))) (node (node (lf 14698111123) (lf 1135001672419213336) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 136347495530548) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 8117450179329202356244) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 1466531) (lf 774704905331245084) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 1008926169741606988) (lf 13490512009) (lf 13490512009)) (node (lf 1958119) (lf 7674728331454972461094) (lf 1958119) (lf 1958119)) (lf 3309941))) (node (node (node (lf 4765048839) (lf 1008900880973791267) (lf 4765048839) (lf 4765048839)) (node (lf 7583670313) (lf 92364614500392) (lf 7583670313) (lf 7583670313)) (node (lf 133605361377491) (lf 14966980688) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672658419804) (lf 114361826410556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403094675) (lf 13087146068) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 7896134299634698403884) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 108861046964236) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178765) (lf 9003002015344788996178) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663780156267462668) (lf 100063074762776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1135043453861691444) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 11140382756) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 100616656707719) (lf 8264979100320919928860) (lf 100616656707719) (lf 100616656707719)) (node (lf 981897982089117834) (lf 1135030259721961556) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 134151828045866) (lf 16846315699) (lf 16846315699)) (lf 3539325))) (node (node (node (lf 11342520455) (lf 13086916660) (lf 11342520455) (lf 11342520455)) (node (lf 1089973376418857106) (lf 9298167911833444024360) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 846751500763168776) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664395965) (lf 114362363281476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85771907383428) (lf 1135043458626453624) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513960) (lf 1008900882047959084) (lf 16644513960) (lf 16644513960)) (node (lf 778319) (lf 9003074034455920082956) (lf 778319) (lf 778319)) (lf 3490077)) (node (node (lf 8117414155484147122316) (lf 138546787221528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 109964384813188) (lf 963872580610654266) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040960235) (lf 882808885621522468) (lf 16040960235) (lf 16040960235)) (lf 3408215)) (node (node (lf 3825541129) (lf 1116978477548535836) (lf 3825541129) (lf 3825541129)) (node (lf 44535388872717) (lf 1004400583371014164) (lf 44535388872717) (lf 44535388872717)) (node (lf 16913441010) (lf 114361155321906) (lf 16913441010) (lf 16913441010)) (lf 10939367448)))) (node (node (node (node (lf 1335431) (lf 963877533110681628) (lf 1335431) (lf 1335431)) (node (lf 4094009387) (lf 774711500521963560) (lf 4094009387) (lf 4094009387)) (node (lf 1071978770998051014) (lf 14966636582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693423836756607032) (lf 9002902921859335503928) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 9887797121270128132100) (lf 1116999922454822970) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 819749695819005996) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439131) (lf 111059801817096) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 120959567364166) (lf 2056431) (lf 2056431))) (node (node (lf 10330428896601853558792) (lf 1116985074618007576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124061) (lf 927851479636181044) (lf 4094124061) (lf 4094124061)) (node (lf 942181) (lf 101165002326036) (lf 942181) (lf 942181)) (lf 3326259)) (node (node (lf 270361) (lf 756690506821730332) (lf 270361) (lf 270361)) (node (lf 8486430125394151096454) (lf 981897974504865868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623227781164) (lf 1098992666072973348) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3195235))) (node (node (node (lf 9463472261) (lf 107213658914856) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 819747498674798632) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 1004411581171810364) (lf 1728595) (lf 1728595)) (node (lf 16980598971) (lf 7674728343549600366652) (lf 16980598971) (lf 16980598971))) (node (node (lf 14027071629) (lf 136352529055820) (lf 14027071629) (lf 14027071629)) (node (lf 1107986675685277862) (lf 900814490990870572) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398294557) (lf 7453313345080875483148) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050873) (lf 8707809073069113884752) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 5100699672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 113257214492724) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 111060607123476) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 88255274414891845003001860) (lf 900805692213329948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 936859236700815496) (lf 1135030259721961548) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1990771) (lf 114360350015526) (lf 1990771) (lf 1990771)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 94565516541987) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 92366493548584) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113218) (lf 14967079004) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105067245757) (lf 120958896275516) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161207443) (lf 117660831318102) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 9298086849239174463532) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 8707773006888699510796) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326221) (lf 9003074078436385194076) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 109956263641112) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 900819988549009462) (lf 1728707) (lf 1728707)) (node (lf 16711999689) (lf 846774590507466788) (lf 16711999689) (lf 16711999689)) (lf 3260747)) (node (node (lf 127005875298439) (lf 900805692481929244) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388921925) (lf 1008926170815397978) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867093) (lf 8707691962986127622194) (lf 68727597867093) (lf 68727597867093)) (lf 3441023))) (node (node (node (lf 13490266249) (lf 10939662388) (lf 13490266249) (lf 13490266249)) (node (lf 64325255864371) (lf 819749693805723692) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345000124) (lf 115461874925636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85771907383428) (lf 900805692213133336) (lf 85771907383428) (lf 85771907383428)) (node (lf 11584825526706189451290) (lf 900819985864507444) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1827023) (lf 882786895388770324) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 270351) (lf 123151745450008) (lf 270351) (lf 270351)) (node (lf 56630151028807) (lf 1135009369000869946) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943819) (lf 1098981670956531748) (lf 16040943819) (lf 16040943819)) (lf 3539287)) (node (node (lf 12416524425) (lf 981870486714220572) (lf 12416524425) (lf 12416524425)) (node (lf 59929625468997) (lf 1004418175557320724) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147447) (lf 7453331383668640809016) (lf 8121147447) (lf 8121147447)) (lf 117658683621400))))) (node (node (node (node (node (lf 90119) (lf 136352529055768) (lf 90119) (lf 90119)) (node (lf 12550774955) (lf 8265123215508996046876) (lf 12550774955) (lf 12550774955)) (node (lf 61028331806791) (lf 122608163455012) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712130743) (lf 8707709980683172020280) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885804043) (lf 900827140072210486) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 94563637559340) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 9002812823478508863496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056887) (lf 129755526299716) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1116978477548142616) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 1008906378532012084) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 91269397528596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309861)) (node (node (lf 1319067) (lf 123152819290136) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 109956800544840) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 1062957271447273508) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 1135014318951071772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 9297933724652820332584) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 1004403883919212594) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303956283577) (lf 114361557975096) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11610988683) (lf 963880284506996808) (lf 11610988683) (lf 11610988683)) (node (lf 30239992635415) (lf 9297978762848117375020) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 129751499767816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058960071049438) (lf 8117504252211544850506) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 6107144219) (lf 94563100622872) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 1135017065582231604) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 103364025614356) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 1843361) (lf 6862963500321660567580) (lf 1843361) (lf 1843361)) (node (lf 40136939708425) (lf 123151745450060) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371817644) (lf 1062970465587003428) (lf 138554371817644) (lf 138554371817644)) (lf 3342701))) (node (node (node (lf 13221666949) (lf 107213927055404) (lf 13221666949) (lf 13221666949)) (node (lf 16040419495) (lf 9150422822457658785832) (lf 16040419495) (lf 16040419495)) (node (lf 50033483997203) (lf 14966882372) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846119099) (lf 108864268189756) (lf 16846119099) (lf 16846119099))) (node (node (lf 13959954572) (lf 1008919579315667022) (lf 13959954572) (lf 13959954572)) (node (lf 3825655861) (lf 963864884029259820) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057749) (lf 103363488743436) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 8707854109065387671632) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 7516618776) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150084252) (lf 138546787287092) (lf 138551150084252) (lf 138551150084252)) (node (lf 6778560549) (lf 8117513229723985657876) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 10846928731713944436742) (lf 1116978477548339228) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 50033081278475) (lf 113257214541902) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577896691) (lf 134151559610406) (lf 16577896691) (lf 16577896691)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 1116999921515298860) (lf 40133852209157) (lf 40133852209157)) (node (lf 102816619585683) (lf 1008898681950863400) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 6789068426640514777096) (lf 51132995625029) (lf 51132995625029)) (node (lf 141304224719069) (lf 7674755369545411149892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46730922074131) (lf 1117012567442522202) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120639513) (lf 1135001672419541036) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 115458116829196) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3408153)) (node (node (lf 121506572181645) (lf 113254932774936) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 100063074943030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16644882600) (lf 1098976173398310948) (lf 16644882600) (lf 16644882600)) (lf 3490127)) (node (node (lf 22542605918217) (lf 9298059818845317169180) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 1004396184787566604) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434676557187077582389332) (lf 9002857882564526833714) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107212852920344)))) (node (node (node (node (lf 1106053) (lf 878296495806578716) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 9298167905236374257692) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 1826852) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781943) (lf 7748515317645549535288) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 1008913531129298998) (lf 13624254603) (lf 13624254603)) (node (lf 64325524332597) (lf 94565516607532) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 7231970428395444469768) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 9003074065242245660740) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 819747494782369816) (lf 14429642887) (lf 14429642887)) (node (lf 1126003273486450858) (lf 102259682132020) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1153045214564942032) (lf 7305712375291212873748) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309863)) (node (node (lf 1826971) (lf 1135043453861691416) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 8265069196502723313736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930605) (lf 936859778536783908) (lf 68727060930605) (lf 68727060930605)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 878304193193394216) (lf 4630585349) (lf 4630585349)) (node (lf 7315365933) (lf 92364077432872) (lf 7315365933) (lf 7315365933)) (node (lf 62127843418185) (lf 1004417078058942514) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056315) (lf 115461069619256) (lf 2056315) (lf 2056315))) (node (node (lf 11611119757) (lf 1135017070347386952) (lf 11611119757) (lf 11611119757)) (node (lf 11437512781245968597014) (lf 837764096207568940) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1810525) (lf 936825693676011532) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 120959835799626) (lf 1056893) (lf 1056893))) (node (node (lf 12550643867) (lf 1008900880973791256) (lf 12550643867) (lf 12550643867)) (node (lf 8389107765) (lf 119852807847988) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 7674728321559367811092) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 417827) (lf 774704903452196892) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 1008923970718318668) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 7231970444888118886438) (lf 16040943823) (lf 16040943823)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 107213927120940) (lf 2617319431) (lf 2617319431)) (node (lf 1949862) (lf 900812291967615016) (lf 1949862) (lf 1949862)) (node (lf 102158438002440724053245970) (lf 14966931530) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329366109) (lf 8117477222917199183932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 117660831105108) (lf 5570207763) (lf 5570207763)) (node (lf 3825655833) (lf 1116987273641558060) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 8117450174931155845132) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211529) (lf 129756465823826) (lf 3211529) (lf 3211529))) (node (node (lf 85837127537679366701088780) (lf 100060658843672) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 1135030259721961524) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 134150351650836) (lf 1892551) (lf 1892551)) (lf 3293509)) (node (node (lf 12282306727) (lf 819740901605031964) (lf 12282306727) (lf 12282306727)) (node (lf 99740291233317385788735498) (lf 1135020364117442638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 107763548586026) (lf 16577880275) (lf 16577880275)) (lf 3416479))) (node (node (node (lf 79791760605869319544422404) (lf 109964249595956) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 837769598262853778) (lf 963862686750916648) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 46734814781461) (lf 8707529810309797806088) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224522429) (lf 8707773037675025088580) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 46732801187861) (lf 1135030264486920288) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475176) (lf 9150548925446248644652) (lf 136351858475176) (lf 136351858475176)) (node (lf 794719) (lf 134149814779916) (lf 794719) (lf 794719)) (lf 3375389)) (node (node (lf 8117288054694580748428) (lf 123151745384472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13423386818) (lf 1008906379606097974) (lf 13423386818) (lf 13423386818)) (node (lf 7315742795) (lf 12348489764) (lf 7315742795) (lf 7315742795)) (lf 3342675)) (node (node (lf 3825541157) (lf 981870486714155036) (lf 3825541157) (lf 3825541157)) (node (lf 59928551710733) (lf 14966423564) (lf 59928551710733) (lf 59928551710733)) (node (lf 138555110105330) (lf 108863597101106) (lf 138555110105330) (lf 138555110105330)) (lf 13086654488)))) (node (node (node (node (lf 1597573) (lf 107212853313564) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 7379472340983537303592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 999913480378728646) (lf 1004400584578973734) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13872528070710259515448) (lf 9002893914660080746552) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 909820593553113227) (lf 900827140340645946) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 33538661720085) (lf 7379517379178834346028) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357895706) (lf 9002857859474782650376) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 114362497499206) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 92364614205464) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 1116994970222805044) (lf 1548349) (lf 1548349)) (node (lf 1153045214564843680) (lf 7231952420594004721684) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162419)) (node (node (lf 2214830105) (lf 756690504405811228) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 1135017065582559304) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016382146554406048989228) (lf 13959299108) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 107213658685480) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 1116985074618105896) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206735) (lf 1004406083345154104) (lf 15101206735) (lf 15101206735)) (node (lf 16980599027) (lf 134152767569976) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301723143) (lf 119859854393420) (lf 5301723143) (lf 5301723143)) (node (lf 101717107859607) (lf 7896107278036934131756) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 8707628891700623392780) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 9003002010946742485066) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 100059182432280) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 138546787221556) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 9002893894868871446548) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 9150359765465805717532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 119854284357708) (lf 14027399365) (lf 14027399365)) (node (lf 1958095) (lf 107763280150566) (lf 1958095) (lf 1958095)) (lf 3342709))) (node (node (node (lf 10134560903) (lf 1008900885470511148) (lf 10134560903) (lf 10134560903)) (node (lf 925741) (lf 963862685006004264) (lf 925741) (lf 925741)) (node (lf 120410953375891) (lf 14966997074) (lf 120410953375891) (lf 120410953375891)) (node (lf 114852675792889672658288700) (lf 8117504244514963456060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013707411) (lf 136352529055828) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 8265069181109560524844) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718491165) (lf 7674755338759085572108) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195149) (lf 129757136912476) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736230924) (lf 1116992771199516696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 837769591349788726) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 11408850980) (lf 16577781959) (lf 16577781959)) (lf 3424585)) (node (node (lf 12282290311) (lf 837755300114546716) (lf 12282290311) (lf 12282290311)) (node (lf 1053955576127045770) (lf 138546787516500) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 6936804531906789441586) (lf 16309182643) (lf 16309182643)) (lf 3359103))) (node (node (node (lf 13490004103) (lf 117660831105076) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286643) (lf 1116985074618597416) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045589) (lf 936823494652755976) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104127525053) (lf 8117504248913009967172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85771907383428) (lf 756690501989793816) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 801722100888141844) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 8117414157133615890572) (lf 1008919572671741976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13222035588) (lf 981886979388571706) (lf 13222035588) (lf 13222035588)) (node (lf 16846266603) (lf 936852081955274788) (lf 16846266603) (lf 16846266603)) (lf 3424599)) (node (node (lf 101716168335497) (lf 1134992876326453276) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625501773) (lf 1004410478975811604) (lf 59929625501773) (lf 59929625501773)) (node (lf 16913465589) (lf 120958225186866) (lf 16913465589) (lf 16913465589)) (lf 13086851096)))) (node (node (node (node (lf 1597575) (lf 981891931620196380) (lf 1597575) (lf 1597575)) (node (lf 3020251149) (lf 7895981175048344272936) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 1004400584847409194) (lf 1712209) (lf 1712209)) (node (lf 16712130805) (lf 111063023042616) (lf 16712130805) (lf 16712130805))) (node (node (lf 9887797121271134789642) (lf 109962102145096) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93089501971846011145191444) (lf 7896026213243641315372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003542139083) (lf 114358336749576) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 129755660517446) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598984) (lf 1134999473395925016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 109956800512052) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 8707691946493453205524) (lf 876647) (lf 876647)) (lf 3391797)) (node (node (lf 6509830169) (lf 9150341751067296202780) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 1008919572671742028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639725) (lf 14093533220) (lf 139104127639725) (lf 139104127639725)) (lf 3309923))) (node (node (node (lf 10000343173) (lf 107213926858796) (lf 10000343173) (lf 10000343173)) (node (lf 103365704237196) (lf 7379535391378320605224) (lf 103365704237196) (lf 103365704237196)) (node (lf 50033618231379) (lf 1004413780195098684) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315739) (lf 107764756545596) (lf 16846315739) (lf 16846315739))) (node (node (lf 14027071625) (lf 138551552344140) (lf 14027071625) (lf 14027071625)) (node (lf 1107986675685277846) (lf 9150485875051465343020) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605901) (lf 7674674273965792755724) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050849) (lf 9002956978249003581520) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 113254932578328) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 1117005965339246644) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 114359142055956) (lf 7315693637) (lf 7315693637)) (lf 3473729)) (node (node (lf 88255274414894044026257412) (lf 85767007666204) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033081294923) (lf 136347495825484) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 8707800042780114944038) (lf 7852679251) (lf 7852679251)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 94568939651116) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 1116985074618302504) (lf 32439284441139) (lf 32439284441139)) (node (lf 981902380672499858) (lf 15839518828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139105067180253) (lf 129754989428796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013756563) (lf 1117010368419266646) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 963864884029325356) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103322218653) (lf 9002920912068589207564) (lf 139103322218653) (lf 139103322218653)) (lf 3277077)) (node (node (lf 88521223348365) (lf 109956800512024) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 100061195894838) (lf 1613893) (lf 1613893)) (node (lf 16711999657) (lf 882803388063301668) (lf 16711999657) (lf 16711999657)) (lf 3293515)) (node (node (lf 8486322021408760414342) (lf 7600959364060951412764) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140427) (lf 9298167939321234718810) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727597867061) (lf 9002839868166017318962) (lf 68727597867061) (lf 68727597867061)) (lf 3506559))) (node (node (node (lf 900812293645844612) (lf 13087146036) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538661834789) (lf 837764092583641132) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672278) (lf 93467615510536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513899808129212) (lf 8117513256112264724548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10470203524) (lf 85767007469592) (lf 10470203524) (lf 10470203524)) (node (lf 11585104750433446281258) (lf 100060658843700) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1843297) (lf 891794094777729044) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 221207) (lf 7516880920) (lf 221207) (lf 221207)) (node (lf 43435608825863) (lf 1008908577555513402) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943787) (lf 909834881834975268) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 101166412513416) (lf 1008892084881096732) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132458639373) (lf 14966489108) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986667575) (lf 7674692312553558081592) (lf 7986667575) (lf 7986667575)) (lf 117660831105048))))))
set_option maxRecDepth 524288 in
private def p26704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd542284fc789de1412280c4ef0a01140e27785029f8706847e1437586ae0dd207fc4f901fd15660d885589dcb0d5c77242058ae608127aec35b1eb93d962eb8f649ea30d6c7a84f338a823cca794c1b51e513c161ad8f04871b0d441c6437386ae0dca78ec3571e393c1e26e8f06883b13f420e44a589f212921b8c35706e10dbe1ab836e87b70d6c1ed43d586b60f521e9c35b07a53c060da8f00882f13f420b441589fa105220dc4fd0835077e0d881de842f06cc10b426f836a09ba139c1b504e511961ae846488bf0d7422f439f86b20e7a246c4fb0919122e27d848a891313ec2444271836a09c213ac1b504e90e861ac83a0873b0d641ce439986b20e621cdc35907350f5e1ad83d687b30d6c1ec446386ba118a242c4fb0909121e27d84868a2713dc28944ad89f212b2254c4f90951129e27c84a6895713e42554ef386b63bca288c4f70a21143e27b850e8a2b13dc28a4f9f86b23f1a22ec35d08b93e2e0d98f8a8a7314e47cf4f2389f63c8a0bbc1b502ed1d7e022875e856f06c415b4047808e0dda7eac11b1fa71e44374c7bf0dd13f4606c80fc9f9f00e41b5477b8f2e1dea393c7bf0e4d3f362f4836b0f6b1d3c3da4fcb819a3e927e4c6e10f693f1e030855b07413f167a98fae86d70d3c1b54fc389de1aec2824fc18d7613240758faf1ea63ef27dfcfbf08e211b46994fbf9a8a11e473e446186ba11827dec199063a04940a84fbb88e239fa7dcc6b309e63ed421f877f0f021f643e7878d0eea14140bd847e9f6f066c3cc81510def1d1437b4fb5825218d421f84949f67084c187450989de14221bac04106e93ec63c887bd8f7e1ef27d7c4ef033613242824fad8aa2159a7d5c3e70802337a7d4cd511d1a11bc76a4fa78d2a1a6c33c4fa5869e00e40788f7b06d511862eb80e308c13e8e18e895a9f430c7444e4f9f8a56007c0ef4f9d8aaa15627cdcd9f08ce360a2acc05903bd117627c84fb08b915562ac85550d4d3e66103830e84c306bc1304f9788de32627cac63d06213e4e652846b19453e461ae84608da31e2c3684f8f8c7a0c4a7c6c12f02e53e2e2c28095042d3e2635485df0cad3e1e0d180af018d33c61258cdb8b6a16c429d4367869e0d9a667ccdb1f0e333c1f38cf09f0f336c7c383e519a13e1e1f58cdb99ba336c1fe8cc89f0b3bec7c282cf05ce2c2a7c2cefb12920b4449b4f838b92173418a4f8187da0fa47454f7f8b9217341874205835a0224102474f8f161d3a370c78b0dc10ba617485e89efb19cc2f84f7b8ea21b8e39b86e299c7156c6714f7981de0542128c5510c71076e34e81db04a13dde76b83e707de3a147728cea883313dc21b84189eeb1abc1a54f73869e0fcc29f83689ee31c4437f4f6f8c721af43534f6d86b213f427d83a09ed7069c0644f698c4618ac35347178f8e1c5a29ec53d0a8a1504747453d9b0e14f46c44ecb9ed239e42a18eca9ed314f429f8e7a9ecf14ec2f685a09ecb038c23247498d9e1d227b1c02f06d13d8673a83fd1d813d7e0138f0904d60afa7aec08f07a93d6e27d8f0b004e04ac0c94f5989de141c0a78f538f1e1bc63e786f08c7318e431b853a9e0b023c1eb4ce383623c1266bccd71cf23d4c7334cd799ae0fa41f38ce299af3aa42008cd69eaf18a42b34f55824e125a7a9c3ef07ce332a787c4fd1e1d3d4604783d89e9f15e42d24f4d8e821e563cb87949e97010c78880269e9318d409483009e8f13e432386a686e7011c1b941778bae038c139417582ea061c0bb4f45851211e406680f2871b152402a838c9e87079c7a0c1bb1e7f01b43e4c7010d9f1f243674f3d8872145a79dc16501e93ce610c80b29e6f19dc2d44f358112080a799c1a9006608d40df4f318176389a797c3690b363cb63a587a58f721e92795c59d1c3d1d663ac87c70e8d3ca62ea864704e93c9e23880cf01e53c962a2829d037d3c8e308811109111be60cd81850a0a1be43ec878c9e431c1436fc7a90dbd3c7e30f86250d4d3c7602283729e3704142fd811f0c363c6637587970f853c5e0c4824f0d420b02789c1030bfa0abc30d87230fb21eea07fc63b095103e607f801301f1145e27b85168b3b0d6c78942b78aa207e415b805d03bd16662ce851b0b313c5678880f49e27161404a83d69e23035406981929e1f16dc20c468389fa16dc20e46818d021a4c3414ef5836a3bd23b6c4fd08311d563c587548ea71f1c3ac46c58d8a1d4a1bbc35706ed1c463e387108d8f1b1c3b6470d8e1a1f2438c4f0d8f921c323afc357076e0dca364c6c90ebd1c2e3e3870a9e17042c08780269e13043408480269e0f18ec09884a89e0b01840ef4f038e5a1f643e54f0181ae09ca77fc07500f2009a77ec20904993bee16e82c705b6255a65bc22d0456086c65b4ef99b4608c46584ef79c22119c7174ef581ae17341394ef3825a04c41ec4eef9dde388c2008e0a9ddf0fbc1f48e149dd70d6c1ab8eeb1ca2100471d4eeb87de0fa472141bb835206ea6efcddf1dd63bbc6be82791bcd377e6ef828f04ee0a2c6b34ef18d2604bc1884eef84fa0a4c6ae4eed892222da775ceeb1bbf377c14182991ab5377e6b9827f1bbd3bae6b48dd7050e3822774c43308522e7a773c2db05ba201a5c7c42f086210945c74ee5808a0dda771c04301f93b867708ced07fe3b5a770c40107fa33aa76fc1a10695) (q (ReplayFast.packedGroup 6 0xc7458b902f16aa1afc818502f863a18cc26b86590dee417258bcb5101ca161c2c68b550d7e40bc33f869d049e074c2b2473f84ae2a4435c85ad01ca220c440902520b208fc1038b17063a0d2c39f90618f5a16ea82cc257152203942c382449fcf1afc7f34f25825604b477f4b0b96a2220c4408b4d0d6e2cd40d0825904ae28dc5489059138e068c05780c11e4a4094032807d089e252421d87910b6e1ba408f824f0206073c585505996a2095c5488259146e2d340d08b350d6e03944418881099a113c3c787990de21d0c82e902520b23b7c0c3831d066a2c5c5aa905f840e3e3a82ec0e51106220404c903d20b72c5c80782070d3a092418981d10266406282ccb51169a1adc44188810182409403e8edf08760c742db900f162d415e0558f5aa0ab08047f6c1251fd9414e095812d004d3c9607284af09663c927f6c3291fd941460978f8ea09f14247e98120a09b1a5434d867e8f4f1b743d3504b877e393a824c6090d4d411e32083110ba317443535045825e40da821c207162d3c967928172a0831b0c37f81bea07f171c2f9503d824a0c740a9503b8f221d5c1d65039899e1ab42275037840e403c81ac69d062540b60928fed8c660c0a5a4c1a10d76142228ac7b30e75039659a8515205a069427b8b511fda0c5c44188810d72095c548833f067202bc5aa8b17018216343198949204a01940ce8f750e7a1cec37487b30cb212bc25f8b490262064c0b7810101ca04627f9c1811fe540b65a88515169a408481a833f205940d65aa8b4d16a22cd426581a10d6e3fb418b88831102113c12b879915221d0c8128f74a06714247e9811ea063144c817c125095e13640a98b490dde1dfc797451596a21454816c257152140ae124824f205316c410b500d80ca03227f0c7090ea13f5e26c85129e5f18d41df84968a2b0c5c4e38fe1169a403435f81a71fda220c4408f2f0a2a12bc7b5902500ca3f5c4a4500780f202b40624f2f9fc22d3480686bf034e3cbc7f08b4d086e2cfc59a89c7201a1afc0d3833b162e25248038512a04b0b147c29025039e01e40ff502786963ed408f5025858a3e140e78249049e082435090239e120b02803c12509b22d145a480eb077e18d47de9007092d3f865a88fe1204310c459a501f80fa03127f0cb51201a0cec58b89c71fc21ae409281991fda0c5c227878d0f321cb43a18edf058a3e140e78249049e080435082fd04ba0af2806d00d068d407632384aca01b40345a8501b847a031280cc0ad014e009a80bc4eb095540561bd85ff020e1202806c9c716aa40345a68b35099e1ab40cd8fed062e10c42c6844f0f1e1e643d987430cb218cc58b8f75040e0924809c1cf1f094046320813304da0c52806d00d0d2e0d1c1a2900f840e0932806cb51068e3ee45aa89c7068a2cd427b8fed062e069c21c8437167e402c5a4813b0c8e081c126819304920c5435085b500ba073c0bb80db073a1214089500b8b1a1aac26b81270c620efc32c8ff9092d1bce37990098dd2046a803c77f0ddd1f5632c86f78dee1f52802c41f085e2c94801c07d1ed54006094863506053d0e7a1844e9fff069426f85149ffb04c42554ffb8ab60e7a7fcc7370fa53fde09d864709553fd607581509fe70c0c7f8c20104993fbe0cd844e9fdb2d4412c8a369fd71d047f4c7950a113f9e26f8f9c9fcb3d4c0a94fe39e9a113a7f0c4cd16693f7e31d84aa9fbb16b41bd840c9fb71b0c3a34fd9834e144a7ebc19709b22d145a480eb024e04840a886f10dcd3f3621c8fb9834e145a7dac6eb0e813e760d285129f030dec1d64f638b6e09327acc25916a13d562a885589e8b1b1c3a64f438cb23cd63d9878e9e5f12bc2894f2582622d2202bc05703253c4e2a785668fc3150c7e647458c621d123efc7350f311f7607185d704e91f6e04c80c48df313bc37c47d9869e3cba3e7c5fb1f711f360d88f9c8f8f066c7ac47bf805a3d0a282c6b30a091ee616b8f128f5f13c47da479787de3e02128c1b104a11e2e1a78f628f0f15cc79a474589e23d52283c0371e490f3e01c8f44836f06a40db4203835a080a1a9c353079d113e2778506839b06ac0e641c9835607220e5c1ab0395071e0d581c687970d4c1e541bd835206f20dcc1a9037106fe0d481be84cb06bc1324263835e098a1b4c34f06d10d961a7836486db0d3c1b6435586aa113a1c5c35107150e3e1a8838e88a70d54229449789e2125a205c4f508151b2e3a286ca8e871d143a147358e8a1cd2395c7450e551bb63a286ec830b1e5c0c246f58f2e1bd23b3c7970ecd1cde3cb87868dd71e5c375400d8e6e0032384c7370e111b7639b86dc8da71cdc369471d8e6e1c7236dc78b0db51eb63d787ac8ecb1ebc3b247218f7e1c823bbc7bf0eed1d5e3df87568f671f3c3e647818f9e1e023b8c7cf0ee11cbe3e7872e8e3f1f3c38f479d8fb21e723bfc7d90efd1dce3ec87728ec71f643b1472d8fb21cb2391c7d90e451ea63d487b28eb71ee43ad46d98f721b623cdc7c70f351b0e3e386c28ed31f1c3b446918fc21a423ebc7db0d211e863ef86908f3f1f74348479d8fae1a42292c79d0a491e6e3cd85248dfb1e8429246fb8f3e14920c2c6fb03091b2e37e8184801b1b2c00646c38d86003224ac4f1092911fe279847e890313cc240440d89ea1032774c42f1dd10f361a983cc88a3) (ReplayFast.packedGroup 6 0x19d4272515b8b9a09d28acc4f709f2455e32484e6a2ab108c2158970816f259c2188978816b02d405b86c2a2a713ec27c8f64a2a30b0c178514f87fe0db27e4cfc90bd52fb678e80c08a2b145432b4be98f9201ca065c4fb09f2032c06780cd17da2fa42eb8464a29b19c4270514b89f613e48a5445d8b9611728a5c0d908bd45265f68be91ecb0d747b251478cee05a4272514589f213f48a1c57907a5450602d839aa27f281425a89fca12b191c09d83128b2f15bc29f85968b87170c31982629ff701847fd5093a12a424c4ef513d85ee085a89dc055039544862a89120a1fb149c2b24c73810a0fb487e4c65846a141a631cc65050e0a246314c6598ca0a7463951398b42149c2bb85751ed2159289bc54f073944d631d84a4a26712445d251318af608e42d3512f8af61692896c57907ad44ae2c283d8810302040c25129810a0fbc04e512789c204c4275512589c213ac891c1310959446e042856f2235448615881dea23f10dc1ce511da21606ea88dc3ef079544662008368a11718448455117807606fa88ac20d026e0c3228ec51d037d444e02180fd222300840594f459e8a0db2887c1e3037544360de81cd22173c343805105865217aa386d1070c2d146638b86fe8393441437f81bd0a3a1464130870d0391441638587172209442606885c508a1166e1f3856f0b35441e3a187c480a706ac0438053001944160e4852104c13cb638581ca8b2f0db47968596a20719dc2d3510188da17a287fc235037543f624883cca1f7172c7c850f9837a3f841b450f7805e0dac3a4806ca1eb149c2d050f382d203da878c52f0b413c6678c811aa19315e47824a29a19228a27e5c4791f9542d601b811703e642d2877cfff037943b6028811700dd43ae041809ca1d315cc1e54fe99fd21ca2873c49113dd43964c284b313111f263e481baa1c715e47a850e1876e0dca86fc4991ea1437604485730799436e39486eb02351c6e2e585ee8dc315e42d042e9859e2a92078c5c1019a0ba4130871b0e2e1b843d880f105ce17a2174c2d1059e436a169c5c1019a0b4c130871b0e2e1b843d882d585d203c2169c2d305aa436e0788fc90bd12c6618e8b188db31b6438150d982ce3b8a86bc6710be943564dd831f13913c8601b80f11e4206f2869c5c501a20d52868cafd059e24ea867c1bf0bd243363d48704808301041bb50cb8b8217a2864c2cd059e2432863c32f1ee94316319879ca1871c8c39c50c19fc206ea85fc529073a175285ec1b30362092a2eac459091917462ea85d08cb318cc32c4d199a3238b414e8d6c9dfb3bf401350bb849a093c10581d30a7542e634b8516a16f15ec2d050b580de1f240de50b38276191c2544f358d5a3cd2858c6c10c5942be0928633060142b619d8f8ea15717fc08382aea15304142fd847ea14f1c9c39850a5832e135c3ea50a38e121bf2850c58d1229427e4c787d512b542762158928a137151c1b54b35824a0ca459a47d586521f5259acb352059426628490910e561e6284bcf0b09153d2e04681b31e954256219842713f5424e21589e49fcb3f947e3509185ae040c2fe82aea0db0494194863320d9423e7c581b3095a024409a82170a62009a77ccef9045a08ac676508d8c6616b43ce508b82221232844c5fb0c2d3ad60818105153d39b666787971cda100475a508781c203740c950859d6233b41f48e86a10724d42c68930931b420c2c8898ca107164c2c789709fa73f4c08c4ee19dc23a12840c3bb0ad541fe26584cd098a281283ec103020a2d82819c19f206541ee0078019016541e60ce832f0d5e0b6c1a55077825e064a83ac12f062541ce2db841aa0e31ed42f34b4d820e2d327f9cff31bbd41be397873aa0a30cf4828506d8e5a0c0a7cac12f1f2941ae2e685f2a0d3049c25e8f78966b2cd40a9505f825e417a82cd059026a09ba833c5b7049d41660bb905904e141962c18216a0c703a40cb8150a0bb18c432c46f38de6055a82dcb3502a141662ea84a88577042415d504384be3d22810c25f06014016263819f1e691a4608386909fe7035c1374f538222122a79acfc71e6a195a348c4f30bfe097c156872b0d213d0e3568f429e7b0d741ad84a696a316ac7f94b4d8bfe0ab25a2c13503251bde37b8152966b1bd439947d5824a18cc3ea8152964b073c1244a91839e093a51bc09d0dba1d42072cb5101ca096451b8a91169a401459a4a91a04203924e3ce611a4e11e471f48819e6a3f1a39fc1a70d7e3cf2072c0e50e7e02bc440473f8e7e03940d180c682e704c426d81729293035c07d40e581ca2206548825716a103965a880e5166a02b44e3873f04b228dc4408b4d1ed601f45a2837101f22c944a4836101d634ba440c259146e1ae40728b35138e0664266844f1ea64172072c9c703321cfc59a8b510d72031c0d38b4d099a113c0728881063a410c11f5025834e1afc28b48838a5e17ca440c1990f321d0c1a58883110209648128a36a0631e043c7502f8dea1d027ffcfe106d53d6635f8ffe96ab1a748074b3f8ee61e342844b0b83ae099c013473f96162d44072888311023d6412b8a3715222cfc4e381990e7d2cfe0d384f7015e030411f8209162f3bfc0958f1102d91cfe5a8825715222c2c7ac8a37166a10dc59f843901ca220c44089c70e7e416c04c89c716a2095c54886b9034e))) (q (q (ReplayFast.packedGroup 6 0x495609d813308c5447601d911d227547d68fa81baa21744ec88581bca4a704441605251a1222a6a927c6b10f71493601d81bca4971ef430a4f2d9e5a1bfa920c03b248147d68fa86fea277152489d5249862e0c42923c199066a3dd2915c0c124560312922c3611d0d490e8438462a48343048e7505d8856288236cc0330db243aa643c03300061b6636c81ba8def049c37b905c98e3329c74383a71d3d0466074811898c7318c6388285190d48fe21f8ed0a173069c85c417b88462b320bcd061089d05560aa817902ad04863528f0920ee064c815812b03ae009a08ec12102f6047291ec17f02a148ee0998efea3d3095c51e51e7a3ce039458482d7128d479e8f382e1059625528f3cb710592262a813c0610b6e46ca6d3c2db146936565328cb314e1363612991e8947b246c1678a3c8463094c8f3421f8462087a6b0c19d204d33fe6c68cff051235825c6c58f0b222e326c3cc791b2e0eac6c14d5982760c525cbcb970b262e2a04fc09f1b2a361c1f28da69967108c52e47558eaa31e2110cda30442355a656c04f0e91087e6ac821f196508c61188221195931ee6318c7aa1871ad40ce90c2a473441c30d5237877e336291ac19f0bfa040c35985090f221ba439387bd238a046c1448616a46716dc21d5231886e3daa917c1a308760322916c10501da107c8fe522b834e10ea914c6a90bbe185a913c011003201fa912c1a1084e3faa911c6b32443067c284521f886a03223aac1eb1aa91c3e1f3878a871b1c3c3aa838ca43b2b042c68ab0a437022c0ad80b2a433096450b521798f2360c1d38d8aa42b014487b521385ce2afa861d09121860d2a908c2d11245483e21c8f6aa41b1eec3e287230e860abc0bd834aa41706747f5520984b22852903ca930b1a2a0a902c16901f1480e0468248a403068c0d389b2a3ff03a48fecfd50a1147ee1bd8480a3f314240768fd4a3ef06847f551f58e221e1a8f9c16501f1454612480c9233a0c140c491509e9b3f0c7a68ede9fd71aec7f58edea3e32a1c57385df15c91bce0cb86f29b2704440e782c0935f03b44d74d85882216726bfc6db2251028e2fe861a813f027c6c283eb1afd027e1f383fd1b25000e0518003013d1d260178748a3df0ed402d9136a3db096450c474980da1d243c547ab8b76186c3de87aaa0c341843c951eba3d60b7416d898aa3d703941738946a3d30b9c48d51e784ae29da8f2c0e505b624ca75cc1a301913a3e0c380c099eb3a3c75c83e919e9478e0d1816ca3c3104478251df80b60e728eec71704c52d4e199832b16a5476e0d180c0a3b303348cc51d78d3a091c18745c388e2170a169c29505a503c614a80f09dfb42f477e50bb99b642ea827c19f209d2c2e0da8b0aa3ab15f41ec4f5f8a6a3d7a3ecc53f0fb10e5e3048396a31700e48c5459787ce165a85ac291216940163569004a3a7152c8da51618a8e458287fc03321fd458e01a916298cb06a4632514f806a453a2cdc53f0b35411619c90449e5f04a47974fdd88523f72282c4ef0a09474635987b8a39f151c8e751af821a46ba8b3c4d322cd175630485d4a15f0ca4857505f8676417a0b9c1a502e540e60cd90389f6719147d94787835a1e1a283c1a90a0d3b7e35d8ede9e0f13e478351cf80760da28e6c187018d472e24c83d8872f14dc29a8f0b004e0e5c24551c989623f0a7a9c6111ea5471e2a5854d0d4d47162fe82aca387081c84a51c1811a09328dfc131095146f60d28510a37714ac2b251b980be0e6a8dbd1b707560ea473251b799360e9464c50bf8036042c85f51b58aea14ea8d9c553073946c627d810f032546be0ea82c09be337c4688827f1a0537c614b82811ac934ee0d181929a1f343c14382851a75343e687829d1be146b627e81928fff067408d47fd8ffa1ffc29d51ab834206744c451a9a3520ff41f38e4ea35339041f58e3aa34f13246a551a586320c744e151a384be0a828d0c5af0a75467e04984a107b1458601d9160a33b023410b519b8d2e1a7433c4b4589f22d1281ec199207946662e08260967f1acc0cf8b3f2151465e14e8289180946567ae8c4ea32715ec1265191887631525f3c5cd0be108961128be6a27f44fc4ff518f9ef603ca8c6c2072159298e2128a62a1db00ac8764f719ee208128c5c46f22c544f638b81af0f36098c2b6913ca31343340de518782ce138a8c2c1f70ab143be01d90eea30719cc8c14c27984e09e41458c28984f30dc13f8c26a267119c1f29132a30705941a3518185b645fe08d917d9f6a0d2a612c02101e91efe02787be846b08d41118c24a28f13dc27c9146a2f7035c07a5179880a1b2a882c3212209455e09f9156a2bb05a427b84f922b945de2fe879ca2eb15cc3cd51738b9a435a8b8c6750be945be1158c0ea2db13ec27e8c1d1f3e312a8b5c05900fd459e27b84f9097a459a8b4c57b0b45459e2648bb4a213124488451318b9a035c13a51178ce644c2816c547222d3f2609f80f48f3f13e427e8f5c8f131ef43cf473589ee13e433884e68d9701542a4838a8b8716fc7e48f2680a717043718543069e0a241e780cd0bd617a40cb81270b86098c13084c3092a0ca408187830f121c9c39a86cb2122014c8165165966226fc25b8b2ea29b13dc27c914ca2c70fa41b6516186da3f8488b515f85ee0d122c2c4f909fa02542c283daa2bb) (ReplayFast.packedGroup 6 0xbc43dc92990762386a090c1cf2411012e090804b02f6158c49241218096048417d85b721390bee0d0927f0f221ef435b8933125a17ec3b8861b1265048602585b7213a012c0bd89250d421adc49981a124fe1e443c687bd02420b141688d93124504862d8893309de1a7434b85ab23ee0c5c09089230bfa1e7430b85db0c960de449a41218d42073c929812112420cb447c404b80960bec432817b157e158c92c4abf9d6a067c35b927f0f221c9c2b18a97156e0b3c5a691fd23ee0a045404aa994fa03b454e4a9f89121214087839c90cb05ec02582fb153e16dc9318864953f158c54dc2cf152d21960cf86b710ca040c8fe8563150203b455a4a9586ba0d642424865952e47dc03e8a9485f705ec2d885b50d42073c17582bd036a158c422925715020b6c29d826915520c648fb404b833e1adc2db8abf05d23ebc75a804b083e10ac95c8adb1536019405180c90f861f140d187950dd61d0c4d68fc30236052476f404b9f5e2afc75a82e9033e1adc277817b03c216c42da85b70b5649fc8fe87910f1a1c9c54f8aef154a21948fb85ff169a16f402590890f3a033417d91dd0d992a7e7d7819f24fe1e443de8abf0d6e0ba4051819f03062a7a7d7cfaf22a316d42b24faf8b6e05ec55f82e90d6e01f47d7841f0856032454d81a3020626b45798ad285d30b9c1744faf833e2afc35b8faf154a040c8fe80e5211303b45724faf833e49fc3c887bd02f62afc03e86b72416403454ac31725761a74352884124f62a540d1907720ea084406080ab1e152afe0cf86b702f616c42da86a1039e3ebc42288432426495c55f920b0a7642240c18ab6a1130444161826915020c645544faf82f6073c7d7807d03fd3ebe0bd81cf0b6216d42db869d0d42486403e82492112107c21580c9018a21240c3919d22a23eba844c2c5033e1adc93f87910f7a4224090c1cf049201f495d82c50b621a740d180c1011a4674055926d025e04841598311067a219c41f91f10c3142260cf922d020a47f492480e9136e47dc14d9088a493067c0c180e4a45b26c493c8a88a43305ec0e785b10b6a1a84904c11105863c8c8fcc1b506ba175c29d404b833e3ad481991fd005601b40258051009e49423f5c7eb0fda14ea432c86510ce14ea424c849109614ea8ebc85710b614ea426c84d109e14ea8e4c15d0165403616880a282f716d40bd83a30ad13f5601e807e82f71a5c0bd8fd51f9a2af27eac17b0d2e3f3490c4faf84d20c4250fc29b1b4912562da8566887b0a246b24183a53a1e443de92b482f74aec2db8183092a218c4988ad915c62bd466d82e3087a2a8c0bd8a1e95e7067c0758fd51f5d287e08186bb033e47e4547443d95ea1aec571819f0b6e1a7450f843d151e2bb49168aafa01a4a5a24ac259030510f635286a10222064c0918f23087a175c22a82c315e64724258878d1e9a1dfc18b849523ae18d45574a1f830e068c4da8fc109922abc7a6826924910de62d2867a830716dc2d58a231216288450d8a1d0d720674215927f0f1a1d8c9609209143e0de42068183257d4b0651185b7143610ac0ce86b902064afa50fc19d1ea6287c08292bf942647e616d91f8a57b041459f908908e247f295dc1b30362092295cc19f0d6e10ac56d8f1b15a918764d78921125603bc47c46198c3a1a1c30c52b78cea17da95ac5fb0c354ace2d885a4a5630d84957c37b1cc94ab635692ac96db06841968b6ca55b132c28051f18bc247c2955c4c5098e2b42954c2db01c94a9e2018ccca54b2f0c2f08b36a547067c26284790a05374e07689988443374c11052a18bc6039294fcb2b08422ce290dc63305fd22064408658a4170b9c905447b89a20d8407685e308f6046a8efc7270559374e10d822d1ba53ed655a8a8101da3ed483c51b1865e3d3265bd1df07320e7400791b1243603023b8c2e705ba248210fccb7043d11ee23d87710dcd3ff626e8ffc9e333c6430b529d8d661422281cfd50a054a6e08882c288ff041c23f528ba40640aa7dbd28b1f6e2712945c0e901d62d0a7dbc0ed140126be7db89af13453ede07480eb150d31ee7db844e939b27fc91a89cc98c7318c63d47aba5161eac2fd8aeaa5330e3489d529795b22bd457686bb020a05ec819529585ce0b3c5b85293899e0cd47a652918d2e3f32947c3bf1d454a36215928b833e4182944c361077e39aa7eec10306f617fc24087790efa1d943768fdd02fa047a92bc43324ad4a1e0c682c2a50b040c8e2528396122dbc940c32b23ed2db62668b6c9fc71aec5b6cfe31dbd273e5b68b6f16ce108c4e750998d6642627dacfb50ffd273e4aa8b6f139e0cc49055099833e426293fc6b70a11343e35b850099ff343c67f47ab8d621eaa93ec4d909553fa67f490aa952b29f418c8a94a4f729f419689a4a4f30cb48fb52778306103293ac25712c549ce028806ca4e300ec1b6526f9e22044a936c6a50d420b0c935c309032549a621b8fb8a4cf17f416b861aa0c31adc8308508a4cb2b9c2658ac4a4c710c42158ac2a4a314243c8878d0e4e1d8c206925115b52fa60168be8a2fb1aec819411d833a03a4196917d0239498606f8192a4bf1adc21990329ddf0b6c1678a7c997b3bbc6628cbb07ce32f2578caf10b1a2b1a92ec5b72455496e74b83a71ce9496692c8429086616dc56b52599576495e21585b71565)) (q (ReplayFast.packedGroup 6 0x186416282bc92532d4c905464b819203140c4864a90cb00ac1178229256635c2430c25700550de6264837890bb00ac24a92bb00fa336c42e88651252095c4304929892a219403e885d2576336c2db802b04ae224440188c90146108c45d4865a576336c494802a90bb4aec66d802b039e217449481ff00560b14432492984ae23c2432c6b304ae21fc46e832b0bf6186c8838ede90c3224416b880290bf095c129883c90bb1a84088885d21160d6466d81b1036a0b0a42ec5b10b6a1a841ae91f919b606c4161485b8a9615a242cc199065a0d2a42bc1b103fd215684a84e2909307c463e4841898e46c2407c0e901c91c360ce86b5218e1344197870d0e761a2c3d98f888fd703a4196825a8efb17ec0ce86b5066a48e47ba40e789ea3cbc31a80e684b7065c12d834a8ef303ac0ce833509aa3dd412dc73d0e821ba437a825a8e57040c2fe8f188e2b1c544d1831d14fd1c561968319134d1c3617390790bbe1c32051c19f253a3ec435980a28ddb03e468e45b3824a0c847bc447d81f2349a22ac1b1036a0af21c3c7dd1e450de60cb8fc70f221e3c37486f104b748f408d417ba18a18cc19487cb0cad039e3c087d6816b42bc194812520b5019e2d991a0805705ec0f0802b04b61c5442f886319b616dc56c85ab0d421cac1c38aed08aa24c457183ad157a0dec0d3886110ba04140ce847d15460b3c2ff83790ef21df43b286ed023e1ffc032806701ce032405a841f081911f60e782eb057a1734858445592622bd435d8ae3070e2bb442f886319b616dc34b86a1020a115455182cf15e626d40d18aaf083e1faa22ac1cf05d60af42e6862c870f2b8c2db86a1070e24c45518103059e203c23e8454901f24c456c8af50d762bcc4da81a30fd6107c21380c900fa2af23f5d03300ca158c917472b805605ec407893115f62b8c57685b50e5604142fd819f0ee21faa407c02b126200ac571817b0b6216d4350880f0e571cac57a480f95f61acc0cf81211546040c16b85fd00962a3a3f5ca8f0d6a012a015c7eb005605ec2d885b50b6e1a5c0d383ad101e144c2d2836f10820e6442a884909b20f4c42b892912564ac4493484d802e008c0594849909224a4493884d12692156015817b101e0eb44924841875a0dbc4958455124a249c7f38361124203e447c80ef1a65203e0bd802b075a069c95d87eb0b6216d42db86970d42144c1b788411fce13641e9847d0732215442b880f0bda42c407c89af03fa34cc69c83a718d9215e56f8ad5158e4a2457448558b6216dc1e98ab3156a2ac44d48ab901d60efc07c8d3c88fb3f9c1d68697034e0dbc2d885a5257607842da85b70d3a1a8423e8a95153e336c2e5867b216203e44d78cb703fa07e46998d3918da341c1d3929890830eb434b81a706de16c42d285130b6a16dc22a839910822124082885510b20dec56e8a8510ae2b0a42cce9f1cca481c1b080ed15a234e419792051c8d21565698ac515ce21361bd858d1d3d212656f8ac715e24912420c841156d115634b81a70a260eb495d85b10b6a16dc34e86a1152a336c54f85d708aa172c27490b103fa07e4060824902d60574188919c901f16c42da85b71092213429d837b002e203c423885501d60d84696485785b6067423d48558d4a3c52428c2db025921060828ac115020b6c7da47eb8b6a05ec015872b8aca0eb621c900286f3041c8fd42fb9c6a38442008cc0825b067417d404b81da178478c402b82f600ac1bc892f00961ae42da85b123ae16dc56b83a30d4204b45758399020a0dec1d680650e562a843abc2cf1fb91cae0e782eb057a2a342e682db1ad6358414c8e1c875b04140ce85b715ae210455082cf0bfe47ec3be872b0e861bb45a6834b075a1ffa096c6b910b6215c2db86a1070e42fc5508103059e1d5c03280791dfe358418b8a8d01f604744d9920102591d5e570819d0b6e48bc4d980eb02361ba439e834b065a2a321d6c28115190de695d802b074649640bd85b10b6a16dc3508379075a068493f87910eee1d5c42880790fda24a43f59015125a42fc77f892101f60b1c3d591f711f20c5c0d1812d814a04b40b648518b6e1d5c1d1922f11f224843d5c2c724f11d5e0d0927f0f221d5c2db86a10f56214403289291f0224b2428c9231083073c17581fe8f570e1c49143ad86f21adc01583a324b205ec2db819f24fe1e4437483ad02060b3c81987ff00ca48bc4d745898206067c16491fe875b067c93f87910eae4aec35b83a30b6e162466d83ad10821eac91748419dde49ec8fb47ab80ca3bbc554904e875b16c42db86a1039e0bac1c3824905823c5c15e810104d246740608065075a40cc16d8a8906f62a122c4c35d06b2210484581cf05d62144082883f05b607fc032925e870f073c175925286f300ac025c5b507461592015c17b00962aec2b1802a85f703a4196917e8057012c497804b0b6e2b5c1bc817b00961ae417d8af715d60b9c0ce85b50b62475c2de85b715ae215442c81e10b562b2c2fd81050f563c6c30d85890b161f0c3bd86eb0902046c1c3838900561494367806c8c97073c161824904d2467217dc04b0b6e2b5c17d8379884a2b2a17dc04b157605ec03e85b50b62475c35082fb019203140c481a32402122422c8ae101d63b8c69f42fb80961a842da85b102f62aec0908aa108fa2bdc17386b903c2) (ReplayFast.packedGroup 6 0x12c43e7527982ce48ea904c587241149de31d927ca4af0b5c94250ff8a8243fa929c6c11f993ff631d8ffca3c318449294f958afa47822eac10b0ba9335e19e8f949993104c8d94bd199ae2f441f983fb07c2332268dcd1b05ca495a662ccc524ee0fcc1fd8cbaa4ef32fc2008e0c998b38ac70a83f51989498e7428ceb07d23aba92dc3e91c2149661ff83f1197d495e1718972a4a3004c00d807e827b127409e50f981760912774c25313bd39be5618acb08562b3266ec997063a2902668c8dd11ca10fc46a4bd197a20f8c1fa8e6e97a333441ee8cdc949b293c526843114912e8687c8ee917a2109c5d052499cea00761ff8ce0802b005400e807ea3ff338475283e91ce927964ef89e504b222ea4f2c9e513bd43e67748bd1177536562178a7097a33ba421684211795298e26084cd17a127768ff89dc94a7151c01d90f89437286c51149e584b2232421188ea93bf3654529843114c527764ef89e5084a27720bcc6b702f1096e075825aa48b242c1738a24a0bb040c090c19b01d6048250dd05d1435294e52d842b14a549061fd83e119b148f6034811e9c9f393c5c550e9811243a27ffccc71af2088c6e64fa597522e9c2158b989a4340b42a3803b1ffd32ce0f88cb29a3724541738a5e9a2f345c690846d1a3538c6067846f1f49385e8168fe1239d363e6cd83e71b1d383e707847908de38c2707ce1708e2383a027c1e7009d48ee0218fd0a223004c88852398b7e17aa525ca49149e1094525522d991a35bc0f38dac971f2e3c5c4521f8852294a5c8c42317211fce44b87f3115622947e08814809f013c79f52199a06045c6b74f3f805a3cfc0de52139d0e484676d846d1d9d413e0da904e8baf00e423c87e081c7175c071520b8a8a1b62904c53f0a79480610f802aa3ff47fc217842913d147fe4f9842113f5351e25b8ba4972b0ba490889328e570b5c395445fa10e117a2a9c6a10aa62a7c5794b8f971e2e52352c6a52485224e0ce819911f91fc63f888929a6b351c2368d34a34f151c9204e4f88562e123f8c2e70fe1390607591a68db3088c36c4e3b9c820fc41ef8e3a9c83393c1ee8e40a3fb0d641ab83bca3e308240538242a3cf081c097833906253fe625f8ff8a3bb081c19d8240a3931a740998fb5062947160ce8199120d21967c3886516291f7e81c87df1fd9405e09a90169127224c40351b79a3a35bc1428dda9e6b15f420883d29cdb47140bf8300999f17742638f348f2f333c736879708060ffc7374f9d89b63e727fcc6af063e3cbc7fc8658839b01540e64ff589aa3fd28d8c72d20a946862c686588a07140c7f6517f9bf6381c1f38dfc957f03a455f43378972039a0abc19701d20cdc26b815720f1441e14b8d42a17f0bc468e50af8bee353a84ec5750b41425e68a8dd7050a35a2844c1a10a11416e3d98654a09f3ed401350158d762db20c1c6b30305038e07184628f93136433c41558dea0552037c7c900dd401673a8ec3202a4012819ce751d8640561f38ea496a7327c5a98e26a00b39d47618d970a7e4902801c6db01393fae19a86f68fe30b443f84893859e224a7eece11074a386a440c4cf11013ed635280db24c13ebe09b923a9f13069c21b80c69f031ae41a54f79807600dc6994f198d6a0d2a773ccc71c9a3ad61f48e3e8553040c1544e1d8b9a09ca6c9c42513f136362a387be9ad70144696c02d1e8132de2a090b4996700b479f81b6941313342598a0897c33a1465283a71d392f6e90b8cff18c60e9c74482871bd52dc68db925b193d2d4e08b8d3e962b068c05780c095f73f6421d4af38aa60e62578c18901812bbe086806283ab007400c800f03aa3c240314aed9c1234541448dd695d746bc7af4ae9952a425a56fcee701ca0b9c3f749db86320cb419789da95bb06240644adb8076165a481c19d03320684481412d820a04b256ac1b304852b4e7528e751d7644cc7604abf865a21640abd02f02ad2ae626b84c317691d2629f874893b306641968859205e05324ebc32d063227624e2c9d7138a0c7458a49d7865a0c644eb4ab78afa0f5a559c815065a21ba557c08b032512062fd837b24ee1202554c08b23912a162668a5482f717ec0bd4a1182b202ca4e7c53708c526be48180ef128924a60c380c890c315f4782485d8312031a193c633064e40123bec2e70ef9140e78186588243132428140a380fa487a025c02b0146012c430898704a6217448d404ba2a24a4443080a30056094c5388be10d6a06742d885b50d422f4c0258b6f02422f6c4948b4a80970b9c35a819d0bfa040c0258b4a934f2a5446e4929820a17ec170804a90cb01f421d485d875a4542325c58f0b222cda118c0eb1461028e8a885b100561a8442e88610146262c129891b00fa08c432580c912aa068c168890506623d34264897e8463107c4a382dd2501028e430885d0b6200ac35080a3046201f44328b71252a040c07286bb06563b7c3a08795125203240d1812d142124a60cf841f0a11219603e819f0c96039420f82db06563faa051c8610b6e00ac051807d1b1a0bd4432825319662992432c8652415028e430885d09fe16c42db802b0d421254051841f0c9603248f382f1034607fc0e091d1139d028e27f892923ce028c9414929833e4a743c887bd0d3a1a5c35081cf256624a44d3867b062e482a4d3c5db0b9a)))) (q (q (q (ReplayFast.packedGroup 6 0x96412b891d126607440e7900f041208dc4ab897312b63e24060863312f601e42d683d31eb60394038898287a7263c48391551fda3c0c68b417382e60f4c4c784df067e012a26fc04b09be471448383d3131e25cc07281730676256c24b898089bf471448386ef0de21cb439d8efa892f134c2d943d393160f4c12c891c87a7125c48391c507a5125e4c590e5131216dc4bd804b12e6163434e869723ce256c7ce849687a7262c2db897b009625cc2c686490d7205cc18b85b10d3a135c805898507a6026411b8f05213e092480e813b062a073c0bb43d382e60c5c4c585b712f643944c4804b12e6402c4c28649034e16c434e8807100a030403a807902720f4c4ad8207062a413c2d091f087a704fc324915f02e7262c2db897b0d720f4c4c7804b02e6241c8e2833509be25cc26b900b130a470c4ad909f0cb202643e5872d20aa08fa26fc98b07a649844c741738b6e25ec4c590e513120f4c4c7804b0d3a479c4ad926112e602bc0b984979ff226121e9d0e5131216dc4bd869d0d2e201c40283d309be3d6433e898119b617242e68cd701ca256c18c898512e63cd425c904a87a743944c485b712f616c4483849709b226141e9897313020efc94f80e501f203bc6914497920e012c2da869d0d2e201c402867f0cfa46d44b985cd1302134c7cc80e501f23e8c0778d2882fb0efc31a81291e5e125c3c2817d0eca102a94fc32d01c9439627f90e5253d4afe10082070fbe256a952c20105fd4a7e025898b0b6e262494f890704b2219448e529f8b6e25ec4c5842b0d6e066c227878d0f321cb43a18efb8096262c35080e504b20cb47c08efb123a0b140e78b25057a0804103825d12b6049417e50e59316096448e804b131216dc4bd842b21ca09240e780e51f0a25cc4329015120d43964c4804b0412439494e898ea1cb16dc4c4929f225a25cc26690e51ffa241a94fc69d0d2e12bc33f833f13021324483526f931207040e7926f12ad4a762658972a4df097c18c91ab0d763bec95f834b0d161cf439382aaa4c316344b952439f0a3f8a8aac98f09ae241a4bbc1a302e102de05b898712de10944bb40b7a2aa02da8d0c18d062140c625983bf092f113c81884969c1f1a2c1804d178d564682679c5290be90b2e19182ca9757173c92149cf9c1e345a3fbcbab19e64a923fac7f70fea009a20cc419255225ca20cc2dd05ce24f2130c0d104c106962af853a81c349bc0c94057a592069428b86950832015c54a869709ee0384085885d014a42f2070ca950912122c02d819301c2273c8294ded99fa37b41428d36a4833f542d0439b9c2238bc2378d1c80af069428b86972506015c27b8419073546f68de92411d4a0fbc67051bd9d8633b41f18eb09fab149c2b3439b873602940634f2d9e5a39921cdc07d1eaa0e6c29585669eab14b42b3439b80ee414c0c9807d1e123d5412740578832069428b8697237a4b249418f5909ee0dd493080af014a05ac0ae85a908be015c0c9839b08363f548dd92e5004e3c2406d81fd0bee3e146ef8e2708e24a7c94e52e58a5a1592299c5330b414b8e29885a0a4c306940634419834a02ac063439f9e46338a1cdc39b073e106429383d88bbf0b7419785df054135fe0849261028f181c15f40318062051c05041c99afe1c1a0e3c1c90dfe002438581c6a5c33c4401f80fa9d9f3534743846f1d9d4b7e4f58bad099e2e9a56bc43115ad48a651b878aa31315148c492389f1b10c49504f2d9d4211b474d44719c6e38bc23684711c22011c68e4e6d9e5a06ea165c2cb04be17f43198e6d0f7648a2736c7230e5a39b23c0ccd7025e3e340b8804312911dd63c087749fcb066c7f252dd8a9e0e6296bc6bf09b2143a09cc13925ad4b6e29785f4a37f03a45a043d18c8614ec1e884aa8b9317242e591bea5b304ec3238310957f0b6c55f52d7826a009a817d02f069514460d38510a5ab0dd406252d38c7612b280ec13b2039190e31f86430a754b460fd80c8a59f024c1ec4c2580223092966c5270b494b2e35f850ea593136c8de52c7817246b2130c5c504c1443e2a3910e9e8300b405982191e814a8635b844e9fc706847f14f7da1e23df2895c6070d4d41962fc86a1055e07041274d5f812a44aa686c0611abd33f667e829d050e34326afc55b07390c1e183906499fb33f41448d5ea19f15148674885a542236447a85e111094a8667988d70bbe21d2679c5dd254133a62ce824c8b9f174c2e786a697572eb459585df1755337e66f8cf319a644cc67452c58aa2077a961c6a90c663fb478186568b8f17242e386a6a58318f418a52bf858e097c76f906f05fd30ee61d81928c07180c300853aa573167c29d47a79c5e38dc2368e108b331af433c40038b321e9c00146918346478c33b816e88b71814245407388b612b2038c2c70d210006039800100e1047616d811c87b715e41ed52b1a38e159294bd2970ad52bce7fd824f0b6e2bca85ed0bd004e0164127487d90fa21fc66d529d95022c9c5918b1f0b1e484a94bc1ff252b15442b252918a521592556d291150e0c64556529186560c6c588528995020cbc5604843908621140135285897617747d4510d85b60b3c8864515865e1abc28a9078a5071b0428b4f218a8e11bc0678f20a503153c1da8568a4fb149c2bb8f690acd43fe0f890fe947f28fc18e89948f9f) (ReplayFast.packedGroup 6 0x66c25987e710123ff440044098a6a14c429584090bf217ec54a88cf10560b9c3fe482b8c32178443b46f99d6a331a30ac35706b60d74735846d1d55102608a86b70c361fa42b18ade822b0d641ab87e90ac647f420f83a306b60d7445d88f110564b4c21c88c9253e23ac08a88e509660efc2808c9d1cd63aac74a879100a21ef42048614822b1fa48fe8563087223ac94f88f1105622ec20f835b06ba407444d811510463ff447992ad11aa1e442ee924a822b0d641ab87e923fa158c21c88eb253e4b4c46488f1105622ec20f83a306b60d740cd85090f221e3c3de86f10c36185408a8c9d1cd63aac74a80510813150c23690f6822b0494266835706b220d47328c9908121be408a8802906b0fa481e482b8bf217ec4d347e98fd2217c415482f8d361a4c31647e9a3fa20bc3f482db105920be41e841f25a610e441a883b0b5a47dc0d0831720c2161c1208245040e02bc417831d101507362a481cca5d70d5c1ae8fbf9f7e3a246a7846f1da14ba634d867aa5cf225484588e0a5a70d641ad8435082d4b461ad835d25a54b2626c929a8ecb073c13946f78eca1bda46dc35b06ba225c80e88a8911f223c84588daa57f422c444529fa53e23b435b88f0a53f1ac435988ea9d4f16342c78846903b0f9c75348139026422c40e529d804614c434e863d042e093294dc35b06ba44d2946d28d09aa133c469528d9036131c41052838bf22a52937c207047d136e26d8130a4d716dc930c35906b61072924c35706ba3b32921c60515293b367668e8508da3b628f3c35706ba3b34742846f1a9504c60988f3ca38b134425c88e8a363206c8d888d3238a3f9c971835706b61e5c45951b1a36204c4468812f113218d4091835906b622cc0d086bb11aa10c481886831181471605788d5236b095c42751b386b20d740818105111b223484588cea363009400b80fb12ed46ae8ad87dd01be03fa877d0ef14b52c66671906685ff0cd417f49db85fe276c58c4d6789aa27c267bce2d1b3a0a2c72c428394ba095c50c428185020a6437b4281850234141418cf685030a0414d8d66a327419c8d9824ea2bf19ac32f86a68a070ca428151558b9e118a877c997252629827a1ce751d8a11e469f4c7b833612dc63d49fd8966133426289fc99fb133c0cd8f42884f109c5a5495799fa255a872c1a7250543562ba85770d4d007600e924907f23332860c5471eb5429e025824e9a23353c68182871a21427e149828b1cc141be66d91930a75415615c926a920b3edc48280ef128d39065388a69123639044ce504b8d261762824c2591461410e82981a30326031c0528f08a07715d48c950139e1e0e7a10ac215201716c41264efb841609024aac955059e3bea7fccd831b3e11bc6814fa38b96118a7c4c5ed0a753d6e01d90c106d53cd66b6822d1c553c0e0d380c69df70b1c4a34edba0ce16724aacb0905b625526f6cd4d08f23b6a6ebcce708da33ba6c4c3f5006a0da2694c61305e9348e30382c29a27021404e49078a5e241a678ce2707e638d21cac359072a042c24484590a7533868e080b2986f39541ee8e4c969b30dc5a6401d87e2007261bc3dd07d233825a6cea507ea336258bd1c12179275e2a390ee931f00d4041809d0daa1b7438887510406146c1b4498b8ce216824c2c6050911260e2d6928c92f710cc81d927e92cb1b04934495b8c224a6a4abcded1b11241e1058cf0900f0c8c12f9043214e2d3205ac0b50b290e7e1cf8f9e893f160424f83d8900b103c68647d59abe3d8c1ea47cb881e0e723c2c3b706dd1d961438299053a342a37bc6f7050a0a5c6f346f79a5609fc689467989ae1f5433c85870dde46c41204679824a0ca40a944c389861bda32cc1fd1c4d137e1f283eb1d0d0bfe4ed90d482e703f409f80a080e3137c0b9898b04ae24cc807895b00e20c64072407182e6262c03882571266403c4ad8805100e0bfc126857b049e096448e81d30a76073c4ab820101ca0bc47c2926f04be30dc6eb86bf0ba10bfe17f898b02e6093c26f825904ae247449981cf201e255c4ad824501ca0bc47c28271015e275c12f8dd689bf05cc12780711316096448e81cf12ae0c5c12682010d72095c499900f067e256c0728f85120e097c42c812520de0bf217fc98b00e205cc26f86bf04b2095c48e8933201e093c17f824c89bf05cc03886371316093c126820109be196433d8259123a095c499900f046e256c06380e5034e49ba32cc5c703164b447d644df82e601c431b83d31306107c9488439086a26244bd8ce912e6137c2e385cb09f226044c2843f077e3aaa26fc173049e262c038867b0cf20c5c12c84af123a073c92143d389f6412217fc20112b649bc072407187a6241c0d18071131225cc17f841f085a03247c38965126601f4129891c85ff25cc4c7807113124a7432c91ab0d5a113c26f8fe30f1a1e3c2c9872d0f6624cc0b9824d0402403c4ad863305fe195c13e80e48cb305cc199831f1266403c4ad44df80e226248d5898f02e6093c1268fe31e8618cc4ad82071266094c809891c87a7262c4c7833500e226242678173049a080435682571266403c95f895b0b72140a038c4f7131e05cc4038805034e0934100898b00e2096412b891d1266403c104897312b60c7c1e980af162e2c52038c98f0d5e0c5c0b9824d0402093c0d38807100a)) (q (ReplayFast.packedGroup 6 0x864036835906ae125c8dd852b0ad20d6c2478e6b0b1631c497192170e8a38fc1a48e110c521be42a28e888e8b08f433b8ccd07da3a122c5c4c3043201b4295835906ae125c2b481e1091e32641ad8e6b07de162c66686f91c220d2471f8237242e373c01691f48df307841ac8357091e3264732805103f2485c6db802d0a9239b2261c06d06b20d5c24b91bb091e311c1ad8e6b004614c400b85a518e2137c1f78be1199a02cc0b58e3f045e0d24431802b1c223a9c7b4929d10d1125e247835706b239941ad8e6b00da49ac45184051cea125c45488ad08764b2445792e30b1a3a1a24bc06d06ae123c1ad8e6b077e1d12247c49700da228424b806d004a007c0118017091e210c12b88ac891f125c0368755102a123c18e86f9112d123e247883103c2125c0118357002e0d641ad84c28df31be424788310c7a14d40128765840e3e643b282488eab1be424b806d06b63ff47f388a911561aec0d084b31f8e1e343bf87e91e5e1d1693588a28df30864247883103c2125c03688af0e8a1d5446d88a9063e04c425786f88eab125c03688af0e8a0864247883103c212fc37c832f10dd1be61ab835b06ba35e47268e5b1cba151c37c81671eb611bc6934745891e20c40f0849700da008c1ab801706b20d6c40a8335098735e47238c931c9a151c0288f410df1123e24b806d062e212446d88970eaa123c04c8835102a21340cc812709820cec0a988af0dde1abc261877f07ce1d12247c75500da125c42488db091e225c1ab835b114e498c467884506720cec27448cf8a6208648818ef89093125c03688491141221e1ad835d1b2212446cf4849892e01b4424881506ae0d6c41a88a7110e498a453c3e507fe3362443c49700da212440a88a502d214d48b892ea906b05940b588a5106a479a424c06d092e228409f82f7068201b424b926b114613d441881e106ae0d6c10c8849049a0924456922b0d4216ac34b81cf0d72109404c823d152a221c80288a7087617fc7ec84af207a039c37788a9218a4b244574849a4d601b411b922a9063125c036883104b222b241dcd7903e2324a3f4d05f112d1d56036849711411c3e2008cd8892f1c3c1ac83570a62485c24b8755022a1fa41d38c7d039a1c2c37f910f043208b42d28c708fd31d5408a835706b2485c2a3849706b63a5441d87e903fe386c424882c907701b48dd47e986ae0d6490b875506ba3a6c08a849700da14d4012852b0c523a842df87e9050e37bc13982eb0ad11d56036852b0eaa07e42b4475586ae0d6490b8547092e1c3c1ad883b074e07c474a8e1b0eaa2126148829304f20a2c69c8ea11bde391c898830505ee21246e8483b86ae0d6490b8547092e0d6c64e8c8d03de20ec148829304f20a2c6368ca9190a324c898830505ee31fc424c21b1ee206ea41dc35706b2485c0f7870f0eab20b40e7886a8e1f0d641ab801f0a560a8c90b88490e1e077c0fc883b19191c3e1ac83570a6a0a8c0128273242e21246428547092e01b4295870f0eaa0a1c4678ca890930d741ac83a71d3614d4151802504e637bc2e2802f00da14ac0f888490e1e1fa41438ea1119f18a42b247e98a8e0d641ab806d06ba06f48dd87050c2618a43d487e890930d641d382a3003e14ac0ef81f91c3620ee16382cf0fdd1fa679685e91d411d561ac8c9b022a442c63e470f86b21c3c1d38def1c360a946dc470f990a32341528c7c8d9b0d5c4378535004a221c1398deb050e0a1412f8e891a66225c29a8025002e17d466b80fc892f00bc01d8c78881314fc38741158eaa078c424406da3fa01b420f853104b2094c4318439162a23ac45d88230d76133408a85a108122db443f440983ea0d246528677192504568fe835700da09641298863162a208c45d843911d6107c1ad811503ea326464e83e7194d045635d90890f321d0c8fb9247063a23cc8ee889a80db47f408a8409092e1b34971806d0b1a10e447746cd822a0e8c8fe835906ae1fa4204849704ae158c366806d0b1620ec7328c9900a234b46c1483b8a6a0d641ad835d07ce32747558e9500a243dc23685f31d6501b608a83a306b20d5c12b8ca71d3e3a1c028802f00da1b3c3808da31057151c0dd46cd822a0e8c8fe835906ae1fa4204849704ae14c41ad85a5105639947358c9900a2360c016806d0d9a1c4438587872276373c6db823b047207e437c83491c2120ae41d882a919733bc1f48eb2905747f41ac8409092e0e8c1ad8d9118f2362c1f280511b4219c44158da50a8643da41dc115074647f41ac8409092e095c01d854703763d6c38386d1105620d465292731d3920d61ad835d07ca119c755482ba3fa102424b835b06ba19c497587931bae0fa430a8eb28f27009486c4497887222e2204c1150fd2158c8fe841f004a007c01180170d6e102445e84970f261e443de861b0fcf0b9c3fa47938d6e42222fcc5ad0b2349ac45844978bf217ec54a88b48813045435b87e90ac647f420f84090fce343c3c987ad0ffa16ec24b858d11e9125e3f48563081204548fe841f0fce343c3c786f106b60d742c888e7203a3c1c44e88d7104a066c24b80e48b231f9c68787930f5a1adc3fe85bb0b22219c2c3878d0efe49ac8ee88cb1e5e22723fec5ad24d6232a3f3c4af099612cc47a929b11cd102608a91fd083e0d6c20487c30f2a4ab493f8d0f2446) (ReplayFast.packedGroup 6 0x3d201bc5bf0a8a06a401b8507019e1bfc384876906aa11441c083830dfa0f2436140a186ae015c0508d331b063de401883a300d614d4012801f002e0d641ad835d04e609d4845901d01fa2f9c1b282911c220bac03f436586ae0d64732887706f6125a16fc1a90a8215bc85181be81fb0d5c6c181a906ba39f41ad8e6b06b2399402b8031069a19d43388e3f1d0e0a5c2a0856f10f221dc0df844b0702428a050c02506ae0d6c8b990d900da22ca02bc057006201ac298835706b20d6c1ae82df1b0636446cf8d8b1f3603f41d28d97017632c401a8085013a1b5436e87530ea202848a742df80ae00c41ab835b06ba0b7c7358e7d09220d9426fc35b06ba234494d8f3d0262129446c81870d26144c946436586ba0d5c73e8025002e11ac07d8d3285bf01ac00b83a3003e01fc0f0802506b20d742a3803b03761c1c3a780fd06da119c23a8e9b1a8a0e9407b8ebb027e02ec6438ce681fb01ac1ab835b078e0f941f880bb1d49015e018806b004a0d5c00b835906b636847428e9d1d5e151c01d83a51d8202ec1e38ceb010a027436e875106da03ec8f3403180d60d5c1ad836501fa0b7c01880571d0a3abc1ee80bb1d81015e098806b0a6a14c429580af0176214c02b84b323ad00c616f80fd006202bc41f4497a4d621ca018c2df01fa059c1b280310a6a0d5c1ad8497052e1b246998d3d07ce435c6a6449785be03f40b5836500d602ec26f448f8a6a17d497542df86ca14c41ab835b078e01b416f84970cee168216fc35706b60d9403680310a6216841ab835b00da0f1c33883c505320b7a1e2c35706b6232c74442df8ce2009400b83cd10e903f62478365006201ac012801701fa4bac43a88a510361b242cd8099017601f426f87fb106e0f148d980e905be236426b86f28d930a6414b8d4e8b370d5c1ad806d078e0d7419684970cee0d1480e84e8891f0d9429a835706b6123c1e390d700d9123e29a85f30bea01ac0118357002e0d641ad835d016602ec20b90e50b36137c247833b25361fcc569807d13c9166e872835906b6105c00b802501fa01ac1ab835d156601f42cd901d09c62794569459b8a6a009413a8df110220c74436458b99e2384226fc35706b630dc71f449786ae0d6c77342ff85fe276a036d08500da39ac1f78ccc891f14d433a85f100d60d6c1ae80bb21ca139c80e8344878f498c4538e6b07da33321b2c365078e123c24b88b9102e21c429a8025002e22cc07e85f501de132433a8d4a892f123c1e3881710e214d40128357002e0d6c1ae88b301fa17d407792c90cea352c6998d45226634f2247c3c7004a005c45980fd25d50f1e4238025002e0cfc1e388b3079b03ec97543c78a6a17d21e2c017004a03f429a92eb109e206c3fd833b01d209d4688436580620d941ab8e3f239e1d2c3d2835d1cb60f14730846d11650f1629a85f506ba396c1ad8e4d06ae38fc324859b1cbe19c472e929b1dd90e261ab80171bd645ec6994365806200941ab801706b60e241b28e6b239e1d44384902d052e03ec69e4389804a0d5c00b835d1cfa473c3a88709205a0a5c07d8d4486cb00c443881a90a6a00941a6835706b20d6c1ae828b052e08146998df11a3a34e42a391cf04ea09cc3a3874f203a422c15886c5116e22d4683844b0a921b2c1e286fa840b009400b80fa8063123c423848f06ca0e246bc835d1b3e0d6c6c883571b0600942988017040a32c404280310daa1b743a9875106d2028628d8c73036e3682018c03101423f246814205891e08146ab8365071235e41ad8d9106ae360c29a823b1b4615bc3ec86490ca236942f88629069235ba1c4c3571b06009400b8035007232c468180f502b2059c79e8da1110e22da1b2c3571b06009400b83cd05f208146ab848f06b2362c1ae8d9f06b636441ab8d83004614c41a68365046e1f8c10b926b203a0c1442588531aca0f1c1e2838886cb0d6c6c88cb1010a0d5c6c182f9091e28dc1b342f9804a0d5c00b835d1f363fe407e81691b41081624783591b160d746cf835b1b220d5c6c18535004a0d340d680890ae60d94389820505ee09d46b282f91af2125c1c48f9b1b423fe4261c025002e43ca1c4c0d106ce1d1c3a987690d860f2c1c490d2892f0d5c6c18025002e0f3601a803919623cec681436586b636442b9808906ba367c1ab8d83004a14c43a786c9079a12446d081b706d20d9401a8ff921b232c20dbc543036d123e1ad8d9106ae360c03583e907ba32c405d8d96836f369429f898b1b4502d61ad835d1d5611bc69e406d87ce1c3a035c06d23760d5c2478d83092e01b429a802500d6384431482eb1d121b3413985451bd60a1c43f82570df101ae1ab848f1b0601ac1ab848f193234cc14881170fdd01ae2478357069238fc0358ccd004a005c79d406b86ae123c64c802d092e078405a83591cca01441ad8e6b0456021404e86d70db61b3c383806b05b606da24bc357091e326424b81f11b05125e41980b589860864036852b06b20d5c24b856903c2123c64c8e6500a20d7473e835b1cd60d342c587e50e8a31c426f856f07de3334057882303321d5471f8237242e373c0168541011206ec37f87030e221b0c3d2820501a2033c05a4755865a21fa3a2c58b098601b41ac8357092e46ec1ad848f1cd64b8c3a292171c7e0d24708862910fe0a64744458b8986))) (q (q (ReplayFast.packedGroup 6 0x1ec48c28d550a921e6c89e85731aad0036002822b06ba06a40de803102e606bc002821900d6008c298834d06ae14ac1ac835b00ae00347328e6b1cfa3a2406885450bd21ec438b826104c60a8c17b9185042e36dc6e7854922e90036018806b0a8e00ec0fe800c80af00941ab801706ba4bac07b81671bae3332006c35d037a00c40b981af000a086403580230a620d341ab852b06b20d6c02b8e651cd639f474480d10bd21ec43db871704c2098c15182f7230a085c6db800d1b9d015e1ae81bd00ae0dac3a387510e2e02220dec5c50b823b42044c03102e606bc002821900d6008c298834d0a560d641ad835d0fc23acc7688ea101a2098413182a305ee461410b8dc71baa003602a8089001900c60b9803106ae0d746b78e111c5e38dc2a3803b0b8a11b42f487e10f6e1c2401b81e100ad06a601881a9037a071c2618e02838f35bc1148004837b06a41ae835700620e6c0b98874835305cc31480e482e700c429a817304fe0a1414381bd038e0814261867503523472102c025002e43cc6a741c782e60a1410281bf86ae0d6c1ae8d331a7a35146a5849108ce137a0dec025002e03ec69341b787ca3d14884417384ba009400b81731af203ec6f84173806235bc012801702e606dc6d2828921e6340a0dbc5350cea06a631485f082e70be46d0888709bd00c60028219004614c41ab835b06ba00c413b827b04f235e46818d831b22367c17c80d10b8a130c6d0888707ca44243b7876b0e3a1d6c86e8d57042e0bdc163826482d307bc0f48d54806300c41298004816b0eec2b440378a8e4932018c0b5006e0014018816900d607ec42f403186b20d740b98d9f0062362a0b9c5470076071c926416986ba35546e1854704c214649264037800a095c41e82a5016a00dc002821900d60d74167834903f6371c6aa8dc31b6208b41158f211b8a32d48c18d06816b01ac1ab80b505460a946db81fb0a7102d61ab80b506ba39f41ac8e6500d6098438c8f0d039a36dc0fd80fd90be001205ac35703de360a01bc00504a600da050c5430b82098438e87b7220100de01b827d1059021630382bc806f09f4035835706b20d740f080371cca39f40fd8db7054a00c60188260806f078413e85c100d6150c01b846d0bd21ec43db87170e120984152924d03f6355201bc1e100d60d641ae8e9b1b3e00ec0fd81bd1b861bfc152870b039900c638c8f0d0399002e1d284051b121d6488d400580620014005803700ae01ac1ac81fd1c3633041d28f3080af01ac00b83a3003e01fa01bc00b00620e8c035801f002e00dc07e8d6e806f001401a800b00620e8c035801f002e0d6c03f81e103fa20ac70f870707d20214801400b800a015c01883a300d6007c00b835900fe078400580a11b16151c01d882b0e0e1b6c3a780b5006e335205ac35d06b23a6c035802501763a5c1ee836d08de436469c40a180d6005c01883a3003e01fc0fd81e1000a0e9405081691b7a02d46cb40a18142002e1a4800a82d301ac01883a3003e005c05d807f03f607840028cb1196a02d62a3911c814301ac00b80310746007c03f81fb03c2001402b853106ba00d41f48085013a1b5436e86db0e161d44383882b1b3e35540db918b039a458c68182a3054a11b46b28ef51b4900de1f48d128017001402b803100d60d641ad835d1d563a546c88e4d074a151c01d81ef1d4a06ec05d87070e9e002c004836d098602d2004c53106ae0d6c004400b8076192433a8eb308da0a4c8c440098b4201b2002c057006200941a68357002e0d641ad835d1cca39ac73e8d83006e05a414b8005088a111c0048ccd0066021405081bf00161c1c1e186db02e5028629a83570a82151474390d71d11002e01981a9014206fc1c290a280130a5c3c98056800b0a5c02b83571b06009422583570062360c0048e87052e015c01b8169069a0d64732835b1cd60d7473e80050ade00941b28085079100162b785410016001422481bf05be1bfc1be875306a5002614b805706ae360c01b816906ba39f41ad8e6b06b23994012801707020e0c3c98ccd00660e2428d851f0a4606fc37f87070d8a1da436d845300120e3c1e0817287130d5c6c18057006e0a5c3c98ccd00660e040b481a906ba39f41ad8e6b06b23994018834d06ca03442248deb22e63a242a281bf0dfe1d4c3cd837d06a50e0e02b829707020d5c6c1803702d20d7473e835b1cd60d647328031004a0d341c1844307120d94225c03307934364666438186ae0d6c7358023002e0224042838087130d5c1ad8e6b00460d3400b851b0ae602841c0cdcf199a059c11d80b286cb06a41b2837f06f60034361876f0dfe0e021b2c1a906a60d943b0875d07061c2436383818a3a114a1b2c00d0ec20d4a14bc03100ae0d5c1ac8e6506b639ac1ae8e7d1b0600dc0b48f7925d614d41a6835706ba17cc86b92431d9e21dc1c0844105bd05a61ab82051a664bac24782970cea38fa01bc3571b06015c01b887504fe0a1471f92051a6503f60fe807e814306a41b2403786ae360c1ae8e7d06b639ac1ac8e6500ae00c41a68deb01423a2401b8d3301fa0a6471f8169071103f61ab834d00620d64732835b1cd60d7473e8d831bd6028474480370a8a06a402b8535004a09cc13a908b203a21dc43c8383089a03f466683658066021482040fd86ae0094699801702ce) (ReplayFast.packedGroup 6 0x5c0a887f482ab02240948889059621c20a8c327000904a607388bf01ce0d641ae81292116238407b8827011223640a8815511d21ebc21f87830eee42a440441af801205ee0b392ea82ab039c46c80f7104e05441ac835d0252422c470808909b649ac47788cd0d66108c28087910f7a20240d086b305ce4af20a8c4af02624712094c12906360012094c0e7112a03dc413808902a2136c09888ef095e1acc45f926b119a108c28087990e8604a20a8c0e711b202244748151097222fa0a8c8e90d6a06f493588cd11e60e0c45f412985a23b7a07bc13f0a6a039c2f78089004a0d5c00b835d02a213a40948155116e22cc07b928482ab04a4194863301ce04fc0a884e902f614d42f7808902aa05f481e86f511aa1f4c68b417d813200220aac6a906ae0d6c1ae85dd1d6e3b54746865707d211bc0aa87d282a305443198129863a039c46c817b011204a4404417b82f6135c26988d882f722fc26a88b282a305440d7817b0d360d6c1ae84ad030e12940d7806b0a2e02ec0be41af827e008c00b835b06ba1a4c25280051e7205f20bdc15101ce02241ad835d02f63cf425684af0d3a0c740d788bf116617747f892c2835f0db47dc417b81ce14c42d0835906ba0634246831d09f2049404481c7095e128c35385ab02f606bc77586b5033240f437786f10e5a1cec180834b04ba0b1416882dd057e21aa0bdc0e7011222fc45988b50d521774279817a835f04fc0738023002e00240598237035d071e0c3851302a304fc073802306ae005c1ad84eb070218bc18e815125c60a5c3cb41b7a352394472183e51cc5054604488b9117e22cc0cd8cce81cf0544073929b095e4b4409192c9011206dc04c86b503320c7481e8fe50de21cec1a582dd10f506de0a880e70c764a6c0bec2f7003e005c1ae8005119e0864192908f1ffd0546073929b095e4b441ae8f0725920224410881702fa054440581b724d60d9421d41b7830e008c00b8297018d05f61ac835b083e108c1c741518d6614043c887bd036e0b9430d40e7811205f419b84f10c6a039c0a881c7083e009400f8023002e0d641ae84391176228435885f9070a1dec3b38481116a422c44487f50bfa1e2493341c78b2205461b680e782fa1afc073850e82531ad4173825a81cf039c45d81c701ce12bc0be8f59066e18d4278808906b20d6c1ae926b0d6a208c4648129077e3cbc46e8cd10e6e17ec7498ea3080e1e82094c31d0332022435a812906b20d7484587f106961d0437a873702a23cbc07587f8838f2354073c4af066e02241ac835b0d62071c15280e70b5616b420a88c0854b02241ac835d0549039e45980e724d623020e3c0890d6212bc0be8f59066e0d641ad81c7102e06dc1c480e7071f105c40c438986b20d6c2d585ad082a20621c2c6b106b20d742fc87a10bf617f495f88b4838f12bc0be8089034e071c1c28099018d0e1618e8199004a007c0118017207a1bc439d87e71e31071e1ac835b082e0c740cc84af066e02241c28099207a1bbc378877f0e763cbc3d78f1905a2071a1c2cf0302f90e0e2d680e6866f05f4044835706b623441c18f59103e22dc269833717a2026418e8199207a1bc439d8f1905ce20021c1c36d116d0cde29882050b490c8e21f847e854b17ec2fe888c82fb4a7c9358323066e0a941c1817d11a2238c40f8fc110010cde27a929f01120d641ae88b3117222ec2fc88b70f9e12c42158635116a0cdc68742a5a4d60c8c27a929f01120d641ae82a5116622e445d85f9116e1f3c0d084b10c6a22d42828337a1161e348bb8888854b49ac191929f070605f4472825704b2214c432883882fb0a94259842302f90a9604482a5066e234a1c1c68d0b5a23ac47281a1084604a48184323a53e022446088c71192231445887cf086212c40e385010f221ef4806408986b6235c04488ed117a13141c288f10862343c3c6878f0e5a1ecc1c1889d0646345c47a8ffd11ce00347a4438381120d6c1ae901d071213841c1438991e20e14828820704ae219a191c08911da22f4478843111ae1314687878d0efe1ff494f838509de0d6c19188f51ffa239c31a87af0f3a4a0c46f4323864603921c2c825070a239c0938389011223b446b88bd098a23c494f84310f8e03bc072438587120e14412808911da235c45e84c506b60d7480e92d102464a7c7d08fe48713209445e809b813600121c2c08911da235c45e84c50a6a17bc275924887030d6c1ae84ad224e1292044c08911ea1afc1c08fb8811314d432485ef06ba235c9718357011222f21c1c5350bde22f447888d706ae0d7447a92e309a216347698e8b08da3b721c0c8bd06db01ac298835706b6001410c85a5017601b21b2c07d00d50d4e12b8004837b0d641ae85fb03790d3612b880285f3080412e921a85bf164c00242a586b20d742fd85fd111d0a5e10280b284cb0b9c9234205843200120e3c35906ba222c84588c2837f019403541bd8bfa4b9a0dbc35906ba17ec2fe8812835f088400241a9a0b61e3a0b9d1df0e6103460cc86b91fd50286378903c811323c42c6921280af181c31640318076151c0db400d82e6003443a8025002e03ec1ab835d037e479c23584751cf900360b981af000a08640358023069a0d5c295835906b60d740d48031037a00346c18d911b3e362c6d280d10a86028423685e90546)) (q (ReplayFast.packedGroup 6 0x13f47ae8c5f08062fba28cc4f709f214644ff89f10972281a28cc4f709f2459c12d8ba68a2f16dc27e8baa8a13132c7f14355819e11bc1aa44a38946042c2434507853a3422282c6050c591406082918089e306c431481fe80bf017c0c944ef8aba0d72270c6b71fdd137e87183d90b0219fa26dcd7d05123572261c431202912fe05591e289673c3c68644a7845a0fcc8d341c9845600b40e490fe894712147a9860904e5125e86681b88927329c74383ab1d85123e29685510a9e018c01344818c7619ea168c6b503da0b442fe920c8117022c508438d871a07320d4c5510362189478f85c70b060d7205ac55103f602d2098c1a9026111fe16c9014800b00148374453800a410a228c0051f11113600292b88897001448341a5800a06921e8c00507a1112600286428273001409c4447800a42f2222c00520ad110e0029052887f00143014415800a408a206c005209d101e0028fae87df001479241d5800a0752033c00500cd0f8600291d2879b001477e43c9800a42ea1e2c0051e950f0e0028cda8783001458543bf800a40621c7c0051eed09460028250871300147b74385800a3d9a1c1c0050c710e060028f0886db00147854365800a3bfa013c005004d0d76002853a82fb1cf439c87270e5a05f21adcc5f18aa311c627822d0b722b6a04bd1cd012d0d66002807b162e031a1abc10522f90d4e123824324010b5614a87a90dbe0b52011c5c100450d361a78d89006a3f6a192c1b50362348a0cdc19b064903460cd80d08063119c018400b8a7e002a140c31705010cde35892b4825b1ad409642d78a6e0b5a14bc537052d0c9e01d882a80e704d40394155811a0552029c4f100a50b8617089cc864b1ab4440432397422e3a096c2e702590c1e0cb8ff485bf067455f42d78c162baa169c2e10e190a9616d87ea852f182c7af425b89a6298a102c2cf218507b635a900c838f0b8491a41bf87e2390a0dec1ed1aa906be960834083531dd43d7417d9c1e0ab20bdc1e7192d005e09d801682a30dec3b18773081a1a3c8fd410781d603b44df40fd9db6092207bc5b7156d01fe2a881fb0ab101ae01c854305a5009619789f680470a1c867401f897a13542648bde802f06d40d986470629002625684a70c7613aa002c009000900362a1836a8013095c07e8535004a09cc0048613001a01ac00b802303fa376a00bc0fd004600240df8891002e03dc969925311ba200c4758107033e047c37487910d7627942844017803e005c03f40fd8012054417580fc82ab08dc183415180460024309800d1bb614d4012827506b20d7484580231c5e0d6c80e8cd0826317fc191407f80fe01aa068c4c90b65008e1028023069a1fb2011c06b05c60b6c011807d1059008e1028017003e01fc06880230a62085c094c1fb049103de921800881cf1a7433e40d1859e0b6c43582e305b614d44168b251522081c43e8257107d026e30382c0801300244598535004a005c2f983cc81131acc28040098012039c044835906b60d741a9889b203a239427884b901a24a7c475809b19a2422c44885fd01ee107c280878d0252124c1df879d119216ac9304129811200241a980d1253e23ac1ae835b01ce226c80e809b19a2239407b841f097214043c887bd02520d5c73540f789720d5c1ac835b082e232421183bf1cce14047d8812881370d4c06888eb06ba0d6c073889b203a23941ac809b082e2324211928e81370d4c1ac835d01ee2374845889101a223ac94f809b00120d6c073889b203a239425c808906ae107c28087910e4e1ef40948e7f09c2335c12e9257100504a61ac835d211622442fe880302060b5c951861681ef0d4c06888eb011203dc20f8b3f100503de044800906a6039c44d835d06b6407447284b901a204a41ab80f71cfe39a47398e8309c219c41f08e8081ef02240048353025214d42f980f68253178443f40f786b60d7475683dd1d7d03461a980f701a2232207bc09b06a60d741ad80e71136407447280090a6a0efc7f386150bde3aca04dc023002e0a5c1a9882301360d4c1ae835b01ce226c80e88e524d648dc46440d186b60d641b684168013039c44c800911b22354068833b2369034631e8535004a095c12c884f0eca20da004c2df01a203dc40d864925c600240b580af109e0ccc72f40d181ce226432482df06ba0d6c80e88d1097e05f406888d481ef14d432485ef06ba0d6c0738899203a234425f88850261039e094815105be0544094815501ee206c0bd84db11a212fc15280890d5218cc073888510ea19543e887bd0c2e0b843fd417b82aa03dc0a8808902521aa429a80e70bde221446984cb103618cc09881a9035e0d5c1ad858702f605ac18f8e448353132c319835b035206bc7d5816b063e394a0d7c6550fa61e547e141a989960f741f381a9255904c640d853106ae0d6c1ae8eb71d1a46c409883e907ce337c76e823d0b4d05ee67a8fab1ce20fbc669415582a204a4268853501ce17bc924815502a204a404485dd0a6a039c2f78023002e05ec26d80051e720f120bdc151025202242ee853501ce17bc275817b078905560a8812909a214d407385ef2492054429a80e70bde06bc2744151811204a429a80e70bde0d641ae8151037a136c45988b70bba0554845923f116906f607b881682a304a404488b30bba22e4012801f0046) (ReplayFast.packedGroup 6 0x2f62040c6c509fa030c8f780370a5612d427d84f904ba3d941f68c49228612448bc8c1b00b20f7c61c81ef1819001e10f85430a5600e423c836b0e8e1d4c27e80c323de13ec27c8081013a001c0d68571019603cc3cf914881e712d420f84fb09f21244874818f080a1462065c21f0a8614ac01c847906d61d343d487470e2e00dc1a781910b8214d406691990bae17ac3cd86a9038a1ee2003c081043e150c295803908f20dac3a687a90ea21b8c3a38717032200c400385c10a6a03341e782630bd6065c59a4007813a087c2a1852b007211e41b5874d0f521d1c3a986c509fa030c8f784b50322089c2c284910ade032c2f58521189610141e580070715032e04e8081043e14ac23c819100623174328855904ee04fc0b580cb01e5027610f85430a5600e423c836b0e9a1ea43a886e30e8e1da401b80c300ca064406785bf1e4e48e471882d506aa175c0cb864d1e35020610f85430a5600e423c836b0ea21c24632809d0a3a02040d5864d028605020d5c21f0a8614ac01c847906d61d343d48191067e17aa0a0c4fd018647bc25a821f18061614248800b181102060d5821f0a8614ac01c847906d61d343d487510dc61d1c38b8037096a064427685c10a6a03348cc83cf054e098c2f58197038605047f6834d01021cca0a1c21f0a8614ac01c847906d61d4437187470ed21d3401b80c300ca064406785bf1e4e38c41aa85d705aa050c78d451d813a087c2a1852b007211e41b5874d0f521d4437187470e2e13f406191ef096a064428d8c4b001614ec03f82a323b212442c282278a3a308a04ec21f0a8614ac01c847906d61d4436e8083044e02722c9c21f096a0fd41f991450f3e2fc222ecc6108ba315a2c8c4b5043e0f741f984f909fa30448a18c0a8a7730642c28c14806f00dc607452b843e12d406184fb09fa14aa01bc4b5043e030c27d84fd006e14ae1d183a52282312a01bc191043e00dc383874f0a8e00e425a8f731b12294c2958bf107ba1e7c628452b89fa13e40188c5d2286064410f84b513ae294c23c83dd229a314a25ac0c3096a0eec62a451b843e11e401c81910062317427b84f91e4e455c91c44b589ee13f48c8421f988e0104061418b8a5215a2061c18b0192030c10f83b7188d087e28d8be5181e06442a3804f22da014410f40c38a362f946078191096a312c02880c30a76311c2a3821f83e23cfa061cc550a3612d4625818b01863c74623852b09f213f47ae821f170914ae27c84fd07ba465228dc3a30a5612d429d851b1895049e0938c7a8ae73c4c1de45599882454c614453b83161d7c06045358a8614d2295c3a3096a14aa29cc5290be514ae2958c4a8a3b454c60f42778062456462e419183222ffc13b8031240a31720c8c19118c20a7460742778a3a06460c8862904ee41ac618451d98c21474621452380b20f7a28ec299181d0f7e0fc912084ff18a417a427784ee09fc607419183220f7a13bc51d18862ffc0188c5d22ba303c1438c60832314e4607828b058a1a8c0c88277057e00c462e85230cea310a291c5cd0be909de29182c50062317477a915d184e301413b8c068a7331841498c0e8a6b0a247e5453185b20b6c489452b97ca0e9c6234523981e0a445ff451b97ca0ea462a45199eca3122280c03f01e912de2a88568896b13ec27e92dc81e700e40798f7b06cd0cfe2df85c1067e3032248c4fb09f230b47b28c4c87db13ec27c8c331eca316219fd15318090b8601b85471fc249c210fc405189d063e6168c2f080a30aa0a2c2e11405011e0ce8500806313e427e869f028a1a64257821f0cfe450c33e818b031e0fb422e8781008e05c48988030828b05141f6833f043d11960ce896e87bf06440c5818f1875011e0c5818f1dca011c0b7421f87be13dc27c8465176a2ef425d8ba6828b087c0a24031981e311c6188c570062313a10fd14b18ae0f7c27c84fd008e311c8998467189e2b148a285851eba087a232c465098e12c45dc4465975a12d45d2414587be12bc0c5818f028a05bc23289ab04ae27ca232c4af031e062c0a2816f09f20f7c24884b717fe146c232449197fe12bc0c7818b028a05bc1ef84f713e21194074896e828b2ffc1ef81450a32124228fc4b7099e2ee228cd15318be303c28c8c310a3b0a146074491892213e427e91948923315c1ef84f909222edc12b8ac88a3703a44b64519845a2a0a232c3df09ee13e48b2414589f213f47ae83df09f6051428c84651eca3b9428d851f0a3a314c14e8c0a8a3f316c14e8c0c8a3b12442358ba48a3713e45fd8bfd22662fda232c46518022fcc1438bf48a332ccc12b8a8288cb465c61a828518250fb61ef84f90a32087610e84c91a8d08764f784b113d5052629785a4828b16a42c384f9095e13ec0c5818f0ce616940b885270a5e15ec888907b08ca3db4257818b031e05c427c84fd1eba0f7c10e814517f230f4624814921cd0516257818b031e05c41f6840502890fb61ef84f709f213f45ce8b9f096e27a20a2cbff095e062c0c78171028a0f7c27b84f9176a27c424881491881051662b83df09f213f42488bb713de2e742d6814520c108760c784af031605c41ef8bfb187e30840a4821d13550f7e1ef851b189d0f7e27b84fd07be0fb41f2851d0876311478e8bea8a3b0f9462383b70a39146e8a2851a8a3b0f7c62a451b89f2))))) (q (q (q (ReplayFast.packedGroup 6 0x86402581fb00fa01d403c80b901760104124920320ce093c0c8836501661a5c0c7816b0a1e017c30d85ea80bf2e842c8404b8096158c10d82190452069c3608fd924d205ac304927504ae086c10c816b20f6157c2b181ff00be073c021808b01c249e429042298096158c78e855f2576086c10c8493017a10ec7b190670b6e08a40fc81d10ca22bcc30280cf0dad124e02585631e3a086c10c8eb9092649d4379825783f218a4124928b2226095c182843c8de73ae410c911300bd194602f86f324e9012e10c804b049e073c0fc8f850ca11be61f28eb08c133c7410d82190de63f64934913702d641ea02fc05f045a182237bc24703fd1bce90b822d18e11b8e12786df8d421a5c31644938926361a36dcd83074a362a36bc347088b029422246d587020bc2366c36d0101191e3238d58846708cc05940db8266020406d83148d973edc482897e82df068c0b7466f8cc619ba363c0bd01011b16305809c8d8724544cb80e9145d0a266b98d5b051233e2326cd710c9a347a359c247043e0502354c21b04320d1a2ebc6bd043d094e12985d68d4f265c3ef8a408d47050c0ef44a382ee128a34fc475071518361c584791f510f4e1e9860d06b913e626789be887b344427c843d1b491a6629782168d270394581909916811a3e115868d831e3e42337c66f0139183e23c84771d09182e307860b06b912ae22481390955186e30d822d1d9d19862c0809c8cab17b41a34493845a124a328ce35045a35ba326c2851bb9190e6f68e868c731884313809c8c6b15ec1ae461b9b06340c23a8da084af095c59146178cc219b404e449d893a38fa2e8c5d11925182665386091c6918562ce8bd08c13045c6a642838432094c14140098012138a2e8c1171a4d103671d85d11c7908be0ef8443070202020b1c6bb05bd05760b1815d0101086e10d840c845302f4114421b843617e41174603815604bc66b8193078210141b6856e8bf308642f8d03b0b4917be2aa8d00881b086c6bc435f8d3a4aec01e80b900ea101c20683108453010c1af808b0809086e11682290436397a2e8ce3b0ba117ae12b8b928bbb091c2a885ce84db09b41ae45d784ae28d227dc4fb1cb1174672b83e51c95173e2b285c7887e033a2e2c6bd0c59086e10d857b043216922e0c665044d16ce113835c843708a410d45a7852a35f22cdc3dd14a5086e10d8dcc845f08bc6d140d781ae009a2c9d15b04e2042429d45919d8608b46cb458585ae3e12252c449094915be06d81128ab31514736455585220a546ce453b81360b042a685648a6b250c1678b048a57036c04045218c0a2a7a28ecd6f03c636b228dcd971d8a0a1c6fa45199ada078c6d544fd90b6093a0f4c1e903de354a27dc29d1a49136e14e8e60885310a44fc442789b613ec214842689f7136c59e8433167513e6688829d09ef0a146fc44ed850a0a446ed44db96462c742158b20896b04dc0998026894f0eac0f884a6893b324c1d38e4689230b3c1738b68838b071483d448b9e3a4b52241c433169111be0d1819288bf1bdc26d8cfa86f303b416d86bb065a0de2108c211026e40d4126445d8d7e3f5a229c4830936127404e80071991101602e808087db00bc1fa922887bf109456b43d78a863f3a1e7c48b08b640fa1e5c03f01950f161638ede87170e2c1e28d4908e634c21e2c46708d234da1c5cd351aa10e262b191368233066416d811886d30da490e8abc86d32e345cb436787ae0f542c084a886bf02f40c8435b84a2168202fd21918f1001e003805e8353001c0d44355800e43521a6c00722a90cfe003915e85ab001c82a42a7800e114a070c00701c109de00392e084c7001c6bf4261800e117a11ac007256108ce0038aae8457001c2e74227800e171a112c00724f9087e003912a838b001c69d41c3800e471a0d5c0072271066e00385d08327001c83b4191800e0f120c7c007210d056600390468287001c2aa4141800e1f32079c0071ed1033e0038388819b001c78f40cb800e3c52061c0071e21027600386a68103001c0c9406b81d61caa029c199063a40bc7de4037887e18b2018c00702b23c52003cc0f09fa030c003803723de087c25a83f5006a06442a3803117f20e941b487510e1208ac8164031843e12d401b83f5032200c48b0916f006d00c60188c5d043e151c25a803707ea00d40c8852b06d21d44384902d1e6608cc029915d1885014e0188c5d2296087c9089147188500de5f780070062317427b84f9230e2ffa003c21f032200dc23780070b0a45143cf8593181e458411a822517e1001e0038c61006e033c10f846f0a5600e425a81910062317402983f307ba314439a8591027e463c84d4053989e087c01b846f007214ac1b387470e2e1b1427e80c323de12d420f835f0322312c8bc8c1d036201fc2a882a304c230c42e6800506b6303a01bc45d000f12d410f8037000e0fcc1ee859300a6124201bc21f0a8614ac01c847906d61d343d487510dc6146a003c007043e150c295803908f20dac3a387530d8a13f406191ef006e078425a819109f2020402983ed1856450c24880f322f2089c60b81b30af615441ae85bd0bae184c7d64053843e150c295803908f20dac3a687a90ea21b8c3a38717006e030c032819109ee13ec27c85c10a6a033403583cf04c6175c2f59105032e1aa40298f1b0336) (q (ReplayFast.packedGroup 6 0x12c3c48059207601fc2a881410ad20d7406383a300f6068c41e869d0056091c04b823f0d3e0a5c1358073202218a42ec834501b219dc21e83c7097a1fea41ec55120764aec3c485c70b4120e634b869d0aea427495992bb04923e1c1e1820904720e1430484e30cf91f7e95d80ce8f13010494084171f5a1e243ef91fe8f134a047d6804b05ea346c3c447df93be2d343ef48378b0615fc31c4835885e108453248338d7a19f2416c02b105a0932418c243105b41cc30a482ba5b2357a3f7cb1920e51c76015824c8d532adc24f809c8d07082c3f746539ec63e2c341414b8e3a1aa2001c6530296000a413c5270ad120967d68788904702dc17189de9043295412c8ba8903f25c412c8914888f489c92884469037419c21d48198d0610ea40bce4f1711205629485669027119c7684811949209645c5480b94860c7c5364429a126278c2148a0c901309645dd43579f4a0d5a401c9d3063e2812400d2cd0ad11ff611285a48ff73a1470b8da08ff3019c20d47f58786093a3f9c9f313d210ac4f847f193e62eec9498bc08117199404547ef83b20d723f6c9f3066a2f023f5c6a105851fa602591ed15990d5e5d38ba306ae25a23f3cb2d16620d5c49e43ed87560fb2035c19700d5001695d80048e2b012c659464b8c96481a18dc31b0e291c0e195870282831a540a0431b86560c6a1adc57706b5147e266851e87934aec1e447e58076426a039c63f00e507960f2910c8fc706748c04781867a1e02112c575044900ae025802a8fc3245416d8a2e87bb384470f83dd1c4d1d863b084d1141d1e7e27f876113fd0f8e7138cc107c6387a3b5c5d50f3d0b9617292448a331464701420f8266083a3adce851d1211dc699458b8eb61daa28ec51d0b151e2628e87888fbf360c0f18db684d309a468c47d99cb238f423c8d248fa30b8473a43a5874a296a3e7c12520c51f363e682db05b224623e6c94505c628ca3e3c2e312751ede0f88c9e88ab0afc22a83808d3f025c013446b88d61a7c74147b3991607c46b6475b8eb60fc41fb8e148f63346c87747a584860c1412247a18b3a090a3cfca6b05ce245a3cecd6d218238323cdc5311459105622a84148e8f386c64680510e8d1e4e16e82db13011d6e7158e0d07fa38a23a3ce351c2232346b78e1b0a820e9c696458b8b161d1a1fcc5550eb60fe465d4283850625ca3c6cd6f21823842106c20d06291e266608e111c4e0fd43a347838f06251416389528f070b3c16d8b068ef3434416382db12991dde3b08a0f09a227fa3bad1f714b51dce6b481f119111dc61f38e208edf381c6ff83f31bf5083e95d820f06251dae71c8e1307e638a21cbc3971b7d1a9e16f8a32874b1a9c5304279874a365c13c8df4874b1b6c13c8def074a37aa3b4c1330d8d1d9e4ca833514a11d6e2aa8e128bdf17bc3ad47658eca46941968b128ecb46944ea476189a6135c5ea475d82660efa3adca751232299c3bc899a8eab2ef44f88779174d12067268e5f07ce38fa188cdf11a4e35e41428de484db1a0424084e2841f083c13683108c1b3ea43068fbb071513fe27f907f0ea91d664de8335164d0d360c7834c8eab4b7c26384c913ed1d4e11f859d078d0e3e1c78eae8e971dc48f247479c4e386c7088d6f074a469a3a2c2e725511c6605f80808ca31c6432843d387a60272326c64d1575146638185188e27016449484048c9b2b04944864c8df71c4c549460b9f6a09ba28cc6fb151905060d8869b0c1605021eac65b0139024e04983d483d307a428c473b994a07c46d04735814a02ac013446f8c8a2b820b4c1690a390d0e1a3846f06851cce64681f11add1cae19a91f68e3b0b8c16689228e3326a41968a808e2f089c2f94713866a268a387c69d0cfd1c3649a833511f11c0e197832d13711bf62e682c28df72a4c94989a2835f06bc1a346f39f7e2a1a36bc43d150d0b9617282e312651aa648582cf142919560f981e518f919468fb8aba8c9b14245584645a5564992320c32b06662722230c4611f7d0c6e18d83311375186e1c080270102037c1614609804e44b403945f982724b3a2f7c919059e28ea25ec21d176a2e9c25e89f0843b27f410e45eb8bd6265c26289988bd7132454245d585b20b940724555a4b238a41fa8cc2896312c450543979b6a0f9c6dd43958b060272179c95b1a1a3d4a165c90d05ba2472141c97512b20b2c4a742698bde15541498d4284a7040c86d90908437182c16142179fce0d0a025c2190be2012a04fc091042d012e77c82190be2086410d804b013e0a0c35492bb05ea18a431182f30d3a0f0c8cd834104a60bb413485d924f210f2179c24d02aa03ca141d2bb034602940ad80ab01020e041764255872e0e542ea422f8c8a1904277422d80ee0322110c38105e5027e02582192576086c2f58221034602940b5816502b602ac040822f0702093c833928b01fa092485392b305060c14929825304aa3ba43268f35045a1d7c04f425592aa09548f442218bf2012c10c907b0442086410d81550c124aec12790a70d421a5c1e186550c5918262a8824703be159c2eb8346845f1544202822e8bd7012c2c8c85b0a1f12dc12744938a86151c9048da884af33fc4ab8c6317b64852114c6c11fb103862bd9169222e10fc336862c81170d542d2404b8bf2012c77c405f822e3c82025d2bb0436) (ReplayFast.packedGroup 6 0x119e5108a13144e210450e404d942638dc14e854505321adc3f1804d1a590b660258466859b0b6417182cd126d119e0a58732837b19540de4447886a1db21a9c58f12e90736312861f019e089c2fa40038ad6012c00181cd1442052c50b8a13095e35bc51184331c4e0d4c71b82991e990d4e42d85690c3e18943c280cd0a9e0d4c3a340038ad6000c0258a17039b111c23385688007000c30f86250096111c2b48551245a153c2a88a131442242c51186b70866389c7198c8d1ade36b470d81c3005a0e9c1a98e111c6a1d7c2a08cc10376100c37f8c870e1616240e644678aa248b21b9c1ef18f1000e2b580030dbe0dcc2238e371c6620bc2cc8e350c9e15a42a8922d0096289a22fc54f0ad1111e025814a837b06f463c4373904e168c2b4854d0c2d09d684f8d79051e369210acd6f1c060a6471b417580f609d2001c0031e3a012c0a5818b104e169434081750b161fa20bac14b191a107c05e864d1c0605d44908069142505d695d8ddf0e0601ec139838b03ae1cd20a5c21505b21752001c56b104e1694340804b0296000c1b981750a31000e41385a50d0233046b78e031c6638dc71a82fb0532192c001414b829615a42a88af1013510a64ff831d16fd007e00f84c70961109618c832f16f90fe66fb8d4b050a36821edcd331a8a119c6a543cb865e0cb44f343b9865a10a21dac299220d0d6627d8d7686af1d544b742cb90060cd418e8b80854f0d542d0425b84b627fa140c425178908ce2188425167505a607780ed11fd009601289bf066a2cda05fc19f1fa63e3203bc28108bd0096196802480b310b46ca403d885a2d2a005c00b00b200f442d844680b34aec02c800b017e02e40618076817f08cc0058059043202ec1da83b900ca02e40578077031e0a9c2ae862924a6098c03f87f50a5e17b41c284eb02d2147405f85ef1c821f8476784311ec10a9e11988150be508ce00580b900b2002c1dc8077018601ec0c78fbf087a0b2a03bc077077d016695d800b017201641198629054e098c03f838a854f002c05d802b06b108ce005807706ae02ec02c83b9007a0a9c888823307160adc36f8358854f1cd403d818f1f7e012c36b4059a14e002c05d8f55007a016403f82a7005633821c5c02b049d0d5e05c835682c305840ad8080857701ec15d435781860f2c95d873485ab108c56c401580f6009a005c015007e002c1dd925101f500560208014857b18341c5847708d502fe165891714d2266435c811c816b47dc5194015801602d41dd807f031600543fa40b5817e0d5c005860725760eec4138625031618a492885f5016a216c36282bd0c7a456a063c259126102fe05f80c706ad02fe1ab800b017e4a047a983bb031649447c88fbf07b61b7c127824d059610f416a827487b74a047a98f911f7e0b2c21e852305660f6c13a926d04910f6e158824e87b30b1c4874357a102002a1a9c3550cb6168a0f4c2d903d10a5e06180fa842b24841718a1283d30b8c49e41e39c3a01ee06f852a806b19841ec400b8082002a011c57d0b0203cc7ea401d8096078a005d281006a0074011885d01b20b14940800b24a20a5c2b4853b0a52154413c809b04e5002e01180d9001615e416292bb0aba01ea0f1c1ef234d01ee1a985a08047008c940803580160d5c83987a08047002c2bc801d009607a410a8e2700163d3c2bc8f8710ba168432492bb087e184c00e82ed0c520f6c1d184ef00f616f41fc80231b0232bc6ce8543006a179c3da800c8047184c025801d03c6332c73d8033219e008c14e8de922f634ba0f1c6bd0c92184c025854721821f940f1874d0f52179c6728dc107fe14c476443f981f23d0a10ac01d042a389a1edd22724a2216c280856901e60f6c2a8879a842b0074025800b0af207a4872928105da3d4c03287e7001618a4176801d01fa0ac428d41e985ea15ac2b38fad092a38346b683a30a9a07a48d38555067e168200ec041042a4a0400e8357906220b200ec00b003a08541fc92810af2168406c86e10a02106c1ab86de8dc3208c96b914287f30fe466286e11e9e19dc11f881f0b391f1e36f84948d3f257c58f80e913c1140642d92810835085640f821486af17b495d84ee842b0d5c10a87a100150d5e34f928110ba0074032850124a6116c1ab45018096209210ad22704290d4e21f83850b890856896800a803b002c00e9227103e208200ec041103e0bb417a885d064a439403d80770c0e1f1c00589df0b3a02dc4108021054e140412c80fd049a085431583530b423edc298801d1a9520862ce8ab70499207e94090728cc315f43304817949a29742198a5a8f8f0bd440b90e525021f1a40bc2f505da0b141da8f5324a60ed4032907306ad1fee013826b05851f1e83986b28f431e843f4479b9e520b0a3c4d21f14b91ace5d088168d472ca4599842b166114ee2b485510a7607a4514469f9e06208a2eac2db121514c632f8677067e1acc11f802a882f2d2c2118b3c86af277c12c80b700960d5c7378b3317763e1c1bc89f2859741245a142978f3614c43e3414196722d042158b42820f4b6c2d040d98baa1d14165400b9e0601040054097843e1a8a005c09717a24a043f4881f1f0e03e441081071a7232ac69e8d4d1a7e002c69940c780fe0bb43714097812e13f404b9281082e1e2403b807b0aba20e41274097a576))) (q (q (ReplayFast.packedGroup 6 0x35a2c8c1b30c6916262e685928b0314dc304457d836217720c3c0a50c0500c60c3803089bf023c26f45238db6365a00fd13f003e148a295c9c10662162227ec06103fd136e2b0835c897b0a2c8bd8dde891f0a2c7808dde84e70cb419589b284e309cc13880df1f1d0c7e0258a868263012c53f8a8915062a1c545813114f90a560e791e08527073c1c5428f8f3a0a54716428d966e0c7c587428b85360a2c14685a719f50a36147828d1a0901360268cf7051e0a4c6bb446d9f5a06f2026ccf7009a35b2145c29105160a4c695427b84f62bb214dce371c060a6c68e444b80f609ba1fcc3f90d92287c68140119572004215ac2b506a9106e83a885487f3349c26d8d78878f00141b783b9876e0012129c0eb04a50ece8088344800b0014187c1fd00150bbe104836485c3298452c8a57147229044038a2e827304e423642a78412092202dc05b0766332213bc7d11b2d09ae2be8d9684a30b8471e422584ee05b20d5c43b001607dc833407d80fa002a014c1f70015001600283a3035600141d180290bde089400283a3005213f4002859f2576157c2e383a324b9089600283a300520892125c6bf1fb108961d18221a2a2093a09acf63087503d67b1922a805307e425b400d9c8a39241d38c96800b003400286bf005204d42b4885b0a9a03d209ac73f000900a60fc85ef005103d619f8fd88053163c002400d80520bd40fc800c80232ef42608bde800b00440028224816b18a47be40298c56188c153400da5760032008d2bb03f20014006c44b0b41001658a8005001a08f411d8135002218a407382510495004695d80ad014e3eb42b3856b0442153c2a68063077a02f430d82ee800b003409a866b0cbe19c405680a7047609347b182490386001411e92bb0b02075c176400d9d1e463409a8591018a107c7478135058a0634314862b0c4615743ef82ed001a14c418b823904920ac40148011004203d405a843d061d02d639d83f9016900a607b8fdf043a0c5c162873b078e1dd2006c135031a167c062855d0c461f7c95d84ef0b7a2bc417689030b560ec43148613083e19242c382c5095e19dc25e85a30772018c12480fd0586082413580270052003429543b9848e08fa0c6cfad092a093a09acb1503f2078410c85e70c2e18dc11e818d22a2159409a854f1252106c8648fdf043a39747578e851b4218341dc859a831b18a4315855f0a6104d621d92bb015a029c8a885650a9e1074871813501fe15342a78529017a02b40538ae90d1904d60c68135091d18de2f381f91036031230bc5e703f2197c33585ef018a08d421d85b701e518366de8d97193e363473a45e78bce07e42f7c23b0491179e0fc85e7047209222f3caf10ac2158c0fc92bb089a179c12786a101ce1bf417845e783f215842b1859f047e3b6c95d8af11d1e093c35082f1058647e423684e2897b27140bc8764861f0c3c25e45d5838247422e9c59d047d168e07c89c68b1f069c060452b9dce1dd2191c1b303a6091c2e3425b86461acc2188b90815302a4058802681ab3b8c06980d50d8d087610e852b04b5162e5938b21252626f22c4d1f71681160631b80e70c12138a2bfcf631a1a092210dd1150971079e10d82f082f7117c5b8400d82f635d40068d7c82f705ec0068daf03ce323a0bdc17b1b6515f68608e748aab10c44e240e78d2e039a29dd19f01010f4e1e98488801b00342a190708a634aec1c1867c89730e041614131897204c2262c4c509aa134c53044c5934213444cb43b5876a3b32128c251106512f65a089c1099a2caa1dac4bd08e60ed225ec8131d11096e10e825b09790c3684a80e306190c3e18784c5099226fa187c9c309a62cc2186c30f061a174c92a452b897a12e42698a068a47283c25d8a068a3b1e7c96f446981c6470c3ee4225844a16821e9c69b0d420f4a1dac4691cf90d661ac83b51b3a0a6c680451b94560c744c9446d889212b214ace0d08da389213ec4ff1ace2ef213dc27b052a09f4685427b9a5609ec6f34519870619ea280c051196d11de198847685bb260416e894089f7012c3a544c796d60b3c4ba44b191f20b3c4d2447786662422235ca9b12490f2e1e58758872b0e548ce446788d60b6c233446b81ca0b9c4a2446785ba26221ecc46707b20ff43b844679c2a38e41f28e22882b38345298d6c880b02c4054841487b3384c1f58e0a810b0214166438d81360b321b9c1ef03ea31da166c2cd0719052e70891a71add003e33885a88007000c1ec88008007000c1ec800f0ad61e14872400f8096052c00183d90ad61b047ec8467086e069c42d838b0fd209346748373197a003c554840488cf000c872856a87b3000c21c8f6b00050e361ec8a2886e74b14123860705b306a485842999a1a0a6213ac2d91bb1085613a821486a706cc0e642e58e660dcc0fa8732858300b486741bd837a48b214cd1e1073246e42ab82c0827b0f9c75740198032006c09e8006838f0d4c4b8419f89de060e2bf8583019903860d980e0809b0a646ff4003809a012c172800308ce242a001c04d00960b9400183a308ce28945098a21033e159c24a8fad0a9e36b470d846b038e060c1c6446b883e106c50d44679f5a48b2026c04b00990f6616d83d885b338b41438d6c809b052c16c8a211216000c511855d074632346b7804d0c3e20a4233802b019d) (ReplayFast.packedGroup 6 0xd7c81585d304b613ac80b8ad283730ecc1a3404d86160c240058129008207ec0fe804c81e301f412d404d809a480c00580790e0602ca026d203257602e4005861303c201f41b2818f2222096c10c80c300f63efc0268339037235b46c08d011ac6150c01c80f0867338b41a48e58837315140dc87050f5217a486585bf1be50c2e00581fb1f0e0e2a184c00b03f6419a159c103059e497a094c1290015037e06f8ee08083002c020812980fa4a440fd859280830acc21b8041001607f40fd807d0abe04a4184830b03660ce42bd843f070a42c219cc6c1086e01f457d80bb21f2002c03c8075034e16740d9807d00ca0bbc18b84af0576030c0c7813906ae13a419c86e30bb601b41ac839b098e255435585dd0cae1f4c39b838912b225ac3d7896c87130b3c16d8afe86b32e1c5cc896916be2ea43ab8ba286af19d4371430b8252002c0fd830b0a5e164a185c1b30abe07f421f90b100560d4a184c1b30a42181485885cb03060d72094c12900150b0673c8e6707d639da15ac3fd10390ace00581fb2172093a13bc3f307ce3a42135cef71c65086e34b870e81bf037c9538e8681bf0ffc1fe8cec8123153c1d887ca80df00b4037403181be12b2006c21b018a0034018809104363ae40218c250166158c24542518c06001210dc00d00620244311862b21c20d5400285a4812300340488eb901f1024600681f90122018c05e8165818603ea048c00d0122059406a41c58d2a412a0d7c1a1033a2512018c0310123476c07c800c806300c40068091001a05d605780f881233ae48894031a576003402180bd01aa00c404080a50da9013e37086f9156100360fc804f0ac6188c315800d06aa169424582b3103500360fc838b00924aec027862b0abe14642b1861303f2091405782411e3a124c006881b0432419c10383c904b60bfc2de83590fb20b02006c04f0ac63c7404c80af0c56188c1758613009207e40d392310a26093c10383c9001a1a7430585d900320e22006c21903c2093c10382ff0c16271c03b800d164626f45938b1b161a224c35c8678801b18c490b800d092e432a027c1f90716024402783c701890246027804903f2018e122838a809f013c0fc85ef0715013e3a3804903f21b140248175012209040fc8edb00c602bc1d181f903c213ac24983f9009e105c1c7406383f21d7c1d78add00c62b7405692bb0ec105d61d680919e3a07e40f081af012205d44948add038a419c12d913700962dc41354175835e1d32048c1f920ce3c7494890fd012206bc0ba8049000a078412d8f0506b209420bac0a700924aec05682f10702001412081f9017a1b5c363817506160c2433d8695043509467a1903304ed06be78e81f90716069c9488049257607e4002824105e2032405380ad070248c40d381ae8123012487e82b50b4a1a0478e81f903c2024449489770a22132c4e3906704b63c141ac81b704a1024605e82b5009207e4178928b04920244127869d234249b215ac0491e3a001434080af058a0ad47b583f906ae162c01e8ec0856b07e440d80bd00923c740028241015a029c94892bb03f248c41788381035f1b1c0ba876906120efc4ad92dd15dd05d60ba87eb049d012638580c50eb2158c21c83b1086a0edc024869b1d1e0bc423085a50cda1a4489782b5035d11861788f53018a107c18b82c50eaa118477c83170d651a6e024870b15e20d0a024c70b018a1d641db804903f22bc41d880630ac61a6c002876185e2093c2c991f10d421fea3acc70b018a07e42c7881a8eab10f402586168e9b07e440d470b8e161d1e0fc838a8e771aac852470b83f21c0e11b82488dff0fac73546fb8df626a237ec9630862258201ec6fd085e00f237ecb3108662cca37dc43313690b066bb8e5905823242022c04519c109ae7a1826a8df32af42188aba8917122c00246e18df21b82027c6fb14a636dc0278c988df7360c6aa8cad18f11be6216842f15e91b86565843315990ace21c81a717da0012048c2b3012202020e3c98d038d12ee5628ac909762b42251c4a30add1b6e21c911e876708dc1d945a38d3a055412644c18b46282426046d7815e13aa364d1c305fd1b1634c824e8d670b5430646a396862d1c2c68b2a8d37001456a46998d2e1a7433d4655978e108c5e944d1878618e2237c4d108dd193e94885f28c9b363c6c0464b99ba277c3ba405980b2205a318cde119060e9c6f1452d8a5a15a229ec32d150d09461288d768927124c29e43f78362018401341bf87ee06fa048c09106121a640ba44f99b262832265c7030c61105e27c84cb082d13e659b84f9166119161fe86f88c6318c437d44a19426096454740938942024a20bc9c9099a2d3a119c6a30466105a320c0531489016602c8a4c87bf0efc57842d59cde0f7c16a8af4898313045ee4637877e0302251cf53094518d60e790668c630cc432044d18c8a134457c4617a3ee2a32306d1f715c10dce1b987b28c133e0c1a240fb808603ea2bbc5770199180e772823e8bcf0eec0ff45dd8c6618c45bb401f85fe3972008c011003d174e78285d286af147427f876106ad132e26584d71385169e2cf85c6891f35a46fd90971a41066e247819b1bbd0e461c887f88b47282450641078ce2041a2cdce3319820ffc708451f9fe60a2a12dcba104b5004628f80108b274aec3fa40d7836a)) (q (ReplayFast.packedGroup 6 0xf040e780ad00163a3a215c20716490c4e103824d0492074434e926f0eba0c4a213c1d104911096314915088031004525425384a63e921cad0290729108e0da8764882f20ac7c541cb80a215240f581ca882b1d6c30784751db1100e1d5878a880320d43c443ff8856488a1fcc12500a6100c4ec435586ba0e0c1aa867e816702340b5823701650d6e285866709d5071e0e3908284ab14bc12a41878346061a15ac3f30569083635f835a826f04dc10643f583c211b21f5c1a3088908e631f858081c308e407042558a6e09520c3c1b1030d0f5e23b870c879f06cc341428d884a0a321e3c4510b310ece0d3845c87430914004823e86b718ec3e4432987de3a3a140c4af1fc5094e32a8431050108ae27c8431084627ea004d12f006600240d3823b0181016e00682ec801300cc004857b0b4a08ec06240098af6168489782530012361402d822b048e0ca424a800d0bcd0ca61e386de845748cc004405b80fa016c40c4009806606cc2bd8253225e08ec194821b0472003474781ff06b615442e78591074610d41db823d0b3a00243358752801319f41158008867f00cc00643298af606cc19486bd0b8e10fc0e1854f0aba0cfc31d8afb1abe1072194c00b06520bd4236432985ea44bc11c8253040e036410a912f0472380c897821b0a35094e01982530af606cc85b865b0cca44bc0e1844d08a2205437b85c084a715ec2d086290cb61994897823b000a03141db8234847b17c40c6c3a100fa063400283b71dca03120c6c3a1031a158c0f0807d04321064129823d0651094e1d0818d0ac6106403e81e10432094c11d8329818a0edc0a54253874206342b184190b3e01f442b84db04360ca405680a703fe0b5c0e080f906ee0ecc14589bf165624f40728aff0332094a1d9c6710b823dfc2e580f705ba44d40d7432980fa08640628e8f076e42b416e8328831b06341d0859f0d7a4aec2ae843f070a18b21d0cb8b04b2292410d889f0b3e00cc1e485292522173c1c285b724562c6c11e80ad001a12f21cec489090e155c1ce438f9e3a00121c3c6b90d5e2f021bfd0670ab641ca1bed0df093214bc23180bd031d0dc60798002858707840054165972a185a0afc15f02c905b625c82c3015a2bc204fd19d013e05b21afcaf320e50d6603e8357801a0bd219ccf85039e03620dac55505b9056695d84b502b1025624483a0802b06d404a8014865332e46e4898f1bf508c61188dd3132508c6074823081a33f14068431996aa3e62185d15115210c2635e826c85bb0b744e88319137d0b7618e832d161d0ace23c83d6852310043a441f3809607c4696405f83e60a4402f427983f6002a13ac633065233f209ec13d1dad09a616e879305ce039210fd2bb0d7a157c28c421b80662c520f6c69525d100e671b8e111c5e00e468e41d585e2075417a408b8d42039c045821a83d3002c0fb838a807300e42a185c282ef05dc8599058835f37f47008e05226637ea08fc38712b5033e0d880ce817f23e405f811f03d207b208fc1ed023e158c4d4411f9346047c4d981af13721ab44da843324421e643a19078835f06bc0f6c99104b226d20d7c0bf035e07a64db811f13662d243c887bd052607b44d241af8d7a06bc08f89b30d7600ac40685630abe1bec1c19221043e1e444d287270206419406740bf817e047e4da811f04b226420f2c1052479047e0ce81e51362041401583ad049e073c4d481c1134a12c42ff90ab0e521dec37591fb023e26b4032923083cb07a40f289b712ca1b047ec83a30c0a00ac04e838b1a1a116c242810b0456126c23141e9935226d412c83ad132107964da86b1005609644c8824f0382073c3dc89a4835f0b6c4d141a18ac6000a05fc9b3017e26aa094c00b000502fe21889b48137407c042c00b0189018e00580c880ab0b8c05b404d83d21f82020c08501b100ce005807d00f20dc4019403b83421192019c3090066010403e843a806704a400581fd03f6013442e809b061247bc2af804100fa4aec01983cf039a02fc3bc80630a46109c29a8e751b7a3a5c2a3803b06f6152402a81e5127d02fe00581e1017e19646b78cc11c22012c1fa91a6817f3f7432c40638ef209e401585cd0b120f843d24033801601f40fe81fb008204a4184804d10ba026c8f78079006602fc12d826900c6252413c40bf8ef2096c031c269129209d2019c129001607f40fd804d10ba026c184804103c201f4032842700661de457e8b1f164224ec5918e2d082a3834081847908e602fa019c07d061201042138129001607f40fd804d10ba026c8f781e100c62cec3c18e2d1c3236ac6b68cbf00960dfc1be80330ab1018e03e83090082109c0058129035e01940fe81fb009a4aec42e809b23de01d403c8063062e0acc5808937161247dc4c1897b0716161c1bd8535079247c4302848d08b2009a159c30b127e0acc59e406382520c24026885d00fa0104213800b035e07f40fd809b00c6255419c406380c616ac1274063a0c2161c031433980fa0c2402084270cb2002a185c1af10ba026c18b922512aa16b416790610716161c12186151279013695d800b03f60104094830b009a187c31280b90612157c03a807900fa073419c85ed08a20f84330818306ae19d4255825b0d4a2b4a1abc24100550ce634e800b00ea01e403e85f525b6172c90180270372) (ReplayFast.packedGroup 6 0x1d044ac87210dea081c49e816912d2178c83482a103ca25b2068c053008e0e1c02a819d059e0d2c39e872701a203f41a2816908f9047601986f681a34aec103900f04921a740e081d10552097418a840702660efc747405380aa0c5c08082dc808f014c151805501a20b7432480fd008e2ccc49e81990d720e24081834b0e7a1ba40b487fe81fb0a8c16e88ff13e627444df819d0712040c7c0825f0e7a1ce4393872d05520ab40e0868b254a0922029c05501a20b740298635039e0a04124824f01fa106410080090d42047447f89f313ea27444f4819d1f021d0439c87950e5a0ffc80089f113de49dc10684d923564a1a08ec05500a6073c12482010502106431a80d105ba19240238b3301ca24f45948b0f03323e043a087390f2a1cb41ff900116620ecc597405380aa03445ab89cb129e014c57f411993ee011e08c811d0832011c02a80d105ba2dec0cc8f190e7a1ef45b985e10c3104660238055004a2df410382490232073c5b5411d808e047408f802516fa046610382c70332403c1248bc1070e25d434e81c11f0203a4081873d0dd21c9c08c82a900ca097418a81231d1e02644ec411f8502015435e828301a20b745bc895903320b1c7c081030e7a1ba4393811920ca019402d862c823b0a0402a8b5716d6034619d8100808f05e40a680470502253c029c04705022d9c35c80e90712014c257824b16ca03445af4047824a106410480e9008e2da435a89d901321ad408e83e500ca163c5b2404788320bdc02a8635039e047c0748321053e2efc5d986b9008d0a7e074819706421ad40968f1900a62ec45cd8741095e1e541ff824b175d08260cc84190642049402a92bb129e01c40e78f190e721cb4124824f0402082435082fd04ba05b403c84b8829b097c190812500aa0784146819701d2040c164814d055a1a2c18090090e61053612f8321024a1ca439286f50e3e1cbc0a691a3053e482c17e428d84be0c84092897103320b1c7c0873d0e721c9c39682fd06020804345824903820aaa141c5ed079105e6190812502f22f0c1408b6b058e097c4ba810302fa0e1c42c428180aa0bac131c1cf01473c5c05141798c26118a093c1270e8e0152093c31700aa012c01d82dd020202fc1968a8282034aec18940a3a5762c940e782bb0412093c1b286f6807704040938179043600ec0d180552576012c566892715960e2c54c86b7038207441678263156201f405180c105aa0fac7f48ac684c7040c16781a32576012c92f848300ca1e44060872707d642ac56341798202049c02a804b075a086c015892707162a640e881d3059e05e4114c0331ed505e60d184370db62b0c55886c11f3a386c1a6837b0a422b1a093c05503464aec59281cf04c60e2c17781788203015495d82291fce0e1c1408b151f0e4114032807907de1c640808127164a08241c041279fce0a3420c8d61024d0a0602a804b124e2b3c1c581c1039e1ee454c422980aa086c0158a91009600ac4938a9915962b3c2ea824e83cb0974323417983fe0152093c28312790156093800b000608a420f80550c26346c0f2828102f247da114c1790016049c02a86131a362c5411483f51bfe0e940048e070ee616e452e43a580aa184c68d8179001607940938f630ee60e921fac229010a002c58a80550c26079409382371ec60fd41d2cd1b0c9508a60058929162a01543098d1b03ca0a040bc8207215a11dc7a6417980160c5c3f48179089e24a481b4179883e002c0f283a5074608a42c3818d162a113c80784770fda0a0401d85ab02f108a618b800b04520902227cb1505b90e960f2843b1ec608a658a820705b907960d3806308720154309856a82ab012c399814a824f34a402ac033024e11941c387e9162a11b40aa844f013202b40538055095e08a40d392531022079448a82df145d07960cc8335257609644b882e3248e1cf43a086e90dea07940a98bb102461b32114c0550fd2049c0198b1509d501563f4812702aa00cc58a846d070e08a41408479074a16dc4ef805504b21fc21d2c12700661fa458a822908ee11b40aa8335089e09341d282371af607c464a4479833211e481c422984521192227c12702aa00cc3f48b1508da0e1c222858f083e00ec1408477089e11e63cc8743066a01341a54477850211b4267815488db11b44cb42819012296a0aacbc104b22982093c7e9043611dc52e86b90502403c5208127095e265c02686c300a5049e3f4821b0502403c16e824f0aa2093410584650352002423b8a5d0d72265c01986bd257614c41e381550c761b0c222858f14b2107c0938a5a850311dc3f4821b132e119495d85b50b6e16c4228804d145e0cb442d83a324a6063452d89df0502466a23bc7e904361194236847710b609644b88b3301d216c495d85b508a20b8c1d19253031a202434c919b0d760cec257805316f111de3f4846525760934127820b0aa2171a236c25913e50e96530800b0096286458a899714b6133c52e86ab049a403c1008a41074a16e42814465977e096452f406b8bc201aa231c13f01f205a43fb90ae82d304fc231896902d224f2231c0e901d62caa1f2c0e9065a214408e91f702fe019420f87db13b1099e009826708a90ad615a8ea907ca3b1a230c4731a9d11761d38d6a88b3153c1d78568888b00cc062443f81ee09321e0c2070492)))) (q (q (q (ReplayFast.packedGroup 6 0x2e604c808480eb00c40258ae304b22872018c03100ea012c1c581cf153a00ac12681c112562b8c92780d115c9027e1f591da80eb00c495d80f501b603f403a80c500fa012c1c58ae315c22ad40e7843302b247da03ad2bb0062027c07e890301ea01d409981c1039e012c571892b15c2056454e8f8123a21d0457287950ac6120c55a4075a57600c41c580b900ea027c03c80cb005204bc1b2807b024e045a097c02b2381045e08b831e80eb073c12792030d4201d207ec22901b7036c07e815e824f049c4a882c7128103f6162816881b7036c07a809f01fa07a400640fd80960e2c0158ae3017e24ac0cc81c1039e09347c080fd153a1cf4081872720ca0b6206dc0f501b604bc0d5800c825f107c097815f02d3073c371826881b7107c1d680da82bf012c0acca9d059e24aa04fc0f5013e01f41d68eb9083e036e06d812f8096183206dc56304d1027e1c581d1013e036c01991db07d62bcc3298217245d027e06d81a3024604bc12782490b62027a097c1a30246036c07a81cf089604b4097800d04f60c7a097c1a307de02ec11240db834604bc0af81d303a2036c1088123097e009c03d81691de23ecc0ac835c825b00cc75c40db82be07440e781c10346064c07a81e1067a048c01991db1d72168c1f587350b52036c2b7818f042605e421a8f9f0ebe158c249812c82f3074c0bc412d84ae04b20bcc35d0bb20714300823482d3091c8e4415f806604ce00681fe81eb0c5c07a816902bd03d655680f5062e0844099815f82be0cac1998b4682bf2b9c1978a868267068c0c38cd723b601ec1b240f581ea0cc429e40f5817e0cac4e04031a57603d418b810102be0b2c018813302d2073c28f89c1063a2c420b4c24f0492002434c4133862e04040af82cb050609a4018821903c20e8405683770c9e0e8c3c64031862e057c080833f0506220c1788635039e04cc1278249054e1a8434b869d001219fc1d08f0509c602b425c84690062456a0afc1a3162a02bc194822481eb086c07a412785b60b3c58140f5806605a40af92bb0ac607e41e4852f02f2049c1d080f5068a1b7c80740f58afa03d2093c179079218040fc81d1077e171404c80f9037204041458b43024e25020bcc3c90a5e074414180d102f20efc0dc85a1048105e67478609074105b63cb803a82d3057c0198563049e0534175842500b5057e10d815f039e0bc40e0812d01f209a41e48d1d1ade13b414e85cd1c6d057e95d824f054e1a840a682f1044201f40b6906b00190536127811d049104ce1d6830a80eb01d403c861a825b250407282051605049e4e08b4716221a8c39d8b2a82470a5c01f80438086030208fc033001a15aa08cc3210f9d0066686857f049e464c10380190aa5045e144811709ee353a08bc2870a0d03f654e82d115c902c601f807d22d5028e1ed839b022e3e4a020c041036617dc0c18625034a1bdc113408d8022139472e8e85194a3a741d383ca8083000c77285f70146081c11b823b011a06cc06881bd1db6010467983528083187c20280b10d3a216c1e185cb0b9a0954020912305c2057c8bf839b1015028e10382370432028c2fb40d1848e06a2051c2ff014633cc2b440a38c4a0e8c03882270b96173412380f900820e6c24740718366067a02ac47508c1014e0fd8b70808f0f0c126403b808e012c0388a99124e040c0298127159a00ec162802b00aa06747c0824f0e7a07040e98727040a41940678ace80a7014c025804715a201c454c803b058a00ac02a8927024e2a0c127819d1eea07040fb873d001a1c9c2ed86210c4e18e4154862f04be14545558f47097501c6023829300a900ee023802b00aa2a440258047124e2a6408180530056015401d8acd024e02fc127824d032e0b3c7c0873d0e821c9c3ca906505b22b2c24185631561014e0258047124e00ac02a8acf159a093c0e081cf249e2a62023c21b008e0344051828113962dac0388053248d01c60518281071201c2029c07101a2028c14089cb032e011c5b580530e7a1d0439086f501fa2d5c103838915fe03a45af85e320d20a840f28b6281fb1bd402380d101460a045b589cb00e2014c092830716bd028e03880d100a6011c1c380fd023e048c0cb812501462dac5b4907d16c218cc13284f30bf61d0439c8185218a1cb45a840a380e2011c02980d101fa047c0918197070e01540e781190e5a1ce41a582c50145046602a81cf0492080408f804700a6034403880fd02463fb408c4123870e01544f989f7139627d44f6819d0c6a0b9c78c84f30bf627a48468738823f034402a811f13a210ac4e5411f81fa01c402a811f039e09241038b7b16ea04b4587411f81fa01c40688b6916c204b457f40fd80e2034402380550246047c07e82070492073c23189ca81fb03f402a89d116f62d5c92381cf12b61cf412e8721161e03a42ef411f824601c407e80d100a6011c1c38055023e06741a589cb0e72073c4ad872d05f2092208fc12300e203f40688053023d048e023811982322cda08fc12500aa491c3a087390dea1cb41838fed040209240e78b5e81fb01541628295092101c60688047070e015447f8971129e25d431a81cf0502259c124807109ea16b4100820712b218cc7f6872d0e5e1ce43eb92470bf60b1414a896a81a3014c023838701a223fc4ba8199127a0b1c42c828d0e7a) (ReplayFast.packedGroup 6 0x197c00481c3089a029c0568239084e11343e385a71029011e00490f1008d05ae33b81678272058427541658772003e03e800f02ca00343fe416582c203e40b08f37001e0edc03e81a1001204e427190950636271c1348e0282c3058403e8b1482c300e42d441399f9a1b0435f85a921e20f249204137951a14245494123928e16344a54121923e428448d411f9ea63c8c22980e30a2e0bca07fc3fb007502762b386250139020e041854704460fb2070c32d1a29037e005871d07164aec01580df06e2160c070919d045e12da070c00b0006012c22280c123b6107c0d380bf009201a206fc00b00060e2c2a88f5706ad031e109834081731edc6cb409d8c3e19842d94041808223f407580ef127502366368f971945010607580ed1379007e25480ff19e61122008c54b0aca00cc008854b0dbe00342b44011802600442d7843a802300cc34e869701be454427880130a9611441ae85cb0032004404e9124803303e40d18122802300cc0088b15005500462a580330d3a1a5c06f915109e20d742e5801306de109400c8f95094a11440208011011a3dfc00f408da2a200cc34e869701be13c42a5845100260dbc21280191f2a0d1c093814480330d742e585cd08a21a5c34e8e8f15e205bc25483d3018e02341a38345026e3e0c070812080271e1401581a7086e1a5c08780af0026006428940138056043c05380ad0026069c350803301721b7c972856b25222ba40ff81d1023a030c31b40b98056043c0578013034e00cc006811f0a5a062c05c811d01863b8a08ec1a700d21a347df410f834e04ba009c437034e1a5c28984250d3a037c0158013023a109a009c42500661a7434b80df10ae45442a5812f015e1a8431b801300421aa40c78139050613a205cc45b15e2043c05c409d882210ea01ac09d089200d20aec34f06a2399209ecf510279056e1fe83f31b31052615a82c0828b04f401d413f9c2204ce22e8e1a82633be40988cb118f2360c6d181331b1504c68d38c991d0e39942a0805103e504b62e686290be504ae11587f2824347540b640df838615a2067cebd1b3638ac6a08e7900be3282063c413073102ee95d83c2814b19a432e809c8103037c01d40778c52193a033c0cd0e2d00e606380af0be2019c09680c7014a02ac01c868102c202bc0d1812325760e043c0844b083e3f9c21e804b0d020c5c0b285a30b31019e95d803903461e0409680c7014a02ac05d80af00ce0e0404081610256110c045904d22b612e422a83f703ba033c0ea4067818e02ac057803903461e0405280770d7a17b4033815b088641341aa867f072a076a033c5ed025a031c0d18039015e048c05d8fe702e2197426881a10876019c066407781560ddc441853905e23e1401d83d91ea23c1477985c907a100e609680c7014a02ac05d80af03463f9c09f816b02ce13740ae92bb06da0e04130875f00ee00e40f18cd7062204c201cc64900b607b42e28f85053600e203bc0090cbe19c420d814904e201dc09840c7834604ba02ac75b082a01546a54049809200ac5488049018e067c1bc804b02422882063c02b15220512035c04b126200ac12c8a9112150126162804b0092064c035804b018d01ae02582c50092064c035812184b22bd2035c04b0242040c12c8aa280930b14025819f00920484081837914f901260258aa100962bd4075813f005603e4546806b15ee09cc1278d2700520d1c1a080490c7a18e20cfc04b125e1324162804b12621adc27087990e86216449041939216288482e8a1480d71ac4035413d82ae04f20c3d2bb07c2061c293854d21ea060c1ea418787c215942bb835c830b08ec89741838cca1682003c40f0122024c21d850d000d05e6004824c82d31b04282415f8a7e44620acc04b03e206ea0abc6450dfe3a1a09ec13d1d09051e166814701b1051602584a082870e8c1db82fb02a904ce0288290825f00cc060412780663c7400281ff001215442b292bb049a1b7c2ba84512139045e1b48ece81b7001412240b982160efa034c0b900ea00c400580db257601a42db923120ce3d8c097812700162c5408b82e3041600240e0900f026612bc10e863b02ae051435e8143078d051635d869307ca05120abc1d90bae159a099cfe304b22712097c5b7201e3d8c0059231162a107c0428f0f0fde08dc6af863b0bae1dac17a8773036a10a2034c0b9006201d400580db00d2483c12980750062002c06d80b900d2483c58a8127025e28045a1847f175104be12c80da824f09645e9406980d2107c7b5825a80d32c54034843b1252463408b82e304b22f4c4e291f6822f25f44a0890108fe25a2034d22b1ed6096403440fd895e092a034cf1d162a03e410c897f172628045a18fb717520b8c034832d18ce31a4693800506c608dc637824d0b2e3e5463540b980ea00c40058b1501b602e42c7809904b225fc5008bd71686055c5d440b980ea00c40058b1501b6147412c80b881eb25f48df89fe817325fc5008bd717a62d0c171872b0d5e0b7c20f80b881b701d40188a69122e1ae40058b15133203d4533858f14aa026406d8a6d09ae0b7c51840db80163dac58a858f01aa026406d899914d21ae448b82311462349c16d89d90676049452140f594aa002c58a80db1332245c0ce8a690d7210c426692a10f321d0c1a582db1461036e4cc832d1461)) (q (ReplayFast.packedGroup 6 0xac12781f9009d01ae41b8450809f0e8c00a803901be00ac127824d02f2013c0d4821f018e15f2027c0df00562a44018c04b172a001a00ac01501be00ac54882f10056037c5488015009600c41748006806300cc00a804b126a013c04c8031126617f4498802b01be093c0e881c115224aec5ca806b07d624b485587230f760cda035c935017e0f5c0cc92470e7a1d0439386f5055e05fc0a984d51255013e01580df1522012c06091db018a2e540d380bf083e1cac4974015802a013c025803b125e24c4218806a809f012c06f801500d20eb4492802b02f200ec0e3836106de3a1a022c1a7049e074c0e8824d01820644022835301dd006606f804b0ac6013a00ac01900290246061819106ca030200ac0690062037c015824f1522012c00a8049012202fc07580df03f2024a048c0df00563ae48ed875f0346093c0e892bb23b61cd40c7806902f2158c08b4049809601f4014846b1a3a03b45404015806601a401d83610122012c23783a30062037c015824f03a2093495d80490346027c91791db15e6107478e80ab1d0a005405984168093012c1d1804f017e03ac0248093859e3472048c1a7074602441ba8bec8123037c015824f03f2037c015824f03a609341a980690d82069c01581690d1e3efa018c02b01be2a4402580311dde248a018c04b0056093c04d803100720242018c02b01be2a440258a7d009600ac06f8a91154e093c1268093154a026c19780a90bb62a9c491819d218e1d043ca8aa30062158c1a1819b152e1b042418aa0815300c40d483431c11026e0fc80de812700cc01580df1522012c491819d05ce026c78c873d0f7a024c30c409b81be00ac548804b24f6012c01c8aa7065e29f2049c5db001a001a01bc1252041003e95d866b0ce2026c2cf80370136167c007807d0cee001c95d80930ae6136c8038445014e161204dc07d000e068427d40938012180a020c0410d3d024630e86ec80bb03e402e406b92422d243cc8743012200e405f87ab00d5024649a832f078a01ae035892281072d645ae843116b501ee37e895c80bb18743a58d1c808f0d5c003c00700663232003c03b00ca0b94025805d000e011c6b78e111c6a129c71383e71c3e01ec70d854f100a07fc2b4407b9ade0174708854700ca0b94025845c800f01ec713800700aa01fe0c392910bda43c2003c007030a0174708807f07460e9c2bf8e1a80ff38dc003805d1c22012c6b7806505ca0c9c383874f21820acc23987a71a3a49e4719407b80ba38440258d6f00ca0b9419387070e9e151c003841f0756100c86083f107ba38cc2bc898b21be11c202ecee5000d011e70883a302960174678400780f6024c0258d6f19820194172807f1b96011c0418e270f0a38442a3845d0db2001c70d408380fe372c6b78cc101063844049807b06de011e023809a80ff002403dccc11c6a01fc71a82fb1c2235bc2a0804b198201940f881c902aa129c22e8e1f00f6389c70d84fd0121024e0258d6f1982019400181e103fe024c71a84450a8207240a187851c3e38444028132812700ec6608f4f1c3e0f8c3c2925a800f3844660859b07d2001c70f407f8f0a03fc713407b991a01ec03f8e270752116470d407f8f0a01ee1d18c8d1c220e9c22f8e1a80bb01f464683a30762015421a83b71c3638d47088051005e017466082fb02be0a443a881e10dba000c10c90eb22523cac6e5405d876e384402a8e350a7e01f464683b11c3601440ae8435074600ec1fe83e71c66387c0498f050b3a3d74363856d1b96126401881ad1c5e36b40f581cb0a924a6487b8f0d08821492021c0d10ac900c60d88189056e0174021807b015202c4962807f01822b7431b80310ebe03744e740b1839e06c40c4805d00f609e42a881df021218da054c0a903123b9409740a980f601740c481b101520444085807f0c6d02a615b805d0162044c06e80a88163042487d82b70153010c1cd806880f701ec05880d3031207ec2b18bec80f702c406982b7015207ec021807b00ba012c0e780fb0a0a1af4025805d031206c4064841f01de027c01d84cb026d03ee08980dd0de503be85886050c020472069c0b103f6078415b80a90312154406480c1009615943af80550762124c646813f1add02c615b8128815305ac7d681fb0aa215941d182b700f602a41d78c8d1ade386c028871481533eb40f08551056e010c03d804b0aca0e8c68e80a91c221e341cd847501d603747d1871b1c66137405f40a980962482021c0a9016206240218189052d02a605480d301f502a60fd8af080f7017407782b9015207ec251807b07622b7203dc0ef056e062415c805d00f6128c13781e30afe0c1410a40ef815206240fd80ef018105ae01581a90e3903be07782b701a646da077c0fb056e46da054c0a9056e35ba054c55100ba077c15c8109056e06240d8800b0032347414280df190207c40b580a9046223dc077891682d7002c0604167817609320b2cf85217d05864ee842f08422f245e689790efa2f3a02ac5f1008f0154299804680ab0ee402a410782120f7a02ac1070ce6086c00780f9076e01540344107801e05841db92bb0b3e00240078107089a11442e58249067209ac034416181ce05e2083c1830cb6070a007c107001d04e67df8068801f059c007816b0012058409c84e3086a059411f92bb0cd6) (ReplayFast.packedGroup 6 0x3620f800d006a0c5c8fb4035807201bc009803304da1af40234021a35e008401a400d801a00ea044c10d020d021e0468a0d170613045ee8fbd0dde1cb43bf90011e5e08047b18bca801b00e400a806f0f0a004c019808901f201d400683570d7a09b419d80690c86021c0468b4a810f00e4009807500660224006806f06ae1af41368317002a0cec03480f91a9e17940098649002a086420f808d130e28345c184d307f2046409286850d121bbc3968763060608042b88f630b2a2f2c3d1871104061e1c043840a811b1ae412c899b01621902044c0f91a3a01d604480f480df00240078013026901b62db900e8037006c085839c8027004c087401d879e093a009c01d0872004c287401d802a00cc00e805f80ee003200ec43900be049c00980331e3a215c0d3806d04823bec2a880ad014e01fc0e8801c80db08dc126405f8026093a01ad2bb077e0e82013c2c30171007603481b3004e02440c78fbe8033048c01d400380ee01d41db83bb07620e8c03b801d0126189430f855d0ac6000c00782e50262090c0368d8500310076049801d00ee0eec2b180af000500761db83bb07620e8c03b80070126187c2ae856300060864007808f05ca00d464c8ca7218200741fe83e7194a327406a837d011900d61d180030432003c172800701aa025c00e832701521c1c368874f00de025420480351a723a5402f837d1d3500d619387070da2151c860800700a243b469e92bb06fa00d204bce871cca1404699408f8126003c1db8d831b4600ec1fe83e71b4236447ca808f093e0332049c0770126001a04ace9d21da352a037ce9f21da353201ac06f216a028c69e835b1f2a023c01a4093867201dc2f380d8811326bc07580ed138501de0448077012e18a4187801507423b9421c80930ac215ca049c4390e7e48c47dc81a7077a2b7434a871b045a0252044c015012e0e847728077013e0ec420f827f0ac207e40fe80970742001412092bb012618a416285db025a10d476d80d50622039401d861902ae1f0c3e287c10f2a1d0c3d680891696270c4a28b3b0d62065c2d685bb0b1a2d3c1c181d5077e3e041078764813f09fc0fc81fd257618a40968add1106079a04bc097002900fe01f80ca812f18a417a81f90e06001431482f503f24adc121803b1db61e5c3c291bc812718a404f407580664a5a029cfa70c59010e2a883a300a612dc2b28f1d0086090a029c3a300a615fc105857c80a7014c01983a30ad61af45b88ffb19c6018481384b30222025c03a808b8b46031203ac8270ad61a0403a898521be036a03ac56b0d7a141201bc12505b60664196810304be05f41a586850d0e05cc01b4005800a00cc03a800c800b003c06f8005071e1e14042407f8b6618942b24075801e01fa033ca69123602cc5388067012601d47f38a79146a0b4c52e40759236019c04986b5133a297405482a51469019e03a86c100cd01d65388075011629a2033ca6900ce29c4059c0750117246c51a83791082267401c8a7880eb369c48d406794d2494c03390e5034e3f649348a4f14ba29941b0836f000e28f408f8299255e29ba033c00b058a246c0ce92532462019c5378a69149e246c0828a5d015229942008075133a03ac08d86e50dce05443788181029e02649154075923600e453c847b1469019e00592310d82069c8728afb023e0bb202ed1eb0862119a02ac1490075013e7e883b4803f1744701400f801e007c02786730169013e0278ee5076e1112027c00f00fa003400287fc803f003c004804f0c52007c0fc8248809f003c03e800d0ffa003c0048250803f0bd4007c01f0186003c059804f01823d3c03380e7088e015401c8ee5001203e418d828b0c7a0c3441982bd00ba0504134852a80ab007c0608f4f009e030c0078ee500aa0e8c206823c80cf007c061804f001e199432d808b00cd013e02a84450186013c0078055003e19cc05f807d00123d3c7728ff712524b040718074809f030c00f804e818716a400fc179213a05e403e80552036002406089291f1e029c056800f01660e8c0c6859f04364aec34b80e70a960f841c283770ace172c16b80f9003e05947c284df035e08743658e2908621d92060c055088902fe02a91f3088901ae27f877700d502ce21c92ca815302a405884c51332135c53640b18bd602c426980fd14cd02c62f580fd133502ae1c680d8813f00e42fb4037864200da009c439002500b6016815880430084133409b8a520e4203ac2bd00e9024e0558a7314ee1ae406f809f034e267c04d800b01820264058833b148e039406c8093024a2762058c0ab14e6069c06f800b0182018c04f899f01ca036417a809301aa0382055c0d914ee02a44cf80e50986297a054c0df013f002c58a409b94f6267c357809b123a002c2c7803b0132135c16f80e4813729dc4cf8a7b14e6247419a87b108621d142844093923a203c4cf407983de31d2035c27d0a39013e01c834080930364003403f807e03e2022c2cd000d00fe00a803f1629010e10583228063157c0e6402b8aa2010a00cc3530c59005606f802b15220054178802b01be2a44018801581be158c06f802b152200540278045009600e423580190ca1011602780150072037c015824f1522012c0d383ad008a2494034807901960122022c039049e074c12692bb008a01ac006404f81be))) (q (q (ReplayFast.packedGroup 5 0x193480985470f7e0e5a008c00300fa004c1de854f003200040088017003a029c10c849f01ee007c010807d0746000c17a80d906e60a3a010c019000601f400983bd0a9e00040088017003a029c24f80f7003e2b7405683a3043203cc1b9828f00420e7c0554021800601f456e80f701e60e4c06b8146803f03342b3401d800601f44948011014e02bc056800f00aa0d9c95d809b01ee02740278068802f0044057923a8003006400880030076004c73a802f014e003c1d18017000201dc7658f4306d61d44384802d1b3619340ad80232395000600b80190006004c73a807d001e0e8c10c8373003a3b2c000401d800601f42e5857300e2059a00bc0190022000c01d807d1252004c007801d06e6033c5a98121204a005a000cb530001007600980770271006600c817500210006001800117d21b4c6808d9d0ea20aca00cc07d00be078400180131cea0e8c10c8b5300021b3c38083271b2d004e10c80130006003c7618003004e0e8c2a08d2d00a20ebc74b40178152000c031819500ce02bc04c88f7024224648c68f8d122202843c740138006365a008c07d001b0314001c01500662c540068003002613aa006c00d00de1e14040400d802a003411b900b002a000c057801309d600540068237000602bc1a28011002a00cc09d80170c8e1b1c044817680233d4403787850289003600a80af000601bc3c2801300220034012803109ce04f2006c03b001a01dc00a80af017a00fc693801100de1e140198019036e3c142078435093a010200cc0111c061e1403784812576005405e878500663c1420784350a7612740448778801b004400a80af017a00fc0018013083e00740108d27001a00cc01a801f003100d60fa807880330a2c00a80af0006004c20f890d128a252c00c88fb04ea040449c4021803a0054057800300de1e1400980210063005405780030d91008601284e71ea20d241ec401da576005405780a7015a000c019805b07021b1c00e82ff07820c6200ec015058a02bc05e803f0006004c20f8d27001b01ac0064011802a01bc77d400d9fc601d2001c00d000617b400880150506059c05d801d05d9004601080110091008600685ed0176004401086070089008600a800d00de029412081a9049d0046006803310ae000c01885630021000e001800d801a01bc01a80211f0a087c166402180de00d401c8013061201bc01a81ed2576003401c80f9058a00543c2803301b209a404482bf1f7e00843ee4035801a00d400a8f85058a098c06c4035801a0b1435e8057006a00342b182cc806b00d4331800d002a00442eb866f059a18041e440358d7a0034162806f00a5) (ReplayFast.packedGroup 4 0x2e0c01b803c8017005400080031f0e4aec0048099014e02b401d842f085a002c83385b706fe3d8c787907306be01b40308179079a080410582370faa0db42fc92c7168a3dac0ca8a0d17060c740928f1d037e01fc0a980430dde41b45f1400b802a00ec053800100063e1c95d800904b6069c7b5806306ca063c872902500360582004c003001207840058add01be021405680a700023dac12d90671ec63c3c839835f0fde082c7a883f70c22115c24440098026005400b8009048a00540008003001e00440148f6b03f20162008c00320ce08a4008400f802a00040079067029a1002007c013002a00ec00b80092576003c00080031f0e006403d805904c6020c1678f1d0ede00ac17f821f252900660018228802f0054001824d1ec61a5c7dc80108027000c1148015000600447b182370889004612d8000801f0004807806d040e092412d8003034e3c0c8e48713077d0006001800f00ca03140018d97001e07c400780650002000c10c803b0022406c11b8f1d1cea151c22e8001000615fc1268f631d32218413b401180063954008800f00ca017c1a480068023000c000800f015e019449480111e3a05ea008ca3f231a1d9a007c033001d000603e8001001f000c64f40018026000c01d80190002005c73a807d001e0e8c10c83bd0022)) (q (ReplayFast.packedGroup 3 0x1c17680030066037c0068add064a08dc4948317014e006404c8005058a0004045824d04923d8c21f85b10b6a0ac40eb823304b604ac05b8315077e03a41a28451233612bc0b182df0d722eec043807309dd0026000803300060022008c019002202a42f58a5a802300040338011086200ea008c019001a019c04c891913361ae4353400f800e01dc1ac400995ba24a402591ad05a9001e0078009000e004402685630831004600c80110002158c3e6843100ce00cc172401180ba00060008014801f0e8c005400d80660032005c0150002000c00580c51e0603c4042863500da3e1c004803b085e10b45b78987141a) (ReplayFast.packedGroup 1 0x2c0079253000600cc0628001034602bc0044001800e00cc02f800705ea00440198115000e0bb415880df000a004400c800100660c64211883a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26704 : (runProg 6 (evenMask 217) (s26704,get4 s26704 0) p26704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h72 h76 h82 h87 h88 h90 h96 h102 h106 h108 h114 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s26704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R (R Z5175 u106 106) u120 120),Z1023,Z1023⟩,⟨Z1943,Z6168,Z1943,Z1943⟩,⟨(R u127 Z3045 127),Z7637,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4414 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1294,(R Z5330 u90 90),Z1294,Z1294⟩,⟨(R Z2214 u44 44),Z6806,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3228,Z7757,Z3228,Z3228⟩⟩,⟨⟨Z512,(R (R Z4914 u76 76) u106 106),Z512,Z512⟩,⟨(R Z1470 u31 31),(R Z5513 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2475 u44 44),(R Z7046 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3489⟩,⟨⟨(R u15 Z732 15),(R (R Z5040 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1773,(R Z5692 u106 106),Z1773,Z1773⟩,⟨(R u113 Z2743 113),(R Z7250 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4176,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1080 24),Z5204,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2031,Z6320,Z2031,Z2031⟩,⟨Z3101,Z7663,Z3101,Z3101⟩⟩,⟨⟨Z272,(R Z4556 u102 102),Z272,Z272⟩,⟨Z1311,Z5348,Z1311,Z1311⟩,⟨Z2330,Z6867,Z2330,Z2330⟩,⟨(R u127 Z3257 127),(R (R Z7790 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4938 u76 76) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1506,(R Z5547 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2515 49),Z7117,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3566⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5072,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1817,(R (R Z5793 u102 102) u120 120),Z1817,Z1817⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z7283 u44 44) u82 82) u108 108),(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4264,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5249 u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2086,Z6512,Z2086,Z2086⟩,⟨(R u127 Z3163 127),Z7693,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u88 88),(R Z4624 u106 106),(R (R u72 (R Z400 u71 71) 72) u88 88),(R (R u72 (R Z400 u71 71) 72) u88 88)⟩,⟨(R Z1392 u95 95),Z5381,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2357,(R (R Z6977 u44 44) u108 108),Z2357,Z2357⟩,⟨(R u127 Z3296 127),(R (R Z7823 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z676,(R (R (R Z4972 u76 76) u90 90) u106 106),Z676,Z676⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5568 u90 90) u106 106),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),Z7156,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3618⟩,⟨⟨Z917,(R (R Z5108 u90 90) u106 106),Z917,Z917⟩,⟨Z1874,(R (R Z5815 u102 102) u120 120),Z1874,Z1874⟩,⟨(R u49 Z2921 49),Z7382,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4303 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1259,(R Z5284 u102 102),Z1259,Z1259⟩,⟨(R Z2133 u106 106),(R (R Z6688 u44 44) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3212,(R (R Z7726 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z450 65),Z4692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,(R Z5399 u106 106),Z1410,Z1410⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7017 u44 44) u108 108),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3418⟩,⟨⟨Z711,(R Z5017 u76 76),Z711,Z711⟩,⟨Z1723,(R Z5619 u102 102),Z1723,Z1723⟩,⟨(R u116 Z2683 116),(R Z7218 u82 82),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3670⟩,⟨⟨Z970,(R Z5150 u106 106),Z970,Z970⟩,⟨Z1927,(R Z5869 u120 120),Z1927,Z1927⟩,⟨Z2981,Z7578,Z2981,Z2981⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4120 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1052 87),(R Z5184 u120 120),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1990,(R Z6200 u82 82),Z1990,Z1990⟩,⟨(R u127 Z3056 127),Z7642,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4436 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R Z5334 u90 90),Z1298,Z1298⟩,⟨(R Z2238 u108 108),Z6818,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7762 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4920 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R (R Z5518 u90 90) u120 120),Z1490,Z1490⟩,⟨(R Z2479 u44 44),Z7095,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3496⟩,⟨⟨(R u79 Z743 79),(R Z5052 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R Z5757 u102 102),Z1783,Z1783⟩,⟨Z2756,(R Z7256 u82 82),Z2756,Z2756⟩,Z3741⟩⟩,⟨⟨⟨Z35,Z4190,Z35,Z35⟩,⟨(R u24 Z1087 24),(R Z5222 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2036,Z6408,Z2036,Z2036⟩,⟨(R u116 Z3112 116),Z7669,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z281,Z4572,Z281,Z281⟩,⟨(R Z1362 u31 31),Z5353,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2344,(R (R Z6877 u44 44) u108 108),Z2344,Z2344⟩,⟨(R u63 Z3265 63),Z7801,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4944 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R (R Z5551 u90 90) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z7124,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5078,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1825,(R (R (R Z5799 u102 102) u106 106) u120 120),Z1825,Z1825⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),(R Z7292 u82 82),(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4282,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R Z5268 u102 102),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95)⟩,⟨Z2093,Z6580,Z2093,Z2093⟩,⟨Z3177,Z7704,Z3177,Z3177⟩⟩,⟨⟨(R (R u72 (R Z404 u71 71) 72) u88 88),(R Z4640 u120 120),(R (R u72 (R Z404 u71 71) 72) u88 88),(R (R u72 (R Z404 u71 71) 72) u88 88)⟩,⟨Z1397,(R Z5385 u102 102),Z1397,Z1397⟩,⟨Z2361,Z6993,Z2361,Z2361⟩,⟨Z3326,Z7829,Z3326,Z3326⟩⟩,⟨⟨Z690,(R (R Z4977 u76 76) u90 90),Z690,Z690⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5579 u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2610 49),Z7162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩,⟨⟨(R Z939 u23 23),(R Z5114 u90 90),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1891,(R Z5825 u120 120),Z1891,Z1891⟩,⟨(R u113 Z2943 113),Z7423,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩⟩,⟨⟨⟨Z161,Z4312,Z161,Z161⟩,⟨Z1274,(R (R Z5295 u106 106) u120 120),Z1274,Z1274⟩,⟨Z2142,Z6738,Z2142,Z2142⟩,⟨Z3216,Z7742,Z3216,Z3216⟩⟩,⟨⟨Z471,Z4708,Z471,Z471⟩,⟨Z1414,Z5403,Z1414,Z1414⟩,⟨(R (R Z2399 u102 102) u106 106),Z7026,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3434⟩,⟨⟨Z716,(R (R (R Z5022 u76 76) u102 102) u106 106),Z716,Z716⟩,⟨Z1735,(R Z5623 u102 102),Z1735,Z1735⟩,⟨(R (R u116 (R Z2696 u114 114) 116) u120 120),(R Z7227 u82 82),(R (R u116 (R Z2696 u114 114) 116) u120 120),(R (R u116 (R Z2696 u114 114) 116) u120 120)⟩,Z3697⟩,⟨⟨(R u24 Z975 24),(R Z5157 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,⟨Z2989,Z7590,Z2989,Z2989⟩,(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4136 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1063 87),(R Z5190 u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2006,(R Z6228 u82 82),Z2006,Z2006⟩,⟨(R u127 Z3063 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4460 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1302,(R Z5338 u90 90),Z1302,Z1302⟩,⟨Z2300,Z6832,Z2300,Z2300⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7769,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4925 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1496 u95 95),(R (R Z5525 u90 90) u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2502 u108 108),(R (R Z7102 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3517⟩,⟨⟨(R u79 Z753 79),Z5057,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1797,(R Z5765 u120 120),Z1797,Z1797⟩,⟨Z2769,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2769,Z2769⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1092 24),(R (R Z5228 u90 90) u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2044,(R (R Z6432 u44 44) u108 108),Z2044,Z2044⟩,⟨(R u63 Z3127 63),Z7677,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z290,(R Z4592 u102 102),Z290,Z290⟩,⟨Z1369,(R Z5373 u102 102),Z1369,Z1369⟩,⟨Z2349,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2349,Z2349⟩,⟨(R u63 Z3269 63),(R (R Z7810 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4949 u76 76) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1514 32),(R (R Z5555 u90 90) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2535 113),Z7131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5082,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 Z1850 116),(R (R Z5804 u102 102) u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7348 u44 44) u108 108),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4292,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),Z5276,(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨Z2108,Z6624,Z2108,Z2108⟩,⟨Z3195,Z7710,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z426 1),(R Z4656 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1401 32),(R Z5389 u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2365,Z6999,Z2365,Z2365⟩,⟨Z3357,(R (R Z7836 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z694,(R (R Z4984 u76 76) u106 106),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5584 u90 90) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7169,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3641⟩,⟨⟨(R u87 Z949 87),(R Z5129 u102 102),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1911,(R Z5843 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R (R Z7456 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3876⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4388 u90 90) u102 102),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1283 u90 90),(R Z5307 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2146,Z6747,Z2146,Z2146⟩,⟨Z3220,Z7747,Z3220,Z3220⟩⟩,⟨⟨Z483,(R Z4724 u120 120),Z483,Z483⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5407,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7032,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3452⟩,⟨⟨Z720,(R (R (R Z5026 u76 76) u102 102) u120 120),Z720,Z720⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5650 u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),(R Z7236 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3708⟩,⟨⟨(R u24 Z982 24),(R Z5161 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1935,Z6096,Z1935,Z1935⟩,⟨(R (R Z3013 u90 90) u114 114),Z7604,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R Z5199 u102 102),Z1076,Z1076⟩,⟨(R Z2027 u71 71),Z6264,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R (R Z3095 u44 44) u52 52),Z7653,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z247,(R Z4488 u106 106),Z247,Z247⟩,⟨Z1306,(R Z5343 u102 102),Z1306,Z1306⟩,⟨Z2326,(R (R Z6843 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u127 Z3251 127),Z7780,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z586,(R Z4933 u76 76),Z586,Z586⟩,⟨(R u32 Z1501 32),(R Z5531 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2509 49),Z7111,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3555⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5066 u106 106),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1812,(R (R Z5789 u102 102) u106 106),Z1812,Z1812⟩,⟨Z2777,(R Z7274 u82 82),Z2777,Z2777⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4236,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R Z5238 u102 102),Z1111,Z1111⟩,⟨(R u72 Z2074 72),Z6472,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u127 Z3152 127),Z7683,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4608 u102 102),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1381,Z5377,Z1381,Z1381⟩,⟨Z2353,Z6971,Z2353,Z2353⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7817,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4967 u76 76) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1534,(R (R Z5559 u90 90) u106 106),Z1534,Z1534⟩,⟨(R u113 Z2539 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3614⟩,⟨⟨Z886,Z5087,Z886,Z886⟩,⟨(R u116 Z1860 116),(R Z5810 u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u24 Z2875 24),(R (R Z7365 u44 44) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4299,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5280 u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2125,Z6668,Z2125,Z2125⟩,⟨Z3201,Z7717,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z441 65),(R Z4672 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1405 32),(R Z5394 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2377,(R (R Z7011 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3375,(R (R Z7845 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z702,(R (R Z4993 u76 76) u102 102),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5608 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7200 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨(R u87 Z961 87),Z5136,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1922 u102 102),Z5853,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2961,Z7571,Z2961,Z2961⟩,Z3881⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4404 u90 90),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1290,(R Z5311 u120 120),Z1290,Z1290⟩,⟨Z2156,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2156,Z2156⟩,⟨Z3224,Z7752,Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4905 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1452,Z5414,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7041 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3460⟩,⟨⟨(R u15 Z726 15),(R (R Z5033 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R (R Z5677 u102 102) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3721⟩,⟨⟨(R u116 Z1005 116),Z5168,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1939,Z6136,Z1939,Z1939⟩,⟨Z3018,(R (R Z7626 u44 44) u108 108),Z3018,Z3018⟩,(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4112 u76 76) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1046 u23 23),(R Z5176 u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1944,(R Z6176 u82 82),Z1944,Z1944⟩,⟨(R u127 Z3049 127),(R (R Z7638 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4416 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1295,(R (R Z5331 u90 90) u102 102),Z1295,Z1295⟩,⟨Z2229,Z6807,Z2229,Z2229⟩,⟨Z3229,Z7758,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z518 15),(R Z4917 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u31 31),(R (R Z5514 u90 90) u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2476 u44 44),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3491⟩,⟨⟨(R u15 Z735 15),(R Z5045 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1774,(R Z5702 u120 120),Z1774,Z1774⟩,⟨(R u113 Z2744 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4180 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5205 u120 120),Z1082,Z1082⟩,⟨Z2032,Z6328,Z2032,Z2032⟩,⟨(R u116 Z3106 116),Z7665,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z273 u8 8),Z4560,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1341,(R Z5349 u120 120),Z1341,Z1341⟩,⟨Z2331,(R (R Z6869 u44 44) u108 108),Z2331,Z2331⟩,⟨(R u127 Z3258 127),Z7797,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R Z4939 u76 76),Z618,Z618⟩,⟨Z1507,(R (R Z5548 u90 90) u120 120),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z7120,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3572⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5074 u90 90),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1818,(R (R Z5796 u102 102) u106 106),Z1818,Z1818⟩,⟨(R (R Z2801 u114 114) u120 120),(R (R (R Z7285 u44 44) u82 82) u108 108),(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4274,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5251 u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2087,(R (R Z6516 u44 44) u108 108),Z2087,Z2087⟩,⟨(R u127 Z3164 127),Z7695,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u72 (R Z401 u71 71) 72),Z4628,(R u72 (R Z401 u71 71) 72),(R u72 (R Z401 u71 71) 72)⟩,⟨(R Z1393 u95 95),(R Z5382 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,Z6978,Z2358,Z2358⟩,⟨Z3317,(R (R Z7825 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z682,(R (R Z4973 u76 76) u90 90),Z682,Z682⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5569 u90 90) u106 106) u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z7157,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3619⟩,⟨⟨Z925,(R Z5111 u90 90),Z925,Z925⟩,⟨Z1879,(R Z5816 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2930 49),(R (R Z7383 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3863⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4304 u120 120),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1260,Z5288,Z1260,Z1260⟩,⟨(R Z2134 u106 106),(R Z6731 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3213,Z7728,Z3213,Z3213⟩⟩,⟨⟨(R u65 Z452 65),Z4696,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1411 32),(R (R Z5400 u106 106) u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R (R Z2396 u102 102) u106 106),Z7020,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3420⟩,⟨⟨Z712,(R (R Z5018 u76 76) u120 120),Z712,Z712⟩,⟨Z1725,(R Z5620 u102 102),Z1725,Z1725⟩,⟨(R u116 Z2693 116),(R Z7220 u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3680⟩,⟨⟨(R u24 Z971 24),Z5153,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1928,(R Z5870 u120 120),Z1928,Z1928⟩,⟨Z2984,Z7579,Z2984,Z2984⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4124,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1053 87),Z5186,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2001,(R Z6204 u82 82),Z2001,Z2001⟩,⟨(R u127 Z3057 127),Z7644,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4440,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1299,(R Z5335 u90 90),Z1299,Z1299⟩,⟨(R Z2240 u108 108),Z6822,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3237 63),Z7764,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4921 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z5519 u90 90),Z1493,Z1493⟩,⟨Z2494,Z7096,Z2494,Z2494⟩,Z3498⟩,⟨⟨(R u79 Z746 79),(R (R Z5054 u76 76) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R (R Z5758 u102 102) u120 120),Z1788,Z1788⟩,⟨Z2765,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2765,Z2765⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4192,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1088 24),(R Z5223 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2038,Z6416,Z2038,Z2038⟩,⟨(R u116 Z3115 116),Z7671,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u72 Z284 72),Z4576,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1363 u31 31),(R Z5354 u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2345,(R (R Z6896 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R (R Z7803 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4945 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1511 32),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2532 113),Z7127,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3579⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5079 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1831,(R (R Z5800 u102 102) u106 106),Z1831,Z1831⟩,⟨Z2806,Z7336,Z2806,Z2806⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4284,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5269,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2095,(R (R Z6584 u44 44) u108 108),Z2095,Z2095⟩,⟨Z3184,Z7705,Z3184,Z3184⟩⟩,⟨⟨Z406,Z4644,Z406,Z406⟩,⟨Z1398,(R Z5386 u102 102),Z1398,Z1398⟩,⟨Z2362,Z6994,Z2362,Z2362⟩,⟨Z3327,Z7832,Z3327,Z3327⟩⟩,⟨⟨Z691,(R (R Z4978 u76 76) u90 90),Z691,Z691⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5581 u90 90) u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7163 u44 44) u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3635⟩,⟨⟨(R Z940 u23 23),(R Z5118 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1894,(R Z5832 u120 120),Z1894,Z1894⟩,⟨(R u113 Z2946 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4372 u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1277,(R Z5296 u106 106),Z1277,Z1277⟩,⟨Z2143,Z6740,Z2143,Z2143⟩,⟨Z3217,(R (R Z7743 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z472,(R Z4712 u120 120),Z472,Z472⟩,⟨Z1429,Z5404,Z1429,Z1429⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z7027 u44 44) u108 108),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3437⟩,⟨⟨Z717,(R (R Z5023 u76 76) u102 102),Z717,Z717⟩,⟨Z1736,(R Z5624 u102 102),Z1736,Z1736⟩,⟨(R (R u116 (R Z2699 u114 114) 116) u120 120),(R Z7229 u82 82),(R (R u116 (R Z2699 u114 114) 116) u120 120),(R (R u116 (R Z2699 u114 114) 116) u120 120)⟩,Z3701⟩,⟨⟨(R u24 Z976 24),(R (R Z5158 u102 102) u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1932,Z6076,Z1932,Z1932⟩,⟨Z2990,(R (R Z7592 u44 44) u108 108),Z2990,Z2990⟩,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1064 87),(R Z5194 u90 90),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2009,(R Z6232 u82 82),Z2009,Z2009⟩,⟨Z3071,Z7648,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z238 65),Z4464,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1303,(R Z5339 u90 90),Z1303,Z1303⟩,⟨Z2312,(R (R Z6834 u44 44) u108 108),Z2312,Z2312⟩,⟨(R u127 Z3248 127),Z7770,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4927 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1497 u95 95),(R Z5528 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2503 u108 108),Z7106,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3524⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u95 95),(R Z5059 u90 90),(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R u79 (R Z757 u71 71) 79) u95 95)⟩,⟨Z1798,(R (R Z5771 u106 106) u120 120),Z1798,Z1798⟩,⟨Z2773,(R Z7268 u82 82),Z2773,Z2773⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,(R Z5231 u90 90),Z1093,Z1093⟩,⟨Z2047,Z6444,Z2047,Z2047⟩,⟨(R u63 Z3128 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4596 u102 102) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1370,Z5374,Z1370,Z1370⟩,⟨Z2350,(R Z6915 u82 82),Z2350,Z2350⟩,⟨(R u63 Z3270 63),(R (R Z7811 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4950 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1515 32),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2536 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5084,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1851,(R Z5805 u102 102),Z1851,Z1851⟩,⟨(R u127 Z2849 127),Z7352,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4296,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5277 u102 102),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2109,Z6628,Z2109,Z2109⟩,⟨Z3197,Z7711,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),(R Z4660 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R Z5390 u106 106),Z1402,Z1402⟩,⟨Z2366,Z7000,Z2366,Z2366⟩,⟨Z3359,Z7838,Z3359,Z3359⟩⟩,⟨⟨Z695,(R Z4987 u76 76),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5585 u90 90) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7181 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3642⟩,⟨⟨(R u87 Z950 87),(R Z5131 u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1918 u102 102),(R (R Z5847 u106 106) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z7481 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4392 u90 90),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1285 u90 90),Z5308,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2153,(R Z6751 u82 82),Z2153,Z2153⟩,⟨Z3221,Z7748,Z3221,Z3221⟩⟩,⟨⟨Z484,(R Z4728 u120 120),Z484,Z484⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5409 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7033,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3454⟩,⟨⟨Z721,(R (R Z5027 u76 76) u102 102),Z721,Z721⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5673 u102 102) u106 106),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u49 Z2719 49),(R Z7237 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3716⟩,⟨⟨Z984,(R (R Z5162 u102 102) u120 120),Z984,Z984⟩,⟨Z1936,(R Z6104 u82 82),Z1936,Z1936⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z7612,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,(R Z4084 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4164 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1077 24),Z5200,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2028 u71 71),Z6272,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7655 u44 44) u108 108),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z267,(R Z4504 u120 120),Z267,Z267⟩,⟨Z1307,Z5344,Z1307,Z1307⟩,⟨Z2327,(R (R Z6851 u44 44) u108 108),Z2327,Z2327⟩,⟨(R u127 Z3253 127),(R (R Z7782 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4934 u76 76) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1502 32),(R (R Z5542 u90 90) u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2510 49),Z7112,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3560⟩,⟨⟨(R u15 Z762 15),Z5069,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R Z5790 u102 102),Z1813,Z1813⟩,⟨Z2778,(R Z7276 u82 82),Z2778,Z2778⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4240,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,Z5243,Z1112,Z1112⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z6476 u44 44) u108 108),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u127 Z3153 127),Z7689,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4612 u102 102) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1388 u95 95),Z5378,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2354,Z6972,Z2354,Z2354⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7818 u44 44) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4969 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1535,(R Z5562 u90 90),Z1535,Z1535⟩,⟨(R (R u113 Z2540 113) u114 114),Z7144,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3615⟩,⟨⟨Z887,(R Z5103 u90 90),Z887,Z887⟩,⟨(R u116 Z1863 116),(R (R Z5811 u102 102) u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2880 u52 52),Z7370,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4300,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R (R Z1205 u8 8) u23 23) 24),(R Z5281 u102 102),(R u24 (R (R Z1205 u8 8) u23 23) 24),(R u24 (R (R Z1205 u8 8) u23 23) 24)⟩,⟨Z2128,Z6672,Z2128,Z2128⟩,⟨Z3208,(R (R Z7718 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z446 65),Z4680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1406 32),Z5395,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2378,Z7012,Z2378,Z2378⟩,⟨Z3378,(R (R Z7848 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z5000 u76 76),Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5613,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7215 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3665⟩,⟨⟨(R u87 Z962 87),Z5137,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1923,(R Z5857 u120 120),Z1923,Z1923⟩,⟨Z2965,(R (R Z7573 u44 44) u108 108),Z2965,Z2965⟩,Z3882⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4408 u90 90),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1291,Z5312,Z1291,Z1291⟩,⟨(R Z2162 u44 44),(R Z6763 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3225,Z7753,Z3225,Z3225⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4907 u76 76) u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1454,(R Z5415 u120 120),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7042 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨(R u15 Z727 15),(R Z5034 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R Z5678 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2733 113),(R Z7244 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3722⟩,⟨⟨(R u116 Z1006 116),(R Z5169 u120 120),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1940,Z6140,Z1940,Z1940⟩,⟨(R u63 Z3024 63),Z7633,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4114 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,(R Z5177 u106 106),Z1048,Z1048⟩,⟨Z1978,(R Z6184 u82 82),Z1978,Z1978⟩,⟨(R u127 Z3050 127),Z7639,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4420 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1296,(R Z5332 u90 90),Z1296,Z1296⟩,⟨(R Z2236 u108 108),(R (R Z6813 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3232 63),(R (R Z7759 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4918 u76 76) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,(R Z5515 u90 90),Z1478,Z1478⟩,⟨(R Z2477 u44 44),(R Z7052 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3493⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5049 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1775,(R Z5753 u102 102),Z1775,Z1775⟩,⟨(R u113 Z2745 113),(R Z7253 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1083,Z5206,Z1083,Z1083⟩,⟨Z2033,Z6344,Z2033,Z2033⟩,⟨(R u116 Z3108 116),Z7667,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4564 u106 106),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1343,Z5350,Z1343,Z1343⟩,⟨Z2342,(R (R Z6874 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u127 Z3260 127),(R (R Z7798 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4942 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R Z5549 u90 90),Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z7121,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3574⟩,⟨⟨(R u79 Z788 79),Z5075,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1819,(R (R Z5797 u102 102) u106 106),Z1819,Z1819⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z7286 u44 44) u82 82) u108 108),(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4276,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5254,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2089,Z6544,Z2089,Z2089⟩,⟨(R u127 Z3165 127),Z7696,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),Z4632,(R (R u72 (R Z402 u71 71) 72) u88 88),(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨Z1394,(R (R Z5383 u102 102) u106 106),Z1394,Z1394⟩,⟨Z2359,Z6980,Z2359,Z2359⟩,⟨Z3318,(R (R Z7826 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z684,(R (R Z4975 u76 76) u90 90),Z684,Z684⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5570 u90 90) u106 106),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),(R (R Z7158 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3620⟩,⟨⟨Z926,(R (R Z5112 u90 90) u120 120),Z926,Z926⟩,⟨Z1885,(R Z5819 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2932 49),(R (R Z7390 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4306,Z141,Z141⟩,⟨Z1261,(R Z5289 u120 120),Z1261,Z1261⟩,⟨Z2135,Z6735,Z2135,Z2135⟩,⟨Z3214,(R (R Z7736 u44 44) u108 108),Z3214,Z3214⟩⟩,⟨⟨Z459,(R Z4700 u120 120),Z459,Z459⟩,⟨(R u32 Z1412 32),(R Z5401 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2397 u106 106),Z7021,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3432⟩,⟨⟨Z714,(R Z5019 u76 76),Z714,Z714⟩,⟨Z1733,(R Z5621 u102 102),Z1733,Z1733⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩,Z3684⟩,⟨⟨Z972,(R Z5154 u120 120),Z972,Z972⟩,⟨Z1929,(R (R Z6012 u44 44) u108 108),Z1929,Z1929⟩,⟨Z2985,(R (R Z7583 u44 44) u108 108),Z2985,Z2985⟩,(R Z3962 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4126,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1057,(R Z5187 u120 120),Z1057,Z1057⟩,⟨Z2002,(R Z6212 u82 82),Z2002,Z2002⟩,⟨(R u127 Z3061 127),Z7645,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4444 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1300,(R Z5336 u90 90),Z1300,Z1300⟩,⟨Z2241,(R (R Z6824 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u63 Z3238 63),Z7765,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4923 u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1494 u95 95),(R Z5522 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2495,Z7097,Z2495,Z2495⟩,Z3500⟩,⟨⟨(R u79 Z747 79),(R (R Z5055 u76 76) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,(R Z5760 u102 102),Z1789,Z1789⟩,⟨Z2767,(R Z7264 u82 82),Z2767,Z2767⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4200 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1089 24),(R Z5225 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2041,Z6420,Z2041,Z2041⟩,⟨(R Z3120 u108 108),Z7672,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4580 u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1364 u31 31),(R Z5356 u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2347,(R Z6902 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z7807,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4946 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1512 32),(R (R Z5553 u90 90) u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2533 113),Z7128,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5080,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5801 u102 102) u106 106),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u63 Z2814 63),(R (R Z7338 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4286 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),Z5273,(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95)⟩,⟨Z2096,Z6608,Z2096,Z2096⟩,⟨Z3188,(R (R Z7707 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z414 1),Z4648,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1399 32),(R (R Z5387 u102 102) u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2363,(R (R Z6996 u44 44) u108 108),Z2363,Z2363⟩,⟨Z3351,(R (R Z7833 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z692,(R Z4981 u76 76),Z692,Z692⟩,⟨Z1659,(R Z5582 u90 90),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7165 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3637⟩,⟨⟨Z941,(R Z5120 u106 106),Z941,Z941⟩,⟨Z1896,(R Z5835 u120 120),Z1896,Z1896⟩,⟨(R u113 Z2947 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4376 u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1280,(R Z5297 u106 106),Z1280,Z1280⟩,⟨Z2144,(R (R Z6743 u44 44) u108 108),Z2144,Z2144⟩,⟨Z3218,Z7744,Z3218,Z3218⟩⟩,⟨⟨Z475,Z4716,Z475,Z475⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5405 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2401,(R (R Z7029 u44 44) u108 108),Z2401,Z2401⟩,Z3439⟩,⟨⟨Z718,(R (R Z5024 u76 76) u102 102),Z718,Z718⟩,⟨Z1737,(R Z5629 u120 120),Z1737,Z1737⟩,⟨Z2700,(R Z7231 u82 82),Z2700,Z2700⟩,Z3703⟩,⟨⟨Z978,(R Z5159 u102 102),Z978,Z978⟩,⟨Z1933,Z6080,Z1933,Z1933⟩,⟨Z2992,Z7596,Z2992,Z2992⟩,(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1065 87),Z5195,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2024,Z6236,Z2024,Z2024⟩,⟨(R (R Z3092 u44 44) u52 52),Z7650,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z239 65),Z4468,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z5340,Z1304,Z1304⟩,⟨Z2318,Z6835,Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R (R Z7771 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z573,(R (R Z4928 u76 76) u102 102),Z573,Z573⟩,⟨(R Z1499 u95 95),(R (R Z5529 u90 90) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2504,Z7107,Z2504,Z2504⟩,Z3545⟩,⟨⟨Z758,Z5063,Z758,Z758⟩,⟨Z1799,(R Z5783 u120 120),Z1799,Z1799⟩,⟨Z2775,(R Z7270 u82 82),Z2775,Z2775⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R (R Z5232 u90 90) u120 120),Z1095,Z1095⟩,⟨(R u72 Z2063 72),Z6448,(R u72 Z2063 72),(R u72 Z2063 72)⟩,⟨(R u63 Z3140 63),(R (R Z7680 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4600 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1371,(R Z5375 u106 106),Z1371,Z1371⟩,⟨Z2351,(R (R Z6927 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7813,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4951 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1516 32),(R (R Z5557 u90 90) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2537 113),Z7133,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5085 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u116 Z1854 116),(R Z5807 u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7355,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4297,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1195 24),(R (R Z5278 u102 102) u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2121,(R (R Z6636 u44 44) u108 108),Z2121,Z2121⟩,⟨Z3198,(R (R Z7713 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4664 u106 106) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5391,Z1403,Z1403⟩,⟨Z2367,(R (R Z7004 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3372,Z7839,Z3372,Z3372⟩⟩,⟨⟨Z696,(R (R Z4988 u76 76) u120 120),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5586 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3649⟩,⟨⟨Z951,Z5134,Z951,Z951⟩,⟨(R Z1919 u102 102),(R Z5849 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),(R (R Z7482 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4396 u90 90) u106 106),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1286 u90 90),Z5309,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,(R Z6753 u82 82),Z2154,Z2154⟩,⟨Z3222,(R (R Z7749 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4732,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5412 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7036,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3456⟩,⟨⟨Z722,(R (R Z5028 u76 76) u102 102),Z722,Z722⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5674 u102 102),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2727 113),(R Z7238 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3718⟩,⟨⟨(R u24 Z987 24),(R Z5163 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R Z7613 u44 44) u108 108),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4168,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1078 24),(R Z5201 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2029 u71 71),(R (R Z6276 u44 44) u108 108),(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R (R Z3097 u44 44) u52 52),Z7659,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R Z270 u8 8),Z4508,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1308,(R Z5345 u106 106),Z1308,Z1308⟩,⟨Z2328,(R (R Z6858 u44 44) u108 108),Z2328,Z2328⟩,⟨(R u127 Z3254 127),(R (R Z7787 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4935 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1503 32),(R Z5543 u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2511 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3561⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5070 u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1814,(R Z5791 u102 102),Z1814,Z1814⟩,⟨Z2779,(R Z7277 u82 82),Z2779,Z2779⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4244 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,(R Z5244 u120 120),Z1122,Z1122⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,⟨(R u127 Z3154 127),Z7690,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4616 u102 102),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1389 u95 95),(R Z5379 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2355,Z6974,Z2355,Z2355⟩,⟨(R u127 Z3291 127),Z7821,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R (R (R Z4970 u76 76) u90 90) u102 102),Z669,Z669⟩,⟨Z1536,(R (R Z5563 u90 90) u120 120),Z1536,Z1536⟩,⟨(R u49 Z2546 49),(R (R Z7147 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3616⟩,⟨⟨Z888,(R Z5105 u90 90),Z888,Z888⟩,⟨(R Z1866 u108 108),(R Z5813 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2912,(R (R Z7378 u44 44) u108 108),Z2912,Z2912⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4301 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R (R Z5282 u102 102) u120 120),Z1235,Z1235⟩,⟨(R Z2130 u106 106),(R (R Z6676 u44 44) u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3210,(R (R Z7723 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z447 65),(R Z4684 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1407 32),Z5396,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2384,Z7014,Z2384,Z2384⟩,⟨Z3380,Z7851,Z3380,Z3380⟩⟩,⟨⟨Z706,(R (R Z5012 u76 76) u102 102),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5614 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2681 116),(R Z7216 u82 82),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3666⟩,⟨⟨Z963,(R Z5148 u102 102),Z963,Z963⟩,⟨Z1925,(R Z5863 u120 120),Z1925,Z1925⟩,⟨Z2977,Z7576,Z2977,Z2977⟩,Z3883⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4410 u90 90) u120 120),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1292,(R Z5327 u90 90),Z1292,Z1292⟩,⟨Z2189,(R (R Z6774 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3226,(R (R Z7754 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4911 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1468 u31 31),(R Z5511 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7043 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3467⟩,⟨⟨(R u15 Z728 15),(R (R Z5038 u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1771,(R Z5679 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2738 113),(R Z7247 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3724⟩,⟨⟨(R u116 Z1016 116),(R Z5173 u106 106),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1941,Z6148,Z1941,Z1941⟩,⟨(R u63 Z3025 63),Z7635,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4098 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4116 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1051 87),Z5183,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1983,(R Z6192 u82 82),Z1983,Z1983⟩,⟨(R u127 Z3051 127),Z7641,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4432,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1297,(R (R Z5333 u90 90) u106 106),Z1297,Z1297⟩,⟨(R Z2237 u108 108),Z6817,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3233 63),(R (R Z7761 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4919 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R Z5517 u90 90),Z1482,Z1482⟩,⟨Z2478,(R (R Z7063 u44 44) u108 108),Z2478,Z2478⟩,Z3495⟩,⟨⟨(R u79 Z742 79),(R (R Z5051 u76 76) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,(R (R Z5754 u102 102) u106 106),Z1782,Z1782⟩,⟨Z2753,(R Z7255 u82 82),Z2753,Z2753⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4188,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1086,Z5207,Z1086,Z1086⟩,⟨Z2035,Z6404,Z2035,Z2035⟩,⟨Z3110,(R (R Z7668 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u72 Z276 72),Z4568,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1355,Z5351,Z1355,Z1355⟩,⟨Z2343,(R (R Z6876 u44 44) u108 108),Z2343,Z2343⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7799,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4943 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R Z5550 u90 90),Z1509,Z1509⟩,⟨(R u113 Z2530 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3575⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z5076,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨Z1822,(R (R Z5798 u102 102) u106 106),Z1822,Z1822⟩,⟨(R (R Z2804 u102 102) u114 114),(R Z7288 u82 82),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4280 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1168 87),Z5256,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2090,(R (R Z6552 u44 44) u108 108),Z2090,Z2090⟩,⟨(R u127 Z3166 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u72 (R Z403 u71 71) 72) u88 88),Z4636,(R (R u72 (R Z403 u71 71) 72) u88 88),(R (R u72 (R Z403 u71 71) 72) u88 88)⟩,⟨(R u32 Z1395 32),(R Z5384 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2360,(R (R Z6987 u44 44) u108 108),Z2360,Z2360⟩,⟨Z3324,Z7828,Z3324,Z3324⟩⟩,⟨⟨Z688,(R (R (R Z4976 u76 76) u90 90) u120 120),Z688,Z688⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5571 u90 90) u106 106),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z7159,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3632⟩,⟨⟨(R Z938 u23 23),(R Z5113 u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1886,(R (R Z5820 u106 106) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2940 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩⟩,⟨⟨⟨Z156,Z4308,Z156,Z156⟩,⟨Z1273,(R Z5294 u106 106),Z1273,Z1273⟩,⟨Z2141,Z6736,Z2141,Z2141⟩,⟨Z3215,Z7741,Z3215,Z3215⟩⟩,⟨⟨Z463,Z4704,Z463,Z463⟩,⟨(R u32 Z1413 32),(R Z5402 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2398 u102 102),(R (R Z7022 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3433⟩,⟨⟨Z715,(R (R Z5021 u76 76) u102 102),Z715,Z715⟩,⟨Z1734,(R (R Z5622 u102 102) u120 120),Z1734,Z1734⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),(R Z7226 u82 82),(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,Z3686⟩,⟨⟨Z973,Z5156,Z973,Z973⟩,⟨Z1930,Z6044,Z1930,Z1930⟩,⟨Z2986,Z7587,Z2986,Z2986⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1058,Z5189,Z1058,Z1058⟩,⟨Z2004,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2004,Z2004⟩,⟨(R u127 Z3062 127),Z7646,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4456,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1301,(R (R Z5337 u90 90) u120 120),Z1301,Z1301⟩,⟨Z2295,Z6829,Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z7768,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4924 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1495 u95 95),(R (R Z5523 u90 90) u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2501 u108 108),Z7098,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3505⟩,⟨⟨(R u79 Z750 79),(R Z5056 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,Z5764,Z1791,Z1791⟩,⟨Z2768,(R Z7265 u82 82),Z2768,Z2768⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4208,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1091 24),(R (R Z5226 u90 90) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2042,Z6424,Z2042,Z2042⟩,⟨Z3124,(R (R Z7673 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u72 Z287 72),Z4588,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1366 u31 31),(R Z5360 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2348,(R Z6910 u82 82),Z2348,Z2348⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7808 u44 44) u108 108),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4948 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1513 32),(R (R Z5554 u90 90) u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2534 113),Z7130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5081 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 Z1847 116),(R Z5803 u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2846 127),Z7343,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4288 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R Z5274 u120 120),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95)⟩,⟨Z2107,(R (R Z6612 u44 44) u108 108),Z2107,Z2107⟩,⟨Z3194,Z7708,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z415 1),(R Z4652 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1400 32),(R Z5388 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2364,Z6997,Z2364,Z2364⟩,⟨Z3352,(R (R Z7835 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z693,(R (R Z4982 u76 76) u102 102),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5583 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7166 u44 44) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3639⟩,⟨⟨(R u87 Z948 87),(R Z5124 u120 120),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1897,(R Z5836 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2952 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩⟩,⟨⟨⟨Z165,(R Z4384 u90 90),Z165,Z165⟩,⟨(R Z1282 u90 90),(R Z5300 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2145,Z6746,Z2145,Z2145⟩,⟨Z3219,Z7746,Z3219,Z3219⟩⟩,⟨⟨Z478,Z4720,Z478,Z478⟩,⟨(R (R Z1442 u90 90) u96 96),Z5406,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7030 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3451⟩,⟨⟨Z719,(R (R Z5025 u76 76) u102 102),Z719,Z719⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),(R Z5647 u120 120),(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,⟨(R u49 Z2706 49),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3706⟩,⟨⟨(R u24 Z981 24),(R Z5160 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1934,(R (R Z6084 u44 44) u108 108),Z1934,Z1934⟩,⟨(R (R Z3012 u106 106) u114 114),(R (R Z7600 u44 44) u108 108),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4156 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,Z5198,Z1074,Z1074⟩,⟨(R Z2025 u71 71),Z6244,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R Z3094 u44 44),Z7651,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z244 u71 71),Z4476,(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1305,Z5342,Z1305,Z1305⟩,⟨Z2319,Z6838,Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R (R Z7777 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R (R Z4930 u76 76) u106 106),Z579,Z579⟩,⟨Z1500,(R Z5530 u90 90),Z1500,Z1500⟩,⟨(R Z2505 u108 108),Z7108,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3553⟩,⟨⟨(R u15 Z759 15),(R Z5064 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,(R Z5787 u120 120),Z1800,Z1800⟩,⟨Z2776,(R (R (R Z7273 u44 44) u82 82) u108 108),Z2776,Z2776⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4228 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,(R Z5233 u90 90),Z1110,Z1110⟩,⟨(R u72 Z2065 72),Z6452,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u127 Z3151 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4604 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1375,Z5376,Z1375,Z1375⟩,⟨Z2352,Z6944,Z2352,Z2352⟩,⟨(R u63 Z3272 63),Z7814,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4966 u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R (R Z5558 u90 90) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2538 113),Z7136,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3613⟩,⟨⟨Z885,Z5086,Z885,Z885⟩,⟨(R u116 Z1856 116),(R (R Z5808 u102 102) u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z7357 u44 44) u108 108),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4298,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5279 u102 102),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2122,(R (R Z6656 u44 44) u108 108),Z2122,Z2122⟩,⟨Z3200,Z7714,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z440 65),(R Z4668 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5393,Z1404,Z1404⟩,⟨Z2368,Z7009,Z2368,Z2368⟩,⟨Z3373,(R (R Z7844 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z697,(R Z4989 u76 76),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5589 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3654⟩,⟨⟨(R u87 Z960 87),(R Z5135 u120 120),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1920 u102 102),(R (R Z5851 u106 106) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),Z7567,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4400 u90 90),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1289,(R Z5310 u120 120),Z1289,Z1289⟩,⟨Z2155,(R Z6757 u82 82),Z2155,Z2155⟩,⟨Z3223,Z7750,Z3223,Z3223⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4904 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,Z5413,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7040 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3458⟩,⟨⟨Z723,(R Z5032 u76 76),Z723,Z723⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5675 u102 102),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u113 Z2731 113),(R Z7241 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3719⟩,⟨⟨Z1004,(R Z5164 u102 102),Z1004,Z1004⟩,⟨Z1938,Z6132,Z1938,Z1938⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R Z7623 u44 44) u108 108),(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1079 24),Z5202,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2030,Z6300,Z2030,Z2030⟩,⟨(R u116 Z3099 116),(R (R Z7662 u44 44) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4554 u102 102),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1309,Z5346,Z1309,Z1309⟩,⟨Z2329,(R (R Z6864 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u127 Z3255 127),(R (R Z7789 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4936 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1504 32),(R (R Z5544 u90 90) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2514 49),Z7116,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3564⟩,⟨⟨(R u15 Z765 15),Z5071,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1815,(R Z5792 u102 102),Z1815,Z1815⟩,⟨Z2788,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2788,Z2788⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4260 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5248,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2084,Z6504,Z2084,Z2084⟩,⟨(R u127 Z3162 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u72 Z397 72),(R Z4620 u102 102),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1390 u95 95),Z5380,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2356,Z6975,Z2356,Z2356⟩,⟨(R u127 Z3293 127),Z7822,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z671,(R (R Z4971 u76 76) u90 90),Z671,Z671⟩,⟨Z1546,(R Z5564 u90 90),Z1546,Z1546⟩,⟨(R u49 Z2547 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3617⟩,⟨⟨Z889,(R (R Z5106 u90 90) u102 102),Z889,Z889⟩,⟨Z1873,(R (R Z5814 u102 102) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2920 49),Z7381,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4302 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,(R Z5283 u102 102),Z1236,Z1236⟩,⟨(R Z2131 u106 106),(R (R Z6684 u44 44) u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3211,(R (R Z7725 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z449 65),Z4688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,(R Z5397 u106 106),Z1408,Z1408⟩,⟨Z2390,Z7015,Z2390,Z2390⟩,Z3417⟩,⟨⟨Z708,(R (R Z5014 u76 76) u106 106),Z708,Z708⟩,⟨Z1712,(R (R Z5618 u102 102) u106 106),Z1712,Z1712⟩,⟨(R u116 Z2682 116),(R Z7217 u82 82),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3668⟩,⟨⟨Z967,Z5149,Z967,Z967⟩,⟨Z1926,Z5865,Z1926,Z1926⟩,⟨Z2978,Z7577,Z2978,Z2978⟩,Z3885⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4412 u90 90) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1293,(R Z5328 u90 90),Z1293,Z1293⟩,⟨(R Z2212 u44 44),(R (R Z6788 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3227,Z7755,Z3227,Z3227⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4912 u76 76) u102 102),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1469 u31 31),(R (R Z5512 u90 90) u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2454,(R Z7044 u82 82),Z2454,Z2454⟩,Z3488⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1772,(R Z5689 u106 106),Z1772,Z1772⟩,⟨(R u113 Z2739 113),(R Z7249 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z5174 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1942,(R (R Z6152 u44 44) u108 108),Z1942,Z1942⟩,⟨(R u63 Z3037 63),Z7636,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4100 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26704 ok26704)
