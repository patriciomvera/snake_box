import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 1098993765584617552) (lf 57349)) (node (lf 2214830097) (lf 11274911784) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 945832893937762316) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 909804095509135372) (lf 16443662547) (lf 16443662547))) (node (node (lf 80396297311661228071944203) (lf 1597516) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3020251173) (lf 15033172014) (lf 3020251173) (lf 3020251173)) (node (lf 12544308438262509879364) (lf 6375997476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8255135803) (lf 7748461254658811691028) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 688204) (lf 31339638464533) (lf 31339638464533)) (node (lf 105181121517887267174711324) (lf 1098983324385181746) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3293443) (lf 6979813412) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 963853888913047576) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 8855401038958056620110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7986798663) (lf 115461539381318) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 9002920932959310135346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 8265123222106065813544) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 1004396185324437524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 828739301813977100) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 42333143932933) (lf 16912449571) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943849737030778894) (lf 117659824472116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761433) (lf 1004400584578973734) (lf 1761433) (lf 1761433)) (node (lf 16980599029) (lf 909808493958610964) (lf 16980599029) (lf 16980599029))) (node (node (lf 46732801187861) (lf 8855401004873196158992) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751380) (lf 16107044948) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843423) (lf 1098983324787834936) (lf 1843423) (lf 1843423)) (node (lf 3473689) (lf 990907372917112868) (lf 3473689) (lf 3473689))) (node (node (lf 33537051025429) (lf 85767544487964) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 8855446079352376918102) (lf 68723570810925) (lf 68723570810925)) (node (lf 13355992209000575352874) (lf 990902975072010314) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3260747) (lf 101162049634360) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 819747502366670982) (lf 117659287601196) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12396644407632502292496) (lf 81370236452884) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 945832893065330700) (lf 7986667575) (lf 7986667575))) (node (node (lf 774698310208405636) (lf 684626313834856464) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 32439284441139) (lf 1008905279020630068) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 860285396771553322) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 91264834125860) (lf 2105583) (lf 2105583))) (node (node (lf 1677910035) (lf 8264916047727113371672) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 138554572243056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 122610311200828) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 91264834388006) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 963856087936237596) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 115461539487826) (lf 614467) (lf 614467)) (node (lf 16980418733) (lf 134153237332048) (lf 16980418733) (lf 16980418733)) (node (lf 3277139) (lf 134148203774012) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10268844165) (lf 927848737165393964) (lf 10268844165) (lf 10268844165)) (node (lf 12416524455) (lf 9298140892434703007788) (lf 12416524455) (lf 12416524455)) (node (lf 133605361344659) (lf 122607492284452) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 747678906567671828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 98965710602256) (lf 13892706439) (lf 13892706439)) (node (lf 8929043885775664726162) (lf 131953610063926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398294557) (lf 105015306321970) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067553) (lf 97861903990820) (lf 8658067553) (lf 8658067553))) (node (node (lf 1261025489527685140) (lf 113259898847256) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107875993) (lf 1080981565829988428) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925283) (lf 122609640030276) (lf 1925283) (lf 1925283)) (node (lf 3227955) (lf 93465468174378) (lf 3227955) (lf 3227955))) (node (node (lf 1319067) (lf 11274666024) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 860288693293219852) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080995317913796814) (lf 1099000919389798492) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3244381) (lf 6979977284) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 548869) (lf 3457393) (lf 9003002015344788996178) (lf 548869)) (node (lf 6509830161) (lf 119858042454056) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921869) (lf 1004423672578670604) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846315731) (lf 76972793561100) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 688195) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898317) (lf 1008919572671741998) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834326425623) (lf 122609640030244) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 81368424349716) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 927820693310636048) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299813) (lf 16107044940) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103322218653) (lf 105015709040696) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293453) (lf 115454224400420) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 8043744270026546003992) (lf 6107389979) (lf 6107389979)) (node (lf 855786745484361882) (lf 8855446074954330406990) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135255904018598) (lf 122610311200838) (lf 135255904018598) (lf 135255904018598)) (node (lf 3260741) (lf 9002956961756329164850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 9298275998224501112872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130856783569038) (lf 828743701672427540) (lf 130856783569038) (lf 130856783569038)) (node (lf 139104664576181) (lf 828739304229896204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81000834017453136398098442) (lf 5637767203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154452497) (lf 136351522422836) (lf 3154452497) (lf 3154452497)) (node (lf 136354475983000) (lf 122606687060006) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249050845) (lf 81370840432660) (lf 17249050845) (lf 17249050845))) (node (node (lf 86321931657363) (lf 9150593946049359642640) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 123159664394326) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 14965833788) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 765703200144965670) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 102265050841116) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900734477227950124) (lf 9150666047623862812768) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925291) (lf 1098989372571549770) (lf 1925291) (lf 1925291)) (node (lf 3440975) (lf 9002920936257845018680) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 136350985551916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618231379) (lf 1004418175557320724) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 9002956940865608237068) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 7895909104260166680592) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 8265123228703135580212) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675210) (lf 105014769532970) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 93462515236900) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 963853888912736280) (lf 5838659603) (lf 5838659603)) (node (lf 31339772813337) (lf 981897974504865868) (lf 31339772813337) (lf 31339772813337)) (node (lf 106994141370981130044981282) (lf 134153237332028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 990883183661285414) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 7896134290838605381660) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565911115702338) (lf 860268902083624972) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 138554573144236) (lf 1004423677276291154) (lf 138554573144236) (lf 138554573144236)) (node (lf 3424597) (lf 990902974870536252) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384581) (lf 1597486) (lf 1384581) (lf 1384581)) (node (lf 90067113590792198824411146) (lf 98961684070446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1089990970752647314) (lf 14965768228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710125199416) (lf 765693304540315668) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5435957261) (lf 8855247882485865283600) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286643) (lf 8265123229802647207990) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555767885) (lf 105015306403890) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050873) (lf 101159096746020) (lf 17249050873) (lf 17249050873))) (node (node (lf 1261038684137005076) (lf 123155503644696) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 136901614280857) (lf 1080983764853276748) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876069) (lf 12818645060) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 990885382684540970) (lf 3391797) (lf 3391797))) (node (node (lf 1826977) (lf 810740297004122152) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 122604942229516) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161873) (lf 6789068428839538032652) (lf 7584161873) (lf 7584161873)) (node (lf 3408225) (lf 1098993765584617540) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 138549740404776) (lf 10805780625) (lf 10805780625)) (node (lf 51132727140421) (lf 1098983321835044876) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007157) (lf 747674509326467084) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 14631067738) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 100067638165556) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248573974) (lf 12818645028) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 990873288056471572) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 1116971880478769168) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593222676) (lf 117661569302606) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1135030266232520860) (lf 1004413779926663224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440913) (lf 5369282596) (lf 3440913) (lf 3440913))) (node (node (lf 14698127515) (lf 9298167903037351002136) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1135024762163740756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205487820840) (lf 134153237332038) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211591) (lf 101160438956088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 9297969755648862617644) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192783) (lf 122605479100436) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135043461982863588) (lf 76971183144972) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 95117487743115) (lf 1080987066810892384) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583670313) (lf 981883680853688372) (lf 7583670313) (lf 7583670313)) (node (lf 67626206978123) (lf 122606687141926) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 990873288862040084) (lf 1056887) (lf 1056887))) (node (node (lf 99516339626117) (lf 8043483061248158040088) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 111057050353724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408159) (lf 828753594928267302) (lf 3408159) (lf 3408159))) (node (node (lf 85837127537679366701088780) (lf 117658213859356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 105014501302310) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 115455096930384) (lf 16846250155) (lf 16846250155)) (node (lf 3178833) (lf 1098979471933440056) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 11274838056) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 963864884029259820) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 122605479460884) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 81367887282196) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723147) (lf 756683907336044560) (lf 5301723147) (lf 5301723147)) (node (lf 133603213615283) (lf 9298167918430513791028) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956382669815962) (lf 945860936517435434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 93463857414180) (lf 2023647) (lf 2023647))) (node (node (lf 12282175639) (lf 8043591147639215128600) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 1135020364117164108) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 14965850180) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 801734196187250730) (lf 3326251) (lf 3326251))) (node (node (lf 990878240020267148) (lf 1134992876326518812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 76972189581324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584211023) (lf 1098993770618060882) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 134148203872316) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384601) (lf 12215148598) (lf 1384601) (lf 1384601)) (node (lf 102815948431499) (lf 102259682132014) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995624981) (lf 12818366500) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114361) (lf 801722102901522452) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805715085) (lf 102264245534736) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834773) (lf 119859250413626) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555702301) (lf 97862910869554) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249018081) (lf 101162049536036) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805780629) (lf 927825091357147160) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628740248) (lf 1135030259721961548) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7852564549) (lf 134148203995204) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 8117396152626348228658) (lf 3506487) (lf 3506487))) (node (node (lf 1826971) (lf 8264952085320225423400) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 105012756267020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986913395) (lf 666609716033650700) (lf 7986913395) (lf 7986913395)) (node (lf 3514795) (lf 120952453726278) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 1134999473396219944) (lf 319523) (lf 319523)) (node (lf 12249052440094493409292) (lf 81370236092436) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727329300565) (lf 7748398199865981878284) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 42332338626565) (lf 16107462768) (lf 42332338626565) (lf 42332338626565)) (node (lf 3154468879) (lf 837768492375031860) (lf 3154468879) (lf 3154468879)) (node (lf 1843415) (lf 134148203995172) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227619388) (lf 990873288056537108) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 29139004497941) (lf 1080943082922999824) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 138552290541646) (lf 134702591025301) (lf 134702591025301)) (node (lf 794719) (lf 945860937456959544) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 115454224498724) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 94568469331996) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 8265123247394833252438) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196226605860028456) (lf 111057050402890) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342663) (lf 909828284765208632) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 102266124582956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750395921) (lf 122605479182356) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041812513980596) (lf 990868890010025996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95118293082253) (lf 6641512492847125954576) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155862459154472) (lf 8043708256622689763380) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 104575551798932480008470554) (lf 105014501376038) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 974943) (lf 828753594659684388) (lf 974943) (lf 974943))) (node (node (lf 810731505810817156) (lf 9297915701458217795608) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968418983) (lf 131956428636256) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304993) (lf 115455096930364) (lf 15101304993) (lf 15101304993)) (node (lf 3522847) (lf 91264834371622) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736230924) (lf 136349911810076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 12818571332) (lf 1564855) (lf 1564855)) (node (lf 16980467885) (lf 122610311200848) (lf 16980467885) (lf 16980467885)) (node (lf 3342673) (lf 111055641018428) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187975) (lf 878300894926897196) (lf 1187975) (lf 1187975)) (node (lf 3825541157) (lf 1135001672419475500) (lf 3825541157) (lf 3825541157)) (node (lf 102158438020456222074355730) (lf 105014500835364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393833) (lf 990873288056274964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956875) (lf 7600833256674315042832) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 12214501430) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 122606955855914) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 1098971775351734308) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 819738700702728216) (lf 14429642887) (lf 14429642887)) (node (lf 66524279021593) (lf 136347495596108) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 12818448452) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 93463052255274) (lf 3211569) (lf 3211569))) (node (node (lf 778273) (lf 9298167905236374257692) (lf 778273) (lf 778273)) (node (lf 12027664488512300269574) (lf 765688908842614796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 120953259155548) (lf 16175194343) (lf 16175194343)) (node (lf 3440987) (lf 111056043720772) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1812045835) (lf 12483584058) (lf 1812045835) (lf 1812045835)) (node (lf 1053936882281627786) (lf 13825065006) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 64327672045637) (lf 111057050353700) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615723) (lf 828743699323617300) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570207763) (lf 113259361976336) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412501) (lf 138550948364346) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718556701) (lf 990896933328093234) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 111055640952868) (lf 3187075) (lf 3187075))) (node (node (lf 12416393365) (lf 1134990677303197720) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 981897974504915022) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 122609103093830) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 990889780730888242) (lf 3506491) (lf 3506491))) (node (node (lf 1826959) (lf 102265856147496) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 909804096918732812) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 828739301008506892) (lf 8255332403) (lf 8255332403)) (node (lf 3309923) (lf 111057654382666) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 120953259130960) (lf 90117)) (node (lf 6509830173) (lf 113260972589096) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1004418175020449804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 76971182948364) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (node (lf 4094009387) (lf 16107044910) (lf 4094009387) (lf 4094009387)) (node (lf 12544308438262509879316) (lf 14965932068) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599027) (lf 8117396136133673811988) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 131951059927056) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864357) (lf 14362001484) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103322218715) (lf 1099000916571226162) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326211) (lf 134148203708452) (lf 3326211) (lf 3326211))) (node (node (lf 1946378259) (lf 981868287690965016) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 9150548944137946316878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 122609640030278) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 990889780731052082) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 8855446054063609479208) (lf 1466531) (lf 1466531)) (node (lf 130856783569098) (lf 860285395295158292) (lf 130856783569098) (lf 130856783569098)) (node (lf 112434676543674628493180980) (lf 7453313345080875483148) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 42334217805837) (lf 16912769148) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485289) (lf 119858847760436) (lf 3154485289) (lf 3154485289)) (node (lf 2040033) (lf 860288695038050342) (lf 2040033) (lf 2040033)) (node (lf 16980599005) (lf 7748542319452104507412) (lf 16980599005) (lf 16980599005))) (node (node (lf 83418980840614172431630340) (lf 8265123208911926280208) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134152768102548) (lf 16643981396) (lf 134152768102548) (lf 134152768102548)) (node (lf 1827035) (lf 1099000916973879352) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 1098993765584617508) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069845) (lf 98966515908636) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810909) (lf 8855446081551400173658) (lf 68723570810909) (lf 68723570810909)) (node (lf 1958123) (lf 1004423676739420234) (lf 1958123) (lf 1958123)) (node (lf 3391821) (lf 1098979471933341752) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 810737553325326360) (lf 1105927) (lf 1105927)) (node (lf 1035927981128999074) (lf 119858310889516) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12396716465226540220432) (lf 122605479264276) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130803) (lf 990868890010124300) (lf 16712130803) (lf 16712130803))) (node (node (lf 774704907479523466) (lf 6641530507245635469328) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 63225878470707) (lf 1135006070466052148) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 105014769451050) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105567) (lf 990883183660941348) (lf 2105567) (lf 2105567))) (node (node (lf 1677910023) (lf 9297933715856727310360) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 138555109113976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 12818645052) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 909818389563260966) (lf 3309861) (lf 3309861))) (node (node (lf 121506840682645) (lf 981870486714155036) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 14966128703) (lf 680003) (lf 680003)) (node (lf 138554573144292) (lf 134148203995216) (lf 138554573144292) (lf 138554573144292)) (node (lf 3293523) (lf 5369282620) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1187973) (lf 1135001675037114412) (lf 1187973) (lf 1187973)) (node (lf 12349415590) (lf 9298167914032467279916) (lf 12349415590) (lf 12349415590)) (node (lf 1089990970954113218) (lf 105015708942372) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515448) (lf 747678907372978196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 927820697673220230) (lf 810727102864588816) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929061900174174208146) (lf 136351656640566) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605901) (lf 122607492366386) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 990889780730806308) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428900450345598996) (lf 10201235480) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297257) (lf 1117010363385823308) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 120959097602116) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 1098971775351881770) (lf 3277107) (lf 3277107))) (node (node (lf 1319063) (lf 6715425583125804515368) (lf 1319063) (lf 1319063)) (node (lf 58829174317131) (lf 1004403881369075724) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 134153237332072) (lf 1974385) (lf 1974385)) (node (lf 3277149) (lf 134148203872324) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 1098993765584797778) (lf 90119)) (node (lf 10805813401) (lf 123156577386536) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688581) (lf 105012756545548) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315699) (lf 1098955282677268492) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 1597524) (lf 11476787339) (lf 11476787339)) (node (lf 4094009381) (lf 1117005965339246638) (lf 4094009381) (lf 4094009381)) (node (lf 65426780905495) (lf 120959097602084) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315739) (lf 909808493555843092) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 981863889644388368) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299797) (lf 16643981388) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553499295962) (lf 122607895085112) (lf 138553499295962) (lf 138553499295962)) (node (lf 3326221) (lf 120952453627940) (lf 3326221) (lf 3326221))) (node (node (lf 10537361555) (lf 9298122867041077215256) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998078634) (lf 981902372551442516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 12818645062) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 9003001997752602951730) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 11543101484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 53331750412365) (lf 1004403881905946644) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104933028069) (lf 76970377838604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 81000834017453136196747268) (lf 123156241842252) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583686697) (lf 138550545711156) (lf 7583686697) (lf 7583686697)) (node (lf 1794139) (lf 105014501081126) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 1098959680724140052) (lf 16980549853) (lf 16980549853))) (node (node (lf 99516339626131) (lf 9150666003643397701648) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 131955757547606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555735073) (lf 12818366524) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490077) (lf 8117333095634495160358) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569877) (lf 10469605404) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714816837451367415836) (lf 105012756471820) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040943819) (lf 1098989367538212938) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 945857082321141816) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 63227757764691) (lf 1004423673115541524) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880279) (lf 990868890815528972) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 6346436645261274316816) (lf 3154255887) (lf 3154255887)) (node (lf 100617462112403) (lf 8855419039062914973748) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191345281055680184474) (lf 122606955577386) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 93463052107812) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 98966247473176) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 1008919572671742028) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 134155384815676) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 91266445082662) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 963856087936303132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953868503918561476612) (lf 666609717040283660) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 138554170441900) (lf 115461539561554) (lf 138554170441900) (lf 138554170441900)) (node (lf 3359063) (lf 111057654333500) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342651537) (lf 12080930868) (lf 11342651537) (lf 11342651537)) (node (lf 90068884532267570048622626) (lf 837769590141796398) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206034056095482002) (lf 12818350116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 765693305882492948) (lf 16712130805) (lf 16712130805))) (node (node (lf 5436088337) (lf 9297969740255699828752) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579237) (lf 12482871354) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057749) (lf 122607492448306) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050865) (lf 101159633616932) (lf 17249050865) (lf 17249050865))) (node (node (lf 10268893333) (lf 131951596797976) (lf 10268893333) (lf 10268893333)) (node (lf 136901614182553) (lf 1135026961187029068) (lf 136901614182553) (lf 136901614182553)) (node (lf 7852597349) (lf 6980100164) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 93465468338218) (lf 3424565) (lf 3424565))) (node (node (lf 1269911) (lf 7600869298665473605672) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 105012756250636) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323209296) (lf 666609714691473420) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3440993) (lf 1098999263142838340) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3342709) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 927833887450169384) (lf 15100813457) (lf 15100813457)) (node (lf 44535388872717) (lf 1098955282677751820) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867093) (lf 747674510937079820) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 14631329882) (lf 13624500363) (lf 13624500363)) (node (lf 11611234445) (lf 819754093328646196) (lf 11611234445) (lf 11611234445)) (node (lf 16577650899) (lf 6980100132) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 1098959680723976212) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 8265069165716397735952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 123159127523406) (lf 101716973740181) (lf 101716973740181)) (node (lf 138553297944732) (lf 105015709139000) (lf 138553297944732) (lf 138553297944732)) (node (lf 3457297) (lf 111056043720740) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 92369446043676) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1008926169741606996) (lf 33539064504365) (lf 33539064504365)) (node (lf 13282160193960349040680) (lf 134148203995206) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227975) (lf 990893079265771576) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199943) (lf 100067101294636) (lf 30239724199943) (lf 30239724199943)) (node (lf 53331750412305) (lf 105013293121556) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298276040563618513076) (lf 76972793757708) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 95118293049483) (lf 5756068777307456864272) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583670289) (lf 1008905279020564532) (lf 7583670289) (lf 7583670289)) (node (lf 51133398212635) (lf 909832139229970470) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 9003001981259928535060) (lf 1056863) (lf 1056863))) (node (node (lf 6641530511650192507012) (lf 8264843990133075312664) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 131956025983066) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471084095471648) (lf 122609103093820) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440927) (lf 828753597881057318) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280084) (lf 119857237147676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 105014769737770) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 122609640030288) (lf 15772246187) (lf 15772246187)) (node (lf 3211601) (lf 9002956965054864048184) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (node (lf 3825541159) (lf 981879282807177260) (lf 3825541159) (lf 3825541159)) (node (lf 102157552558725185994768402) (lf 1098983322371915796) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 81368424153108) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239495) (lf 7600815242275805528080) (lf 3154239495) (lf 3154239495)) (node (lf 133602810945683) (lf 102266795671606) (lf 133602810945683) (lf 133602810945683)) (node (lf 1810525) (lf 990896932791222314) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 945849385739436068) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 8264952076524132401176) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 117653516222540) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876131) (lf 111063492804676) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 8117369126630537445418) (lf 3359023) (lf 3359023))) (node (node (lf 990879889489035404) (lf 9150548916650155622428) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687948871) (lf 122604942032908) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960527) (lf 1098993765584724050) (lf 7449960527) (lf 7449960527)) (node (lf 3539287) (lf 1098993765584617532) (lf 3539287) (lf 3539287)))) (node (node (node (lf 756688309946728580) (lf 12214362166) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 129205167038635) (lf 927843783054671918) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158341) (lf 6375915556) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018041) (lf 7748434233061047418900) (lf 17249018041) (lf 17249018041))) (node (node (lf 87970662170764) (lf 7896044212248988041232) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325524299827) (lf 123157785346106) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057693) (lf 122607492530226) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 1098979471933243428) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805780629) (lf 83568521478168) (lf 10805780629) (lf 10805780629)) (node (lf 9150418326558640242840) (lf 1117024657037197388) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 7852564517) (lf 134155384815684) (lf 7852564517) (lf 7852564517)) (node (lf 3522871) (lf 828760194950823986) (lf 3522871) (lf 3522871))) (node (node (lf 1237135) (lf 9297969753449839362088) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 76972189859852) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679251) (lf 9002677717688710758412) (lf 7852679251) (lf 7852679251)) (node (lf 3539297) (lf 134148203872326) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 8265069178910537269288) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 122605478903828) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 9002776796880513089548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24740957921293) (lf 16107724912) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468971) (lf 12080218164) (lf 7449468971) (lf 7449468971)) (node (lf 16711950551) (lf 134155384815652) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672658288700) (lf 81370840334356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190542357) (lf 1134986279256752144) (lf 46731190542357) (lf 46731190542357)) (node (lf 101167217918100) (lf 14362001492) (lf 101167217918100) (lf 101167217918100)) (node (lf 778331) (lf 1004418177973239864) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 120952453726244) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 774704903452196892) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 8855419057754612645974) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 122609103142986) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 101160439021624) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 11543347244) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843418129) (lf 909808494965243924) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135043461982748852) (lf 76971183226892) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 95118293049477) (lf 6862873421732043227152) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124825265393434640) (lf 8265069185507607035956) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 104576584825608357357961242) (lf 122606687420454) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 91263491948580) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 810733704834072708) (lf 94568200896536) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564941984) (lf 122609640030268) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178789) (lf 945847186716393510) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 138548935098396) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 122609103093823) (lf 1597507) (lf 1597507)) (node (lf 16980517093) (lf 12818645072) (lf 16980517093) (lf 16980517093)) (node (lf 3162451) (lf 5369266236) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11342651527) (lf 11544059948) (lf 11342651527) (lf 11342651527)) (node (lf 7046766629) (lf 8043708252224643252268) (lf 7046766629) (lf 7046766629)) (node (lf 133605361377491) (lf 122606686879780) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393785) (lf 81370840072212) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731956871) (lf 8264916043329066860560) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 117659958689846) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555816989) (lf 1098983323848310826) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 828760191729549348) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 102264782405656) (lf 14429905047) (lf 14429905047)) (node (lf 101717107974313) (lf 138546787287116) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892515) (lf 6375997508) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 93463186473002) (lf 3244337) (lf 3244337))) (node (node (lf 221207) (lf 94569274638376) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 860285394758287372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 122610311299164) (lf 16175194319) (lf 16175194319)) (node (lf 3473755) (lf 990902974870536260) (lf 3473755) (lf 3473755)))) (node (node (node (lf 5033271307) (lf 12482797626) (lf 5033271307) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 688174) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995510293) (lf 122609103093796) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 828743699860488212) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 9664364560) (lf 5570224147) (lf 5570224147)) (node (lf 33538930286629) (lf 1008908577555513402) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718491165) (lf 1004423675128807474) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 5369200676) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 927825091759816728) (lf 1319065) (lf 1319065)) (node (lf 33539064487979) (lf 1008919572671791182) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986815079) (lf 12818448454) (lf 7986815079) (lf 7986815079)) (node (lf 3522875) (lf 1098976173398392882) (lf 3522875) (lf 3522875))) (node (node (lf 8191210140627507527822) (lf 837761894768394280) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 1004413776973873164) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 76969840771084) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 1098989367538090058) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 1098999263142838352) (lf 155653)) (node (lf 2214797329) (lf 11274977320) (lf 2214797329) (lf 2214797329)) (node (lf 44535388921925) (lf 990896930777956364) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880275) (lf 945832893064970252) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 13826023502) (lf 10403029131) (lf 10403029131)) (node (lf 3020251149) (lf 16643981358) (lf 3020251149) (lf 3020251149)) (node (lf 1761367) (lf 115461539381284) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 828743702276407316) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 136349106503696) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 14630469708) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709890977949) (lf 105015708975160) (lf 123709890977949) (lf 123709890977949)) (node (lf 3457291) (lf 111055641018404) (lf 3457291) (lf 3457291))) (node (node (lf 3959660571) (lf 1008889885857841176) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 9298122896727891165262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 120959097602118) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 97863514849330) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 9150593959243499175976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122059683872910) (lf 1004400583371014164) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104933028083) (lf 828739302619283468) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000833945388945089052676) (lf 16912449603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154485265) (lf 123157382692916) (lf 3154485265) (lf 3154485265)) (node (lf 1843353) (lf 1004403883113906214) (lf 1843353) (lf 1843353)) (node (lf 17249050869) (lf 945837291111841812) (lf 17249050869) (lf 17249050869))) (node (node (lf 83418980840616371454885892) (lf 8855419019271705673744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 16912449620) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 12818350140) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 1098999263142838308) (lf 3375389) (lf 3375389))) (node (node (lf 33537319477269) (lf 810733699934355484) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570745373) (lf 9150593986731289870426) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056427) (lf 111057654505546) (lf 2056427) (lf 2056427)) (node (lf 3359055) (lf 990893079265853496) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (node (lf 1035920284480454790) (lf 123156845821996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396716473473078771728) (lf 945860935041040404) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130791) (lf 76972793921548) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 85771570872336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 92487031301390908245950482) (lf 8043744285419708792884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 105014769516586) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 91266444738596) (lf 2105535) (lf 2105535))) (node (node (lf 3691192343) (lf 837753097467314200) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 113255335444556) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 6980100156) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 8117477210822571278374) (lf 3326245) (lf 3326245))) (node (node (lf 121506840682637) (lf 1008892084881031196) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 12818645087) (lf 1663171) (lf 1663171)) (node (lf 1135039063198040236) (lf 134155384815696) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3342675) (lf 6979895356) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11342651525) (lf 1135014320024813612) (lf 11342651525) (lf 11342651525)) (node (lf 1400875) (lf 837768490630152238) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 122607894986788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872496543863466164280) (lf 7748380189865518874644) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187857) (lf 810727103401459728) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 138550679928886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398229021) (lf 105015306387506) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034785) (lf 97863514603556) (lf 8658034785) (lf 8658034785))) (node (node (lf 1261038683667218452) (lf 117657945423896) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 101716973658265) (lf 1135024762163740748) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990819) (lf 120952655151172) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 909820588586516522) (lf 3309875) (lf 3309875))) (node (node (lf 1319055) (lf 6862999535715749363752) (lf 1319055) (lf 1319055)) (node (lf 58829979623499) (lf 105012756185100) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211049) (lf 134148204068959) (lf 7584211049) (lf 7584211049)) (node (lf 3318163) (lf 990907372917112900) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (node (lf 10805813393) (lf 131952670539816) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 76972794044428) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 747674507984289804) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 138546787287086) (lf 3020201997) (lf 3020201997)) (node (lf 12618104422856248672326) (lf 120952655151140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315707) (lf 81369229656084) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 1008885487811264528) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 16912449612) (lf 64324987297813) (lf 64324987297813)) (node (lf 123160135155868) (lf 105015709057080) (lf 123160135155868) (lf 123160135155868)) (node (lf 3375377) (lf 6979878948) (lf 3375377) (lf 3375377))) (node (node (lf 10537361547) (lf 8265123213309972791320) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078618) (lf 1008923970718318676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642281) (lf 6980100166) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 1098976173398753330) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 98967589650476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 62127843434573) (lf 105013293056020) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028021) (lf 76970512056332) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81000834017453136398098436) (lf 123151745450019) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7583686673) (lf 98961684267060) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278219) (lf 122606687125542) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 8117513229723985657876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 136353804124246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695248) (lf 14965850172) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3522845) (lf 801731997163995174) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569869) (lf 113260167282716) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900734476825231388) (lf 122605479125012) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 990893079265935416) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 11274616867) (lf 1171591) (lf 1171591)) (node (lf 2751782949) (lf 927836086473424940) (lf 2751782949) (lf 2751782949)) (node (lf 63228026216531) (lf 105013293416468) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 801722100888141844) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 6715371526736136437776) (lf 5301739535) (lf 5301739535)) (node (lf 133602945179827) (lf 9298140896832749518900) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675162) (lf 909820589593149482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 93463186325540) (lf 2056383) (lf 2056383))) (node (node (lf 10268893331) (lf 810731500911099928) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 1080977167783411788) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 12818366532) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 1098969576328790054) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084564) (lf 981870486714220572) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 1004384090159480844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 138554573095084) (lf 115455701016658) (lf 138554573095084) (lf 138554573095084)) (node (lf 3408215) (lf 120952453726268) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253521) (lf 13087703092) (lf 1253521) (lf 1253521)) (node (lf 90068884478223274941366282) (lf 12214255662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 6375899172) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 801722101559345172) (lf 16712130745) (lf 16712130745))) (node (node (lf 10035389081661512728588) (lf 100065222246416) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864371) (lf 113262180548666) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555767837) (lf 909824987639660594) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050849) (lf 101160438923300) (lf 17249050849) (lf 17249050849))) (node (node (lf 1253527) (lf 136349643374616) (lf 1253527) (lf 1253527)) (node (lf 833265998702641304) (lf 1080987063388209228) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7047258181) (lf 14966128708) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 828760191998033970) (lf 3359031) (lf 3359031))) (node (node (lf 1269903) (lf 810740297540993064) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385855918146) (lf 76972189843468) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17181843694) (lf 666609715228344332) (lf 17181843694) (lf 17181843694)) (node (lf 3473761) (lf 134148204068932) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 1008894837687255184) (lf 1008898681950797864) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 51132727140365) (lf 1099000914021089292) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727597867061) (lf 765688906493804556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611226252) (lf 102266661453876) (lf 11611226252) (lf 11611226252)) (node (lf 14430134423) (lf 14966128676) (lf 14430134423) (lf 14430134423)) (node (lf 68727329235005) (lf 81369229721620) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 8855364976076177129488) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 131955220676686) (lf 134702591025331) (lf 134702591025331)) (node (lf 138553499295900) (lf 101161445752888) (lf 138553499295900) (lf 138553499295900)) (node (lf 3277077) (lf 990902974870536228) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 8264898035527627112476) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 1117012562409111636) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282196222757368004648) (lf 134155384815686) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260743) (lf 101162049568824) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 819749695282135084) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843434513) (lf 122605479165972) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863540) (lf 909804095509397516) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86321394720901) (lf 6198790635077291409424) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583637521) (lf 1080962874132234292) (lf 7583637521) (lf 7583637521)) (node (lf 67626072694859) (lf 945860936248999974) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 1098959680724336660) (lf 1007735) (lf 1007735))) (node (node (lf 702645114753925252) (lf 9297861658262689251352) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107859607) (lf 136354072559706) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450596896) (lf 6375997500) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3473695) (lf 1098969576328626214) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736280076) (lf 123155772080156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 105015306608690) (lf 516143) (lf 516143)) (node (lf 16980517099) (lf 120959097602128) (lf 16980517099) (lf 16980517099)) (node (lf 3244369) (lf 990893080071340088) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 94568939110444) (lf 11208417415) (lf 11208417415)) (node (lf 7046766631) (lf 1008900880974053420) (lf 7046766631) (lf 7046766631)) (node (lf 102158438002440724053245970) (lf 1098959680724262932) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 81369229459476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 94567664025616) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 12214435894) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817045) (lf 990885382885965866) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 990885382684229668) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 9297969744653746339864) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 119852807913548) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925351) (lf 111057050353732) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 828755793951522858) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 8265123215508996046876) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 860278797688422412) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 1099000918718709842) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 1098999263142838332) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 13087719478) (lf 1138699) (lf 1138699)) (node (lf 837764100167843978) (lf 102260219002926) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 46734814781461) (lf 14965850148) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 801722104512135188) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 8855274904083629555728) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 131953878499386) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718556749) (lf 945860937054306354) (lf 68725718556749) (lf 68725718556749)) (node (lf 1157563659344281824) (lf 4563894308) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12416393365) (lf 981868287690899480) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424628641944) (lf 1135043453861691468) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6778560549) (lf 111063492804678) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 9002839868166017318962) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 100066832859176) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 122604942311436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 747674506507878412) (lf 7852679219) (lf 7852679219)) (node (lf 3162467) (lf 945866977925791818) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 8855364989270316662824) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 860278798225293332) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676557187077582389332) (lf 9002812825677532119052) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42333143965709) (lf 16644333688) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154436111) (lf 113261777895476) (lf 3154436111) (lf 3154436111)) (node (lf 15101255833) (lf 860280998456541222) (lf 15101255833) (lf 15101255833)) (node (lf 14020102025499227422780) (lf 1098959680724041748) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 46730922074117) (lf 8043744265628499492880) (lf 46730922074117) (lf 46730922074117)) (node (lf 134152768102578) (lf 14630469716) (lf 134152768102578) (lf 134152768102578)) (node (lf 778327) (lf 105015709335608) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 6979977252) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 837755296490569756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 9150566962934502342742) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449960523) (lf 945866978798223434) (lf 7449960523) (lf 7449960523)) (node (lf 3195211) (lf 945857082321043512) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155205) (lf 10939924496) (lf 1155205) (lf 1155205)) (node (lf 127005875314855) (lf 113261241024556) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192721) (lf 1004413777510744084) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 909804095912099852) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 83572547584016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369155862324903952) (lf 8855364995867386429492) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 104576584825608357357895706) (lf 1098983323579875366) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 91264028819492) (lf 2105595) (lf 2105595))) (node (node (lf 810733705035423876) (lf 774702703892070424) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653869361651925158) (lf 138553498501216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 120959097602108) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 91266444984358) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230805) (lf 927827290380402716) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 111063492976714) (lf 565315) (lf 565315)) (node (lf 16175112365) (lf 6980100176) (lf 16175112365) (lf 16175112365)) (node (lf 3195219) (lf 115454224400444) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1253511) (lf 13087637548) (lf 1253511) (lf 1253511)) (node (lf 57728185999397) (lf 1116987273641623596) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 105014769303588) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295481) (lf 1098959680723779604) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892722831) (lf 9664053264) (lf 13892722831) (lf 13892722831)) (node (lf 6863008549520194945170) (lf 119858981978166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398294605) (lf 860288695843356722) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067577) (lf 97860561813540) (lf 8658067577) (lf 8658067577))) (node (node (lf 7896026202252887867526) (lf 837753099212242968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 981902372551442508) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 14965932100) (lf 1990891) (lf 1990891)) (node (lf 3326257) (lf 909820588183748650) (lf 3326257) (lf 3326257))) (node (node (lf 778263) (lf 810740295393460264) (lf 778263) (lf 778263)) (node (lf 12027736550504384708614) (lf 801717705861644300) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 1098999268176199772) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 115454224498756) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2885804043) (lf 13087752250) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578863022218) (lf 14362001454) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045589) (lf 5369225252) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 7453313349478921994260) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570256915) (lf 117657408552976) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286613) (lf 8855419042361449857082) (lf 33538930286613) (lf 33538930286613)) (node (lf 105181121531399715726983244) (lf 105015306682418) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3260675) (lf 115454224334884) (lf 3260675) (lf 3260675))) (node (node (lf 12416458905) (lf 8043708241229526974488) (lf 12416458905) (lf 12416458905)) (node (lf 33539064487963) (lf 8043744299713359953998) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047274567) (lf 6375997510) (lf 7047274567) (lf 7047274567)) (node (lf 3277117) (lf 97861904138290) (lf 3277117) (lf 3277117))) (node (node (lf 1318945) (lf 8264979106917989695528) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 76972189941772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 76970377641996) (lf 16577896691) (lf 16577896691)) (node (lf 3178857) (lf 9002956974950468698186) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 134148204068944) (lf 286725)) (node (lf 6509830169) (lf 117659019165736) (lf 6509830169) (lf 6509830169)) (node (lf 51132727140427) (lf 990868890211549196) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577880243) (lf 990868890009763852) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 1335380) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 16912449582) (lf 33538124898341) (lf 33538124898341)) (node (lf 65426781003847) (lf 115455096930340) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 9002839851673342902292) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 138548129792016) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 15033172044) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103053766813) (lf 122607895019576) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 5369266212) (lf 3260685) (lf 3260685))) (node (node (lf 6107144219) (lf 1134990677303263256) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 8265123242996786741326) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 120952655151174) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 1098976173398556722) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 9298167911833444024360) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1071978770998050958) (lf 828743699524943892) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320629) (lf 8117396131735627300876) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 81000834017446539126980612) (lf 16913031292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583686701) (lf 131953475846196) (lf 7583686701) (lf 7583686701)) (node (lf 2039961) (lf 105014501015590) (lf 2039961) (lf 2039961)) (node (lf 141304224719069) (lf 990873288056635412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840616371656237060) (lf 8855446040869469945872) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772796967) (lf 119861129461846) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 6375899196) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 134148204068900) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 100066027552796) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658617006051033448476) (lf 9298167939321234718810) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1925323) (lf 122609103339594) (lf 1925323) (lf 1925323)) (node (lf 3408207) (lf 909828285167910968) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 131952938975276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 945837291984273428) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1098955282677628940) (lf 16712130775) (lf 16712130775))) (node (node (lf 774704907479523460) (lf 702640712344371216) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 92487031319405306755432466) (lf 8855401024664405458996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 93464864260138) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 828755793682972708) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 10200924184) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813353) (lf 963883575726948428) (lf 31339772813353) (lf 31339772813353)) (node (lf 876579) (lf 14966128700) (lf 876579) (lf 876579)) (node (lf 3162407) (lf 909818391173873702) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 1134992876326453276) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 134153237332063) (lf 1728707) (lf 1728707)) (node (lf 131957100675244) (lf 990907379560972370) (lf 131957100675244) (lf 131957100675244)) (node (lf 3391829) (lf 111056043720764) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1253509) (lf 1335342) (lf 1253509) (lf 1253509)) (node (lf 32438747504683) (lf 12080021550) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089988771729391762) (lf 12818284580) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259417144) (lf 9002758786880050085908) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140973581) (lf 8264952072126085890064) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1008906378532192310) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 122607492431922) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 1098976173398310948) (lf 8657969249) (lf 8657969249))) (node (node (lf 1261038684137005078) (lf 119856968712216) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 136901614280873) (lf 1008926169741606988) (lf 136901614280873) (lf 136901614280873)) (node (lf 8929278100447367282850) (lf 122610311200836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326259) (lf 945849385739747370) (lf 3326259) (lf 3326259))) (node (node (lf 1564833) (lf 98967321215016) (lf 1564833) (lf 1564833)) (node (lf 58829040082955) (lf 76972189777932) (lf 58829040082955) (lf 58829040082955)) (node (lf 8657969257) (lf 134155384815720) (lf 8657969257) (lf 8657969257)) (node (lf 3375457) (lf 115455700910148) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 136350717116456) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688525) (lf 122604942589964) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224480056519836713138) (lf 747674508521160716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 14362894422) (lf 11476885643) (lf 11476885643)) (node (lf 4094009357) (lf 1008926169741606958) (lf 4094009357) (lf 4094009357)) (node (lf 12618104422856248672278) (lf 122610311200804) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 945837291111677972) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 1080943082922934288) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 13825114190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1135030266232520860) (lf 122607895101496) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3408145) (lf 134148203773988) (lf 3408145) (lf 3408145))) (node (node (lf 12550643867) (lf 9298140881439586730008) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998013082) (lf 1080981565829988436) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282196226605860044900) (lf 14966128710) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162439) (lf 101159767867448) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 810742496564248620) (lf 1368103) (lf 1368103)) (node (lf 44535523155985) (lf 81370236289044) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641205941) (lf 909804095509331980) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 86321394720907) (lf 123156241842260) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020234769) (lf 963869282075770932) (lf 3020234769) (lf 3020234769)) (node (lf 51133398278171) (lf 105014501097510) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056891) (lf 9002956945263654748180) (lf 1056891) (lf 1056891))) (node (node (lf 99516339658901) (lf 702645109854011416) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738600452128) (lf 111063492804668) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359007) (lf 8117369124431514189862) (lf 3359007) (lf 3359007))) (node (node (lf 85835946946058649289785356) (lf 10469670940) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 14965792804) (lf 1564735) (lf 1564735)) (node (lf 16846250187) (lf 115461539381328) (lf 16846250187) (lf 16846250187)) (node (lf 3539279) (lf 101162049732664) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1237127) (lf 11275624488) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 94563637755948) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618214931) (lf 81370840555540) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 828743699055018004) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 92368640737296) (lf 3154239499) (lf 3154239499)) (node (lf 102816485367955) (lf 8855446060660679245876) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029609626) (lf 93464864358442) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 909820588183601188) (lf 2023663) (lf 2023663))) (node (node (lf 10268893319) (lf 810731501447970840) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136297) (lf 1117005965339246668) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 6375915588) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 9002956955159259398182) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489084556) (lf 1008892084881096732) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565910645915652) (lf 105012755988492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 122609640210514) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 6979977276) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384593) (lf 12214255651) (lf 1384593) (lf 1384593)) (node (lf 90068884532266470469812234) (lf 12482723886) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045651) (lf 14965833764) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018101) (lf 801722102096216084) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956877) (lf 7896026197850478526480) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834789) (lf 12482936890) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057741) (lf 1004413779524010034) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249018097) (lf 990893079265738788) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416393367) (lf 138548666662936) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424628740264) (lf 1117015860944044108) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7047258149) (lf 134153237332036) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 828760193340211250) (lf 3424567) (lf 3424567))) (node (node (lf 1564827) (lf 8043591156435308150824) (lf 1564827) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 122604942295052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 7453151215494289850380) (lf 1990771) (lf 1990771)) (node (lf 3490145) (lf 111056043720774) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 1080956277062467624) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 105013292859412) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528305913909) (lf 765688907030675468) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 837768491838160948) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 134153237332004) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227619420) (lf 945837291111743508) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944596496389) (lf 963849490866536464) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 136353267253326) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826911) (lf 122607895183416) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 111057654333476) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 6641602571436743295004) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1135026961187029076) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196226605860044840) (lf 111063492853834) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293511) (lf 1098979471933276216) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 9297978762848117375020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192781) (lf 105013293137940) (lf 62128917192781) (lf 62128917192781)) (node (lf 1117027414004498612) (lf 76971183210508) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 95117487743109) (lf 6346364587667236257808) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369119578441187344) (lf 1135006070465986612) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 50033349713947) (lf 1004418176765280294) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007711) (lf 765703198936973348) (lf 1007711) (lf 1007711))) (node (node (lf 810733705035423890) (lf 92369177608216) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 100617327796375) (lf 138553095848026) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248821469) (lf 115461539381308) (lf 17248821469) (lf 17248821469)) (node (lf 3490079) (lf 909818389160558630) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663780156267462668) (lf 131951865233436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 12818571324) (lf 1564859) (lf 1564859)) (node (lf 16175161517) (lf 120952655151184) (lf 16175161517) (lf 16175161517)) (node (lf 3293521) (lf 9003002001051137835064) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10268844167) (lf 810742501865848876) (lf 10268844167) (lf 10268844167)) (node (lf 57728185999399) (lf 1116987273641558060) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 1099000914557960212) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 945837291111481364) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 774698305845559312) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 113261912113206) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817037) (lf 105014769811498) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958079) (lf 93465468026916) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 100065759117336) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119897) (lf 123151745450060) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 122609103093828) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 8117396148228301717546) (lf 3178801) (lf 3178801))) (node (node (lf 270359) (lf 9298140883638609985564) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 860280996711710732) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194347) (lf 120959097700444) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 5369282628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 12482723875) (lf 1006739467) (lf 1006739467)) (node (lf 1053944578930204834) (lf 622638) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 64327135158293) (lf 111063492804644) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 9002812830075578630164) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 9664299024) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 136351925076026) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995575837) (lf 1004418177570586674) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162371) (lf 4698112036) (lf 3162371) (lf 3162371))) (node (node (lf 1253525) (lf 1008889885857775640) (lf 1253525) (lf 1253525)) (node (lf 1116994424494424216) (lf 963883575726997582) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 2007269) (lf 111057050353734) (lf 2007269) (lf 2007269)) (node (lf 3391803) (lf 97861904072754) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 8264961092519480180776) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 909832137485139980) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332435) (lf 765688905285795852) (lf 8255332435) (lf 8255332435)) (node (lf 3260771) (lf 990902974870585418) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 1134999473396285480) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 860280997248581652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389300) (lf 828739301277106188) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 42334217707533) (lf 16644595832) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 12080283700) (lf 7449468967) (lf 7449468967)) (node (lf 2040023) (lf 860285396503117862) (lf 2040023) (lf 2040023)) (node (lf 14020102025498824769596) (lf 1098959680724058132) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 46732801155093) (lf 8265105194513416765456) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 15033172052) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778319) (lf 122607895380024) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 134148203872292) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 10469359644) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 9298140915524447191126) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181262891) (lf 1004418179181199434) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 990893079265837112) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1220741) (lf 13087408144) (lf 1220741) (lf 1220741)) (node (lf 127005875298439) (lf 11543412780) (lf 127005875298439) (lf 127005875298439)) (node (lf 12396716473473078771788) (lf 105013293219860) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147447) (lf 8117477196528920117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 684626313297985552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 981883680853753908) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 1099000915765919782) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105591) (lf 909818389160312868) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 8043555118842196099096) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 120952655151164) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 1098969576328691750) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230797) (lf 85767544733724) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 122609640030271) (lf 581699) (lf 581699)) (node (lf 16980517037) (lf 14966128720) (lf 16980517037) (lf 16980517037)) (node (lf 3227987) (lf 120952453627964) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1384583) (lf 927836092177694764) (lf 1384583) (lf 1384583)) (node (lf 7046897705) (lf 1135001672419541036) (lf 7046897705) (lf 7046897705)) (node (lf 133605092909203) (lf 105015306240036) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926621122665) (lf 747678906030800916) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 6862999522521609830416) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 123157516910646) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718605909) (lf 1004403883919212594) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 97861098684452) (lf 8658067569) (lf 8658067569))) (node (node (lf 1253401) (lf 10201169944) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 1008923970718318668) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 115461539381316) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 93463857561642) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572614215221262) (lf 837761893560336424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 1004400582834143244) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 1098999263142862940) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 120952453726276) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5033517067) (lf 1335372) (lf 5033517067) (lf 5033517067)) (node (lf 1417261) (lf 14630469678) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 12818448420) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255266907) (lf 828743700665794580) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570453523) (lf 119856431841296) (lf 5570453523) (lf 5570453523)) (node (lf 64325524332597) (lf 13825065036) (lf 64325524332597) (lf 64325524332597)) (node (lf 105180088500219139439820828) (lf 122607492726834) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3285391) (lf 120952453562404) (lf 3285391) (lf 3285391))) (node (node (lf 1515673) (lf 9298086838244058185752) (lf 1515673) (lf 1515673)) (node (lf 33539064422427) (lf 8265105228598277226574) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274535) (lf 14965932102) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1098976173398458418) (lf 3350935) (lf 3350935))) (node (node (lf 2214830105) (lf 8855274917277769089064) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 945860934504169484) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 76970511859724) (lf 16846332147) (lf 16846332147)) (node (lf 3211625) (lf 990907372917112912) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p29466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168640285a08a931fdc2a447398fea152239bc7fb0a911cd63fc854883bf1cdc0ef47338e6a077a397c73903bd1c1639981de8e071cbc0ef40818e0a0202008c70300211c0638080108dfb1bf400846f78dee0042393c2030a3214cc3f488290e4e06140d988270cfa1a6c3f388310eea0be41c1c3b107050e161d88384897f146c25f44bb8a3612ea246c51d0919123e28e848e8923147424844218a3e10821f7c3c107dd0fce1e083f287db0f041f644578786115a857c5190a6114b628c852c8a5f14642974f0b876e3c2a09ec5230279422e110908a9e430edc7905087878e421a834c59f20d10ff61e283fca0c318348305053878a414a81cc3bd207140de1119036a0a30ec48285057878a415a822c3bf2089408e283902284eb088413a4279844209e213bc22104ed132629184c888070f1420143fb878a0fea31dc2230c75109629384248847149c21144298a4e10a219ec3b906790d061dc834086870ee41a14463878e118a1c8c3b707210e2e1db838a87130edc1c44247843e091a121c21f0485092610f824884f7088413d42dd84460b72170c22305c111ae1e3846a88cb0f1c2324241843e090224bc525092d0cee1dc833a867f0ee419f42e584460b9216fc22305bd0b8e11182e284fb088413e43ff878a0ffa200c3c5080111a61e3846889a3148c26844cd8a461332265c5230995133e29184cea0330f1480c453b8a4214ea83fc3c720fd4136111904ca0770ee481d50ad82c642ae3f5871f903a1c7a261c4c303f51cc639881dea15300e41e750a7824a40441e747d18fe21f423b7c81d0edd429631090a3879e1e2c4084f3f81ee423a730ce611e7d3cee38b88108b6b16d42dd8566879f0ef41e74909886e2422732c6870a0e1ab2233c3c708cd39867308e6508fe3cea730c47708e639827f2c4771fc93f9e23f84771fcd42860cc909f81b207ea3f9c6e509da425410187f303661cb63c0872ca13b0624340844909753c2e344838a9cb339647848e5308e23c2a29ac5190a69426e2ec85d70acd42661dc81510675425e3f5881b903a206a84ac519040613b42985093a12624dc1a889f4a1270d641a78956a12328145038449141140265908b2b08922cca7f5ceb31fd611d4804508f877a00e40919011079d119e3068466a11342244b64f4f831a02cc0e44f3f9cce3d3c23a8f3ea11b315c6ea84751ae53f4e7498fd308ea3f02233c11108cd12e60c384490971422e1e285b30acd0e361db838c8ea31dfc3a85089941e0d345715087820e11a2842c01f00e5420e2928521095142060cb838ea0ff148c29284628b0f161c2c286d8858b0874162507d920a2cfc1568a84a0f70f1c08384669e431a241c64e599e42395c2368e589e4311ec23a8f20a09f1bac8275079878e119a83bd0670b46159a1c7c3b7071d41d61db8689071d41ce0c781cea0e31b7430a869aa0df083405c80f2a0db15b42ca43cb877a0f2a7edc415082610247ed501fa03e41b45488351155141b680f894aa0d70edc2ff8603071541a610d807f04dd1e2e3f2878a8e2f1f9438b50118f1a1c663bf8718884f148406e842680a702e4059901100a600b2833c0c70dd21b62136c07f04d91d7e410875ea0cb0aac46e50638ace18942e15061822211aa195c3b30655417e016814f05b20cfa1fec08907f9242621e843112111d4e4188752a0bb146429981b120b71fa482cc8290e4d031e34286830acd030e0618015018d091610f8244a0af02241ff5055830e12f2829c08908011fbe3f887eea0a31a040c48382a09f175c36c504d8c1a044417041d38bfa159c322863683a307440f081d2a0970be423f80f7024941261a68ad4a08f15bc11550458b06012c1ee50438f9620c438d50418df21e0a81fc25b050208a281ec21706120a1c116503b8ca6056c19f479b8f3620843c1417182e205ae0b581faa07315c401c847f07a140de305869105c540d623b80f9024940ce2b9830d045940c610181df0a621cbc41887e6a05f04943a08715900e1c52816c4bd03be1f5c4148730a0571c8c3f8881ea05316a42b3802704f504f634384cc826f04f400b8136817b021c05e50278d5a170a812c3c50b66024c1ff501d820604040fd50118376070405981fb0202087c05f802d0376070480847ff84460c5c80e47c18a4e109a3cbc7e50f2d1e3e410879a8df31be43c74007800e00042bf82368e9b20843a646ff8dfe1f02004c00900021e462be83da8df71bec3ff47638dfe1d8a3b0c6fb0f211d1e41087468e9f1d8440a874e8e271fb42e6c80b0e2505660aa8159005917262e6854d0b91053e0ab8153005905360a7814d0059408e3438191099918ee189810505c118d631d854f0c6940868108ae3068e283a810c34b06aa27d280fd01f06ae0d2c4ab501f95c60d244b6501d820a180c170501b83c607ac0e75019831a064420050178ad6198430e5015843e00842ac82489edb07940f681ce8453085c1144edb843e155c16b824885db3b6c1768f6c9eef40547bb82e905f63b827bbcf7705d63bea176c2ed1e060bac7bd4edb9db60bfc17482fb1dcd0bb617683031db93dd644d883f055a21a27b6cf6d1db73dd417983091db53dd677982ef1ee93db67748f6d05ee3e5a80acf6f1dda0bbc7c8501380a6404602a81faa01f010409d500d8aca158c02f80690059) (q (ReplayFast.packedGroup 6 0x279a8d1c6c507721b4c8d18674a33f467c64f83b92349469e8cf8c9f077231648d2c2eb05ee328c8d08cbca34705e41b651a18ce20dba8cfc3b707720b7c89b8603183a32f41868c58a33b0ee48cdc051048146661d8867d0fe9465e01d83c921d74344114445f88be125a305c60b21d5465654d88e108722a928c9c67d0d39464673f8fb1061a3bb28c7c0370449463604e82010369462e3799189842614ea8c3c5a90b8543be06b90eea0bb136433d86e1040643841d1905ca30b0824066913d0a6944d6370913481b7036406d802ca30706340c5806180c2015c0165181830a19f41c1517f89ae0f842158ff6a2fb19040a5832ca2f713cc0da5179828e18f4247517789f642f28bac7450e6d45ce15f8611064142f61ce90bca2e3053c01682cb067d45be167838ca2cb0d448b2516d86a2051431f832ca2d7056c24b493589b224d28b4c20702cd459e31e8662a2cb05148ac516383160722085c10f021607ea8b0c14722b1457e27784f109ae275a8aed15d09de13cc497515d92f213c449a515b89de13c427489d0a2b31b9486ac20721a92bf633e867b15f9455e282853aa2ab038481f5153831e0e3a8a8c6bd0bd9453e482914d88662c5a898c14b2261452e0ae81fa96e70b9c89b82ec925716a413c492984f2022c04380f292232dcc494892b086e24425d4c18f1e412dce5d48439087a2dca5d4cba908762dba860c6030c6d41ce284820f20e5413e0a5864103be1dc419547298a32051c827853481cf06141d882010e5206bc07390c10e0945262bb8632a28f04640ff81b2a28b19ec34e514382ce1c8c3b851418e5206e2894d129036544fe3639037067d44f620f913b8f561fb289cc4eb040e44d289bc10505b944d6857905da0ba1a6a3b9c7730d752a2e06680cb151542de37090b6a2670f1c1e284caa26319041955093a12606ba3d7c72f0f5d44be0ca81faa25b1af436084cf03da1f02895c72d036944a63958778a17b061433e90bd0369449e38f8704a24b05e409b51238ada0f32393c4f30e4d44861d887750e060e0c09f82bf067d447e053870b0f1944760e8911d039d437610790dca23b00fc02c90fca237024c13c50ed876e43b288cc03f209600b288bd04b00e5445682e90aea22707fc08d8169212606c287ac203023643d484a5111832214140e7510f81b203ca886c19b0719442e0bb8136a21315342ae8636a1ff09c487f5107823606c2882d0d1079d42ce37690b2a2071bcc2f651018f961f9c29a50ff85aa00b237ec14302820b143b186fc870b06141c250fd831606340164385873a0e1287dc7d70f4d43e60c79074a1ef14d487ad0ab02d143ce32586d8a1e30f84877c5d5083d43b6346838d21d7181c36c50e98b2a439e37d873ca1cb0804870905f873a417a871c5cd0fda14ba870c4f30dc214ca86fc185070b19f41c250dd8de614ea096c5a904ed04a609681290059436e3d687f8a1b304fc08a8160a1af00443cc83dca1ab14d48558166a1a708ac868c7450f1912f634083e10979433e0a78340a19b1a4426850cb8b7a159a864c0b7016200b2863c515099d417e33e84f30dc2417a862c151067d430e02080be8e531ca4860c71f02c542fe82c8730a17b1a74396c72d105942ee0a88340a173014412250b7a0be14ca85ac14702cd42ce10785090a7542c60c884ce8ba3174420f50a1830a06d284ec0890189424e82c871ca113061c33d84490975419637f8788a0c71034783505f8d3a417640387e88ea31d4439b50558fea1f9a827c7030fcd412e026804f03f5411e0ef87f8a07f176c214503d803a01ca819c571214940c633d880ea053176c2f6483989e642ba41bc775070520d6088860d05c5014e020805290670ee482f48318aee418a417c519206120a6101905c8973146c25c45318dca14c2413c2212051208e29190a09043146c84e46858d0a413a40ed0932111205615a906484db167c136480f8a3641523c8c3bf0f21202e01b90328fe315cc81e47e5842e411a3eec03920951e062b7903e844b085c112426b843609aa137c21b04dd0fd61e083f48a67146429943d7877e0f5a1eec3bf07b90cb61d9832c8473086411c4237843208da1f8c3c107e10e061d8838085430ed4150422b842e08aa113c217044d09a610d8268845b085c11642c7843a0b1a1e6c3bd07990f261de83c887a30ef41e84455878611521ecc3bf07b10f6e1df83da88a30f0c228445987861162229c3c308a512f628d84bc883f147c20f472f8f021cba3bdc7810ef51dce3c087728eab1e043aa41df8fe2077a395c7f10e551eb63f887ac8eff1fc43ee47238fe21c8a008c77f00211d763bf875c8e8b1dfc3a2470b8efe1c2a3b3c77f0ecd1c063f287008f6f1f943db47098fca1c223e1c7e50f85020640580809013202c40447ab90161eaa3e4c81d0f911dae40e876a8f9f20743e748079052209a3ebc8290fad1f1e41487c68f4720a43d1477790521dda3b4c8290ed11fd641887f48e0720c438147d590621f523e5c8310f951e9641887a48eeb20c43ba476d90621db2402c807101d1f8e40387e28efb201c3be47e1902a1f823dac8150f691e7e40a879e8eb720543ad47b390461eca3acc8230eb11ce641087388def208437b47bb90421eea35dc8390d751fee41986ba8ff320dc35d47f7906a1aea3fac82f0d75) (ReplayFast.packedGroup 6 0x31328f5c3b9203e0dc468e51e98d8a1b4c8f3d1dd0ce93cfe23f8f3ea3cb47748f251db8076476c11551e58afa1b14369867500764674125822b0e7a1bec2c991e50bd2344a8f2c3b900e2407a8f1c6c50da635a46b791dd1a1219d48e9c661155146ae33891b2a09b34148d54d75876e41325f8d1b70526461c5f8840d1ae946ae30891e323a615dc1db91e723ca46ac3558d2b1b0a0a2c54a8a2d15360dec20b8cc905262fc28f3c577076e46ac3558d431bae0a2c54a8a2d15360dec20b8cd70526302a8f2d1e323be00ec2bb83b904561cf437d91ad0cae18dc8e3c557238d478e8ea83b719ca478c34986ab1a4a358c8ce824b0516089c54a8a2d0e820dec3be8cc5075a0a4c0d68beaa3c715dc8d5c3b900a209248d1c5570c71341617391d51a0a31ac8d58ce49a0b0b9c8ea8d0518be468c64b82f318cd468e68282e723aa317c8d18c63233e305c1788c66a3470ba46334d0585ce468c8e982ef05ea0bac6828d48a3c3004c00f81389a0b34148cf8c2ca3bb09848ce51d3a3aa34048e98cfd23ba477e125919ca3bb477c01d91dd0451477e13f91b719820a1c67051dd8aee1d0c39e878b0df60f3c8d686570c6e18d430086ab19ea11b467c51a380760b9c8ea861105ee0c341818cdd19d233f461191a3049647743a1873d0f161bec1e7861723594776114878104fe46dc66051a38772468a8edc73d0df646b28ecd1050455475e23a9104a3ab0edc1dc82df05ba155c00f8248a34b0edc1dc8d6f234a33928e9c3b7077233a48d28d90a3a3021c13e51cf8aaa15e482b841b07b547361dc91cb8af2471e0288248a37f1d0c3c583cca373155412451ab85de34928c3c3b7209f16cc049827c997b439c2c94cb98e2e049265ac59f07e132ce1568a768f2b1bfc3ca4caf8ade43a43f24cab8a3e035c0ef4ca788562452651c5a720a5327e00e80be993b1d0c38480aa98b344141164c1d8afa0f5a5eac4c120a52ec603f859f07e5222630087018d56187e2bb8630874f17bc16340d381a6329a137c47f079d034e62c8cb90ade32bc173826f0c3e00dc11687430e1204541db81e703de034c64f83a717aa07240d389a906f632742d4827d00ea024c8e743a781a6327c13791ab074e0dec1498c9c874f187c08a8caf01a60c6c62c8cb90ade0b9c1378037045a1d043be83b7074e2bbc08d817f12b5034e3808cbd1972316465783b7062a47146518cb504ba222462c8cb90ade32bc173826f0c3e00dc11687430e2e471c0698bb10249034e3808cbd18b232e42b78caf05ce09bc30f8037045a1d0c1ce80d3176311d4655470198b232e42b78caf05ce09bc30f8037045a1d0440287430e2e1cec3dd91c7022a2ec41db83af077218448df832306420d1415f91c5196a40d423b8455034e06840d2862317aa0e7451c8ad314de0a4c82782991939187e1378c59197215bc65782e7183a1c041a28313194e327c8c3824b06ca089c3a0877d0c3e472c1bd8c9d196646e28e5c3b707722b4c4ad83a722da05140ff87710e46058a659ccaf183a1c048c38365076e16a4149827d17aa00fc03a8023012632cc8e5819f0269472e62c8033197232bc173826f0ade461c12582270e861c248e680aa8c3f316465782e704de32e42b791870496089c3a088050e861c2460e870106ce0c6465e91bf0626327c65383b715ee292430f837b073a32742d4829323a1461e6578c1d0e020c6465e91bf0626327c653826f18b232e42b782e7076e461c8e5822713b627e43a1874106f61c244028c9d0c3e16a4149839d23a309f45ea8075012600cc8e7c0ab196647362068caaa39732e412d8c58a30f0ee432b817906e91c061dc8ca30e02195c131817710391c063808c591972328c12e83b71113098c4fc4701995e222418b8c9f19460b9c62c8cb904ba09bc2b78227194e1cf437d837b193a0884380862d0c4e18bc13189db10a6461c50685910b6e15e42b351878bc6461a380cc591972328c12e87009113316465c8ca304ba1b143698cbd0cea1984380c263141d09be62c826f04fe46da069c717238e316401b8217195e0b9c5d883b7075e0ee4091812503fe2c945778a7b15b222243168185028a2c8c8b6877103be034c0678700a393180431851bf8bea46fc64f51c781f203dc65a8c9f238b0edc1dc91c38222183417251c18b4e170a8dfc3b7077217bc2f982e5022232d2137c28119390016001800504de1d3c16351bd967e0d4457051ab876e28e48d791aaa37724141528a84a35f0edc8d751b9876e46dc64e828306f628e28dbc3b70259469630182de995f32bc62c504d86f62a52657d04d193e32bc17a8c1d05d6328c17b8cbd233f0ee40bc867106e132be8d2919f049632e4655803b0fca1cf437d8caea36b071c8074caf9956467c1dc8caf00e20dc28d9c6ab0c6932be65c919f0496195c8d68caea36318043558638a35f021c13a51ad8afa41b28d3c107027125564a9895109b225528d2c263233d41368cf824b076e0ee416f82dd209a44dc30180f5196a307465e8477061a00dc2b9822b0e861d0438b88050246469c0af865706e2407c651519f98b2467c1dc91a5152146ae1bd8c9ca347468c1b751a7876e0ee416f85ef0c06188465e51a5877246940bf836ca34b469c65191a9094e46928d4c9e7069a252a8d2d1a707722aa41b78ca3069e))) (q (q (ReplayFast.packedGroup 6 0x115c26987c50e32049409181ff217a0a5c5374c4d990a11cc2f98bf70c4600e436681ef09a231343c483ce989b1a4c01c87150dfe049422b819f09ce144c6454bf7807211cc8514a699b5231723f8d1c50aba314c62e8c8508e636a216fd1c5076e0ee416e913705be008c30183b70aba09f462e8c97190a31ac60b847501a6319c185829714d10ea615c8c6b0ada324215cc3a90fe20ae45fb91c501a631346e58c7f049a0c3423a8c0a98ff47146e584750076034c6f188131a3a350c63f4d69802e008c05f4d43876e0ee4173830105be180c6904cdd873a27e2622c473079d30466eb8c1e90270edc1dc8603062a0b7a3f8cbf71ad10ae65fb80d3076e0ee43ff8d97226e15742a782e706261fc45f58d091a4a0104629824f198a0a1c113873b0e7e1d343ad8c53198a034c15c80e5052e0ada15ccc53198a034c10c86c5052e09b415c8d530bc6328c04485c31cca02fa3f8c3b9076e44dc17380d300761fc4409874517c3093411547f180760ee41db913706260b9c3ff91c501a61fc45ff8c1117c211cc63f47f187720edc89b831305ce365c2ae85ef020a1ffc8e282bf008231146298cdd0c461fc4661869523c6334a3f8cd43007644143f84da981a60a5c53d4cdd8076034c66e8c7f849e476215cc2970571314e1db91d0988b01046228dd108da478c6ee4c45808211cc23c91e31b8d30fe2398d1897ef471406983b7077209445fb803b187e1ffc6cb8105226e17bc2ae854f05ce0c4c3f287410e7a201437d8c450082034c2bf86cd0d8a164c2f18177026a071c8134c4597fe30445f084730cc2188261fcbf70076034c12891c5076e0ee463f8c451b5211cc629860305be0b9c3f2873d0df6034c2bf8c3f0b2536a601d83b7077236a417382dd05be008c2ae827d183e0f3c3c6902b8e8a1e026d4c03b01a6094488287e498ff2fdc63f803b01a609443f291c523ae1cf437d80d30afe164c2f48dae98ff2fdc01d80d30afe47141db83b905ce0c3416e82df01ea008c2f7855d0c0609f46088cdb1ba211d43c083bd01a6086439d87bb0e72115c2cf84ab194636a25fbc2bf076e0ee45fb82e7226e46941868c3297ef2fac069825117ee089c13f91af18fd2fde39e86fb01a615fc1288bf6a02b0a5c6624dd7876e16a48e843f3895a0fca6c8c557049136162be8d4d8bd2164a686c2a5150534162be859299fb0ab44a34cdd877234843ff8cdc99d30edc5f84cd7a37e08aa664c03b220a08a2605c03b23b12fc614a85a904f91646524841b86a228ca1d6c5550b95034e06983a9875215bc2b68c6a875335a42ba8c9081a7034c6828d0d083616446b491dd23be00ec11587410efa0ee402882490a9615542ab86d30b86171c349827f1a8634ac35583a9075a375c0d581ad189a302c18b829319fa0dec66b46d38dae1b142f6459181a6106c6868d050d8a1b4c5f886571a9a19d42bb862d23be33a48ef803b04561cf437d83b9239a33242c84d818aaa170a6a6d1dd01a52fc60698bf11a1a18441dc805123ba09242ab8d2b8646365c18e4ce981a635342be83b919d21cf437d85931993178c66485c299d30ee4113827f0b96332602891b897e3034c20d8d0523be2fc440187450456089c01d827f236e31fe66282871a492fc65f88d4d0afa2fde5fb8592986f15dc318855d0b852fde2f48d5897e3034c20d8d0d1a0a00ec11587430e821e2c3be83cf079a2fdc6c88bf1199231fc61b8317235233a46958d8506f60a1c27b84f5075531fe2bb847508f636046c2860120992fde2be859301a6341420d803b04561d0c3c58bf7079930fe2f48c3e97ef178c1dc80510492152c2aa85c70bd20ee402882490aaa2fdc63f4d97876e0ee46c5c10505c931fe6e091a91b692fde36b81f70816105c5fb842920ae365a5fbcbf7230e0a5263bc14722ce31c68158162972b0ab453d48898bc6164a20dcd0d18d6362c648841b18e215f48ce824b0b2617a463f441b98e232442be87fd10021be43c58889182e2e546459015192e11e41e783c9006a00242058bcf083631dc8e3c5a720ad405663883b9202a087c2bb91c7079e0f34236840b082e321463b8bcf0c02041c2d380890082159c0168043239d471e63886cd03de0ee4000803507ba2f3c24280510492155c8e7907b18ee1344642840b095a2c125cacc9110021e2c4448c170ffa2e5464b91a98aee46a25cac6f918e215f436681ef0772471c1e783c9000200d4004805123ba0f745e7824918c612142ab91cf0cc241ec63b84d107c22e528e3c6f9077a11cc64291c5020e317c10e85f50e72471c1e6802f006a2f3c8f1c17723ab071c09a51c798e20ee48e382490aae41ec843848509820f5c1f18c76a38f166c021801d07b6106c1f183ff18ed46a61dc86ab238e18c2444c039079e11d423f847b190a325c4448c8aa09b1aac3184d8ba3ba1b5c36283b90da619d42bb862d00a209242aa85ed0b8534366868d0518d6362c82684a3233a01bc8ca8c7e93c746a44f1504d9a0a15dc8ea8c5f076e0ee431b85570aba0924633801d1aea09f462e4d8b9922475462f83b9192e47a4554866118c60dc40af81791e7e305a686cd050d8a1b4c82691e31b1635346c891e723aa33a41dc8aa90cc234341b8817902be3cfc61b51e3a3c647946f191e923d6477c01d822b0e861e2c1e7847f02ee) (ReplayFast.packedGroup 6 0x25326d4cd1f1a8e0bec64a4d4383d207c40e64c978d961b0c30886ac97032e04601c6d50d8617b25c0cb81180636fa5c0c5210a4a149c5c08b7f192e2d7a5c0cb810a4a149c6df8431086e2d1a5c0c5250a46149c5c08b611736325e1f08c7f9916369a601c5210a4a148c2938b99173610c45be4bfb820e11aa4f6cc0f0ada2fa464b8bfb1a862f3401c8d01079e1e1437d8c7f0cae00e468083cf0f1a1c648418c03182a0c2c03889ec980715dc31a86370d5618043018c0918062f7c0d580f905e204926a1cbfb1a8605dc29081e903e2148c09b81cf0d56142a6a1ccc11806303c64b856d0a42149460a8d4308e60f3c3c286fb02ee31fc6bac65709513306292852319812fee5fd8d4380762f4a669c67521052fee1738c0f192e15b45fd8cd3079e350c3c64d6381ee423c0af908299a70b9c607856d19a6420c32b8c7f1006350e5e98745045534be2398c029a0311fc23a8c15180633e6300907e99a714940bb8bcd063611d42338c0297f70b9c64b856d0a4214940f481f10a462f4c11587430e7a1e2c37d83cd18fe195c64584a917f605e46048cc383921432660c10708c932ae1e39060992f096c5e94c8b8a46149c642c5a707f531fe8d68bf497f7102c20b8bfa98cf1b8434f49d193a213644e64c5f8d22066c1c74c5d873a256a2fcc5f90cfa0b1a629c4ef0cc6425c8574c4d843e098a616c51909d6184c2988c23a12e198a49ac931126a24ca60fc3610681305e13f85ca87e701ec20783f297af0a445eb4c1188aa00341ee4be5888e134c5f24c058ae60c241488c9d04592ffe18581a720692fde34384c897cb1324256840f16a92f862568b5497b7193c2b34bd7860e069c817822c9793169c1ff4ad98aaa091254cc5b308012a36873822894eb057c254417d82fa05bc0fd49df8a16064428a49a1832213424cec3090c451df619782468e93194c8b543e7807608b21d7c271032e0e220f7c0ff05de0b1c0f7822c85770c5c8604237846e0aec3ad87488277010409d83ab804603121d4c24d04510e9e18c919e8653130484342c380460302135c5730bea08ac16281ef8ebe1cea0d0c02304f9020607f85fb08ad01f615c812300fa34940408be4819f32ac3fc4081985a00ec2ba8ce105ea020439d87430f16375c661874d01a60864140829704da34bc2d383cf08ea11ec69b8bd51a7901f615c812300fa2fac5ed8bc9007615d417780f7034208b439d87430e821d143af87170efa09ac18d8321019e0b1c2f786710aee1c043188c050d2606ac1d540cf81ee07bc092847508f62ffc0678c0483df0dec5eb80f7077a0ee40d5839d180a1aac5728a870586034c10c83b703dd09ae07b83bd05be28b4194837b04d62f5a194c3bd01a608641db8a6504661bdc03a8ce884d7034c10c83b70586299c0f7c23504661cdc37b859b00ea09f20d0c27f050e46dc5eb407d8572048c03e81a10246339417780d3076e375c6268cc4834330cc672831b064206841778dd70aee3314143837b01ee034c1db824d052e463c4ef873b06ce1d7c1d38630834330cc06983b703ce07bc6eb86ab198a358c0e6837b0356267203ec03b0aea0ea4173831b064202043a1871700fa308c0d0826b08ea11ec67a80cf19f109ae61180d3076e19c42bb826b0d5618c43008cf501f20a5c0928a75073a2a32135cc2301a6079c0f78cf9039a06ac14b89a08343375c660407d807615d417380810e761d7c3a6807d034209ac13f8287235e307a135cc1106f631fc13582690a8a069600782c6834300ec2ba82e701021cec3af874d01a603dc0d0828706f60b1c2a2829704d506866eb847b08ea334466980cf8aee180435586710c6102065f080d280fb0b9c2ba803b01a62a6403e8be101ee0b9c1de80d304320ebc1dc873b0e861c5c3c5812507a206940d08bf715b229ec19482c3046a08cc39c86f70b360f9c0678c5301022ecc3994bf7876e2bba54cc0d3076e375c5fb8c1e87530edc1d48c1718460bbc54c837b1821305e1838a9e87530ea4611847f1a0211d467a860108f633e45e7c6ab128b15dc31c43a98752304423a847f08f6375c66d8cd119a615dc8d843a985de35d215cc12318be31ac5e782b90752251460b8c6705e2034c1db8dd718ba31361bd8c4c928b048c6358bcf05720ea46338c6318be32141798944990b0edc633812318be31ac5e782b90752375c62e837b01a6313614b8a64928b467c64b43a998be251460b83a918c60c6464b8c4d18ce01f61bd80d3076e01f2626c04108e611e46428c8b020e05e48ea494585ce319c6318c5f03ce07bc08a8321128a067c0e686710d56313265cc2c70ece1cda626c03901ee375c2bb8c5d0c620dec2f78601058e32143b28475197125166338c4d0752034c1db837b128a267614b899c928b0dec63183b7023631fc0bf894498ff0a5c0694c4d98ce034c1db8dd718ba2fde1bd807d852e29d2022c7030e4a06d2008c21900fa011400842b985722f3a534c55d0c610b7e1dc8a908573317c6eb8c5d01a60c9c1db83b918ce0dec5694123a38a0ae46358bcf190a0b7c0918c97062e305c23a8dd714d11fc61ce8aee82470ae45e781230753375c62e41238572471464285f307522f3c16f82e718d611cc3f88d97182e0edc1dc82e501ea2fdc31186210dba00e406986cd03de313465184ab099a)) (q (ReplayFast.packedGroup 6 0x25c292852316ba2dac22581e903e2148c0e78d4113860e741d181ef15620c5c67d47df99f2372429085230a4e16fc3fb844916ce2d243ef8b688fef1484292852716be2d1c5b087df886236e23eec5250a46294c2248a508ef7323c1488d408bf31f6403d8cf90d96103c3ee856d006a1f7c3bd83cd0f1a1c2c2fc80ab19120a4469d45f98a42148c27085f88ef7103c04b877a8fbf11b45f247dd881e33e404b86cb0a4207a40f885231ac212b45f28b6709da073c4e147d999f2025c6cf8da31aae105c236877b8a4207a40f8852316aa2d5c26d81cf137d1c1667c809703d207c42918c4b187a072c62484ad0e0a27342368c348e0b30f46258cf9189212b420786cb17ca148429185f989da2d9a2fbc4ad010112ee3018105062e0b8a25bc32f0ffd0f9e2ba83e688ab148c29383fc824f206c3fb40d58a42148c3558510802335b40088cf91b9e0354236870481ab049c25d80d4824f15d464a40d5802233e46e780d502be049c07a80f901fe314467f831707d700fc09c4127824e148c58e4127879e1e0c6c7801119f2373c2fc8127096e31fa093c0d507d61484292815f0952049c20e8dbe824f035410387bb0df2004467c8dcf07862f0c28b8da7129a336410d80d1024e11542a185ef0bf60f7467f877b0bee0124816477b8022149426984d909b62e444e5862d21f20b8c0828d42824f0f0c22681268e0b08b46ed45f98a4e2c3a287c04b0b060f6a1f5c0110a42149467c8dcf0786148c2938b93171a2dec456844f089a363c093c5230a4e0f541e986f70e7201d41f5859b0806369a008c5210a4a148c6f380111ada322c2b88da7081610346ed8c0f125e1434285819f038e1a4c628803912aa143c6e783c720c241fc67f85ef024d143e2f98dc7206900466b68de7125e004425dc03b1929068e0af8990802303540af89911bce00442f981a30ae20f443c488050c3a12ec34989511bb512ee2568c7e8023068c6f3857107a21e2440287830ebe1e3406a8bc30a4a145c2918dcf078e418467f801119823142008c5f50e3215c41de82f90fba03dc311862103fe061c2fc82c7058a139c25d839d028a1f643ef876f0ef61cbc8b6801121bd068e6f3857107a21e24402878d0e321e0c3af83bd01aa2f0c292852312f2373c1e3906119fe08742fa850f1bb6330462882f90fba03dc31081ff03460b1438284f30c451c1629085250a2e148c2938b99170e052c8bc80d10f9e1c12287cde70f1220143c687190ae2261434985250a460f1c8308cff0a4233042878c51033e1f724c2cde70a4a148c1e3906119fe17d406a815f0a4235d430e49799bce15c41e88789100a1e0c3dd80d502be17cc228845701f225e44c789850c3a264632b9082931f03540af86c30da20d14669498581aa14842918b93028e081c370897fa15a42ba4bcc0d51bce15c41e88789100a17cc3c187bb08ae03e462880f50fc6057c01f897f05ce04cc0cf89790a0125fe31189798d2a351a497c47f08e624bc6284715883a2d221d6c54b07591c1e55989a509b62ac206ac5250a4603546e783c720c23304232907f19f233fc62880f50bde379c17c81271bb611f46b68571211d049e17c85210a461c54285850d1ada1a4c0cf85710c463cec3ee40d581aa303c290852312f2379c2f987071bb6142c2868d6d0d26067c0e38d470ae211cc628830b0072371c0934979845a376c383cc8b1b4e12b4383846d1ad91c1e6458da70a46149c5bc8dbf083a363a06acc8b1b4e148c06a822d1bb6103c6b68cf91b9e12b42368b54845b1aac4a840d581aa379c3838ddb12e608b44bc8984845b33046e78d6d08e6322c6d38c950ae600cc116897d881a0f42116c0330ae61e343a2828d045925e617f8d4692e7025c29081e903e2148c661471588fe35b2383cde71916369c03d840f12fe25e44be8c51035202ac383871512e526160bc8d1e92ff00c4628897d9916379c6608dcf08de369c3658be492f30a3464a4973806206a423e812712ab0c2c6a3495387a243441f349518a42148c285494d8a46149c49fc0930b66100a49ac60305c524be6608dce81ab148c4978521126a1a4c28540d181a2035437b49358a42148c2938935131a25f44ba842b1b7d24d66458da7127e2e042938cc1126a11246e7493f8a46149c6458da7127e263c4bf83e112f124fe6288c8b1b4e24bc29185270d56379c6b6847f130624d64b983e112f524be29085231bb624bc4a88ddb129a24fc4a985210a4624bc49a89850d9607a40f88d47039e073418c895505260e5c1c7895a929b254c6ed85210a4624bc49a898503d207c46a381cd07420c644a6493f8a42148c49f84d9128125464c7895113212556290852312a9261e2928523195524c620b83d0925f261c0f481f11a8e25344978931039e010464a82ef19fe24ce0828138926324bc4c38136925f351c6ed852103d207c42918c51039a06ac499892f1261261e36586c3130e1ab26e3cf3b0c4524be26b892e9b530cfc1a082cd192f08f42b34985930a254e4a98c971bcd254e6ed852112a6376c2908523131a263c2778974926b24d46d4898d09e6263a6d4c4db09ce26424c3c5210a4a261a4c2cda9129a376c2908525130a261e31684a8930b148c4b3852112a7254c4c884df1309254e26c895189aa261a4a6cddb0a42148c4a9895109ae) (ReplayFast.packedGroup 6 0x3462be80d10bf2115c1eb867f19d61c5417b8d0f014a365233fc5790afe15f430e867e8bf315fc2be80d10af232c41eb82f5060233ac2fc8d0e8e2b034417583d68d2b1ffc650467f9a1e03442be83d70b170bec69640d18fba15f433f80d108fe11d46ca8cf91b05034633f80390a7a03442be86951b2a19c41e7878d0e8a358c67583151552162c11583d68d2b19fc01c83d70cb314f42a186588cff15f4068853d0a86115c1eb8cc1014a00ec6c18d9508e6196685283cf0b16434a30eccb10bf30984028877c87ab071c28640d18bf2261c2be8d8301a20f5432c861d1a1e14f43ee91050c3a14f41eb865f84ba08aa32cc4750fb9187601b83d68bf307d4368833f0afe15f48e58cb081a305dc08a83d701a21b0c29085250da219d425445f784c2090a2cec3091951151e2ae854f0b95072e22b800f0022148c66081cb19122f4c651822d18f631bc647856d081611b41e487830f7617dc63084570976003c5e986cb03e20e3c2a0c5a9052612c60438278814b19c405241cb81a2115c00781cb00820b9c2588671094e04e4082852b8a560bac17d8ce28a57341c1778cde81a3004425880d10cae15bc3ee825b0b2a200c3a28227051634a2068c4b10cae003c008852313da328c12d80d08a1f102c5f040d1807615bc11587430e7a1e2c37d83cd0b2a0344116840b0bf112ce6d184051b7112c60f484568913096c0084457801e00445e68c1b08ae15bc61a803b09621e1437d878d0e8a15dc2448781184112c62918ca3187a0f34205822d18950f96291852707ca0f8c55c445798ae003c5e680111836310c22b8c34895f15bc12d8d4c891315bc1ea85a90526096c44485c688af148c6518c3d0ade00ec20283cd0f1a1d1412d822b061230c21dec5230a4e022420141f9801e072a0f4c1772105072e4f68bee801f322c00781cb03f200cc008856f19820fcc3a1878b08ae0ef40f48d60877b330411683bd1b3e31146d6445780220fcc3a088050e861e2c019856f19821484291822d0a1a142c0cf86930b7e115c1de8d9f1b5a34cc2f984731339115e1f9873b051a00cc2b782170a46149c6ab8d610fba35cc69483c100f617cc39c8c0507ca0f8c52d444f820a04ca1f9c0330ade0a3412d822883f3113c01a8c6e83d3025c0fc81e91aba03cc2f480e90a4a148c1f9444f8912072c22b8c6f089e104c2068d9a889f00442b58cc1191231ec239807b07a2113c641448d883a143a22bc00f0912115c1168dac89130a3c63444578912103422b4489845a35ca22bc07b002215b41168dc5079a113e074911e889700fc842813887e72464492844912410f5e2be8c74862f180c18b8bce877b10341e641cb92e6003e008844b001e30f462b8c4b186a025c0f481f103960ef462b8c4b186a11e4207852316a90ef61ea84790ad600d44988789100a1e0c37c83c1175a149428b8523095a12c462483c720c2309410e85f5077a196432f87390b3a0fa43fc87d107ae1234247804907b50f5e29085250a4e2dfc26d89c887ab15f461c43bd8bea187434a8c30814b05e4841400f87aa112c0088cc10e2a0ef42b68035082e003c0528d9f1b5a11b42f983d10f06034439c821718f503462be8d78814b105c01a80110ada01ec0528417006a11b41f9879b07a10296008856d1982375423c83d11b061e0c3c780a507e1003e1ea844b0e2a105c01a80110ada330429085170a46149c2a2800f177e367c6ea847907a21e0c3c4880502ee360c0688047009236cc20e8b49169625c425984d90a561c0c80b81498e36059a068ccc11b061be46cf8791014b10746d940818f5e107a007c44b029236b45dd83d50e2a105c01a80110ada11b41e88789100a1e0c3dd86f90a8e15142a083bd0a2e003c33f84af1af202042e980a5089e121c24480d107ae136430e865f0ff2077c2958d9a87af14845ab40a58a8a150460840819af205dc5dd85210a2e149c1eb83db0912011c6cd8b4b12e214ac8938160801f105c01a856d08da0f443c488050f1a1c2c3c187bb0a46149c040845719de003c07a8b4902ee00fc29085230fee198468883131b3604cc5b3819f086602923fbc61d0d2a34ca0a4c3d508961c5420b8035002215b423683d10f061e3c03d84ad07de05246ca841d1b8905262a283d50e2a11b420b8035002215b41e887830f7612b422b8451029203d43c7807b07de1e24402878d0e161fdc03d85210a4600fc0bb88a90cb219845b3897522b2059420e871b0f961242454c62105ce04cc0cf828d01551fde1ea871508da105c01a80110ada0f443c184ad0f1e01ec1f78c75083a320a3efc17918c91c566608d571ac2103c25687148fbb15f46a847159aae148c2938d510e2a35723ecc5250a462fea3bdc10505c51c166608dc887ab112c1ea8033191d0f566f08cc11b9200442b58da300f61c146b38473081a1494291852716a62d545a283d1089e0fa41ea87828e0b085c64745f98afa3622225c0110e0a1f642fc844b1acd0f563c783c107aa0fc2225c40d006a00442b68cf91b9201ec1e085250a46149c2258b5316aa2d1445483d1089e1e0c1eac6f707aa3622225c40d006a00442b6844a896b1e3c3c183cc889733e46e4877b0fba184404b87df096a112c64744b58a4214940f481f1096a11245af8b650dc21a5c41587ef212a073c4e0444b8ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x80c870426d843609b210bc21710151eee06e903e8f5f148c81141a3834632ea3cdc03b07991e060f081ed01e51df62be857f1e811d9643c88a3073a21223b1c28b05023d7a39cc84f0546216a38cca130866285238ac4c108011b2e106911c8d8700fc0bb81388cbf15b401d865e8d2b180c18a8636865718fc195467f8a0a437230ec533227610822fcc191099917de36786c90c1e426a2eec23b0681174e23c847f1d6116862d082f5061a3e1a2d0ceab05ee39c22cec59d1f1a0c3473a459d85ee0bd475a424f81a609441278d1c8b17149c06e81fa8ab7136c85745498a92156c54f811912c5156e090811b1295152649689a3023e26ba287c44909c23ab2280cea71e360c3480244b78bba159a226c6030c610f9601d8952877f148c89743bd842603ca1b7c20303650b166978bee84f717d4162425d8dca081c880917883e3206c33141cb839607c4637803701a235741b783d6845b27444e741f18ada08b41df81f104f609746348bd3001e00c40d3826b01f20bf4853427b83e20efc11681cb0ada09ac01c80f9079e1e3438c874507ca31a45e982fd089907c61df84b7014a115c07c826b0ce20ef4125822d034607c418a827a83e300e42b683cf0f1a1c6412d8bd318d207c422644b798ca096c1dec22d0ada12dc01d83bd17c6003c13583cf0f1a1d141f943bd896e00ec116856d034619c4052845704d60f3c3c6874504560b9c17a83f3077a2f7a25bc31f18c911360d38124824f049c8b343e5860208aa116c22d077f072c01c856d04d60f3c3c286fb19f2034464484af1b6508b60e5826b077e0f941168c8e87cb148c651850f18f50efe1f2825b007215b413583cf0f0a1bec3c487e30f1a1d1438c81a301a2148c2ca8657194615dc22681f10c0618cc34986ab077e0c0418383bd1a0d0efe63d8c8f077e12b42058500889b03e4092822b033e03541df43e583960b9c2b6826b007203e41e7878d0e321d14092819f01aa0f9411583be87d3096c11543e584b60efe64781ab18d107c60f88c61060e338a0f8c2f505e231a20d1c1a308ae330465b81f1039632fc2398cac83e3068c22b8c5b089a330465b856f077e32fc0f885f302be32b41f2899121490efe0d1845718b611342b780a5194a097465683e523b107c60d1845718b611342b78217043a0efc0688cbf03e2329412e866123b632b20f8ccc1196e32fc2f986cb0a4a07c42918527068a05e44c09083130625ec4a7865706260d7c3108ca919420e344ac880d12ba45f439c868106f61dbc1f485d30b411136226859d197d11360fa86d1014a32941a082eb0d29068e135844d195a15b40d18cbf096e423c62d8301063e329225bc1a3197e09ac10e8cad07ca15b41e787850df6057c84186570ce246b4652825d18b5068e1358cad07ca15b41e78789100a12dc65b844d0be6152484781a30c4115261858ca8896f32b42928523078e4184650844d04d614842b683e519f241fc65f85ef05f24294847865714e91136292852301f203dc65b8cab19410f9601d8c5a877b098413d436f861a0c1c6a582f506020b9c6568d0b19ce098419791a084d70dbc13583bd060e34a467c84751a750ef61358cf906de00dc2b7821d01a214842928527077a11d418f8d1b04ba08ac8ed87430e7a195c3c586fb09520f342c9806d00e236cc48483c3885a286a1dec26b19f20dbc01b856f03ea1b446568d6108e2359c18f8d0b04ba08ac1e18657077a0cfc301870087871cf437d856f01a216521dec0510a4214942548071048e155c380431f8a421494338817f095109ae1b78037022a149429183bd195a35cc18684771ac20f1c830846520fe339c07a8557063e17dc192825b04d50c7e6b986c30da20c7c33a91d31a150ef61b780370ade085c08a821d077e034429085250a46149c23f908d197e0f1c830846520fe340c07a8023003e155c2f7855d05ea100c6d683bd058a0c94123824b23b6195c03884a8877b1d943b1878b0a920f3419083e486df0dbc637847f19350dbe1b78cf919110dbe23a847108ee35cc1168d6684f70cbc1b7421d9afe31d410e82e71a5a17a4068856f04b60a2c65e8226843b34b42f486c30daa17b4658821d04f615540688c750ade0f0c12d828b17ea0ef46bc844d08ae00dc183846a889b0f0410b85250a46149c6608d83096e2af45638acb044e0fa42269174896f0bbc17d8ceb096e343a235c0d107ad0f0e10e827b0aae15bc00783c3006e2f5c67c8d8308ea35421e1c5250a4603d407c846b1b05087613d85591b2a087429285230be617d46c1906119d5087663a8217196201446ca856b04f6156c2ac85570aaa034430e85f9001e115c12d8bf5007e1f642c583bd1b0635e41e187390b3e332c043802d020a087467545f998ea365418680370bf118762b587830c3a00dc1378d508c3b1cec658856b04f6155c22b825b0b1608ac01d8d508b170bdc1818ceb1a1e0cbc31d427b98ea09ec675861d1a1e162c6a8827b19d61874687825d0ade261c6c1803b04561d0c3c5871517ea003c33f8c8b1af11c5601d85230a4e448c1fe8d79080a35fa33fc47512f909ee658805103ea1b4415f867f067e092210ec2bf043a021c4a68d7907821b2c0f88d2d071a0a2c113873b0e72166c149827a8cff32c413090b88bf303446bf83d78ade096c25790e70455) (ReplayFast.packedGroup 6 0x201c8bc81650d3e11d41458f0e874323dc47c86dd0742185467388c50cfe126447f83fb11f62d1c47e4ca183e223525a3c46313970f842248ffc8af7185465041f1930a32dc24081f1054a251c5a38a6713962a146878a77013e176c53c842f0af6319e3098a7a8af715dc2bd80c31c8d2d1e68785db14f22d1c2518a84968f0e8453b842f0dba1854673899f0af7153c24c867f14fa118c2bb8a7f14f6112480041f1930a2d1c65b824b130a120449d81f11a1a28ec2ed857b14791ea62bb8fe28af710bc2f185690aee28fc1258613200e3c7c113873d0df634147f941f183e210862518a4883e3261451d85db147a10bc1ab80cd130a178c2b485cf0aee16ec52586150dba401c7f18f1f007608a439e86fb1a0a164c210857b03e21ea2240c481120226142408c670bb623dc68588e1130a176c47c88dd01ae22f465b88d50b76241c27782071396241466987e9100e1f9c3a986e50b9e4594476835b04c608bc15082830d3e184c47d4919840e253430986b51231319e24089850bb623544808c671a1723e421588f698cf240445e88f7040e16ec48383a10dc213bc29987e9100e319c30d88fa8903261465b85db1a1612041528947150229e45338205019a10cc4e58a8519a61fb42e68a77013e03b2240cd0b130a32dc5a38d0d130a291410485db149a334c3f685cd0fce1e943f587c914761b242e784ef1456032c51e841f11120f7c52180ed013a10344cc819109a2111c51f8613090134365248a2d13970d9c4e54d0b930a176c68582a5128e2a0453c8a771a1a343e2dd8a869a1b10cc10283a10dc213bc29987e9100e1a7c30d8a7a9a1726142ed86c9148a24ec51d8a4d13062d1e2dd8a4a9307082417386e1168e13bc29987eb0fce1f243d28a2b147a266444490ef14860f7c0c884d1088e28fc4c18cff823e120a67dc507216133be372861509de304633188db8d6a1a5a46ccc110d3d235e46c88d70856236a675cc710cc5339e051811902d313ec0b481b699b31b941d0861509de1a7a602c3570dca3012669c6e50a69293621984391499332e011801f01c5330e33e913494a3295424c8a50997f438c0764cbda15a14ba65dc3570dca43d261cc11906ae1b9461c89c0968f081408c809d168d32de1578cad1963235415188dc995b233c157ccad055e0aa45154cad93b60a944f04cab82b60d0a1b7c11907461f6427987eb0fd21c7c82c816103b60dba5a3c3a3168d1c6629484390e3132a688a8c66994b401c12d8f1e934b206c4d24c7fa0b6307a4cbc14b091d260663f8981132d31fe08c811b145d1dce3b9832a980b04644a9459d8b3a301463f8f268b43168478f8e5505f23b82650c6990d6a198a64ace450cc2391a63fc2f9061a3b92622c1450dc645948b485e90e46207c05649858dbe31144c28a4698b70d6c1914985930a1b7a628c35b04c5312624c8a40930b2614622c06f054d26160378984987b0b247904c3983b620a261ac4f1183d30b61648f21184b07ac1a14c21828a0caa60fc203073242825ffc11917fd30464038818981f13745984c058b3a396a5ffc1ff2126058a5fdc503099d2fd628686ac97df142435643d180760f425f2c6e70bd614d252fca5f09de293a5f0c10d03f52f7e3728b6097af15342a585e0979f056c1a0422b807608aa5e1c2a717752efe26788fe975b00ec5d64bbb930a291a389c71301d91d663ac873d04512eb6875879a9013061c89591448dbf0ac440441b7836e07540dc41d78c2a1b7c0b4c72b10561a7a0b2c16903ae05925c8c1210fe52e060ed81b296f7061433e8a52968f13cc3ec905b03712cfe036881c84a7097c1298ec4854f2d1c15982a711b9288e4b58357167d285e50e8a1714452de604480c09597013c24b42b185622b2a58acb09167210ac58a4a178856285a565cacb1419249e48a89270856243a5b4c6150dba08145b0c6631693207c3918166957b081c55e4b479a1a240a55ec63f028a1b9455e4acb85462a0a55ec5350fd61c7c3b7881b0656058c17c86628ba73a6c2e98eb49573047c47d4a5d8dba18543314a5b8dba294e31f8145208d286e028804f068527b637282070a691e5e0a290d48e971d2c3cb904493a31294251837093971b04367862f0ce927261a58a32938342b429a49a58c7e198a170c10505c1200e80e81328ebb1d744018598933b42bc4cdc68120a926465178a5f0c2a29724c7c1ff2281261651582ad11a9260e516861b147d260608f899a815b18fc33340a9815a000c054497d862607224bdc19b09a125e60c7838c901325e452345eb8fda20242f5497993b60aac515497592ea2cfa158c2a7056227824bac2a7150925ce516897194720e5c525413b838e04ea3a3c20d0391001e2bf85930ffa20043a3878b000e0f324b1ca11074a264a4aec0f704f525663fa88170cc525561c5838d011e09e2029c21f00a507be2fd81ee92a7081c87b49518d924542394c2070e5120ce2b188328cb300ec32c494d8dba30b2498c433230924be2b691da9243080c8bd49198dc244e2393c3970e4d156e101855a87cb15d41f248ad806a25f2018c03117fd22a601a89309113035c87844bd831212f2406c4e1211112e627084b88a631464298479b8aea1e6a2eec1570bb9202e0a88c1e88bf192c22f47f9873a46023fbc20f22ad1f7610791108fb3)) (q (ReplayFast.packedGroup 6 0x21745208f3b213525ce4cc86c9023a36242eb85d90cf225cc431c8631a87046c51f4863949628fc36e81ff10c525ce0ff85d9023a1b3c42a835b18ce42e436e8a3f0c26217484d82cd0686046c63b815b1481218e3098f4b1465215e2eb86c905a2396a33cc491026e260431a83d31d263a1c4b9837112aa215c6a18862830718fc0a283b50dba07fc3b687030fea45b419581830cf11cb60d9872d20e13d2e0a2863f19d51f3e49d8a490f9e291225fc3e103121a0482884bf088e0afc2fb4df38fae12f24c2d04322f11f3e6f987cf1e9636242ec85db0bae047436089849fe7054c23249859456216c42e8a3d1476159c21586291cca26127a5cdf30f9e12446c7811d148e216c42e8a2d213628fc37282070c2e047c63b8a41157a290c26a90af17eb1fac38f8164957b116c3d747cf9be62af43e7859117e93776168910c97eb1b946ee89988f9f363c08e86cf10aa1b9436486cf148e21744cc909b0c520b343078447147e2fd484a83450fd640ec3e7917914812fd64cc86c90d8228fc65881471482116c5fa4abd9b1e12447a58a47145a28cc2ed8abd1ebf3b9451e4f4b9b1e1b94248811d0d92291c42d885d145a26642eb909b02323d045c084f114753d061ca895514713cee0ad8d1e9dcb10ac51d485590aa371c1ad87389d8b25c47cb4157867e0cf40ab824492ab0b5c4aa4ec1831e378a758c13713023a1a74dc6b51ceb1fa440386969cb7378c1c58197832e09e26f9cd8f148e379e08e85d70b95049e1da867d0c7a049a432c1f301e5218e43188650acd377651f8ddd1465039e1ca80e69bc7175c364838d071e088c1688279004e426a6eec145196128c636e8a309bb718f48cc4a31840629322f0c55f0bc125fe103811f09d625fa4c8d0ab215d2536103894c87a70f4c4c88a309bab01040994dcf831e372e164838c9b8f087c111833c949b0e8c5264b8183fe42bc3f587e90e3e41645c08162949b13cc30a8a4d215d1f1e8bc84830f8e1f32406c51d0d92173c27c880d148636fc51c82c9221936fe8cc867d073a209434d480d8a3a203433d87fb8fae1fea6dcc6d70daa06f409880db03f5369e3fc839d030a44a26cfc6e70c2613ac46d8d6c9b2b047c4a94d8f8bc6362608e8d838b46171a25bc5df096d35e60c2872e9aeb185c7434d7385a20e326b6c6dd0c26198a6b1c4ed023614bc85581609a67056c69987489ac31b5c36a8d47a03a04d26a1c3a313312166090809d1be519a640d86690c22459a42bc85910ae159a69dc11f0c2e33aa699c60d068534be02081349a5b1b0436783670c4e19d2694c85b10ba159a430c223078e18342b3485f90be21842b34d1f859a0cfa334c64102961b2436787cf0ede19a268dc2cd218932c6103811b215a4252358c2d7071919a62479131088e0afc30746658cd21ac433248d991b22a1a41bca7b05462812157c901054a2a0208ec11d106e092c157806d1961343e07181fa9a1b080c46244818dca185c274848091af14a446b4cad8fd61fa440d880719dd20de08e806d195a01c408e41d5904a075441b49918c2e2642673c4ef19731b9430a8cb899b313a42758a58997314b4526c7eb0fd2206c40386630d6a41c246bca4d11ad32860458278930b291451e8a3b1486081c669913b111107c683c84d0823b04740f889850b7601bc633ca4b150e0a8c5084b7596ea185c55b4b47897a253e87d88888f53081c0a28cbc82d3184c30a894e823b05a40f8811d00de1f421c0c72d036505a61c084a3023a1ea40f8838100de0a8c4c285770bb6153c2a687590dba280c5008499140a184c0b489930cfe0fec2318a0921220f847fe47a98702128c4c281f10702047403787a891b3319c54247a98aee462c269875914f612644f08a7d06b22d1a3bbc61b15511d7636e88d90cd11cc63bb8730870304741c087d100de07c21c0c11d03e226141c0806f0d9e1b042bb8675068a176c61187a90546280c500842b093e1d745034381823a07c41c0806f18472a041518a0a870304740f8806f070128be215861c8703081c37089850bb61b3c3ac87a90546280c50084ef085642bc3f587e70fd21c7c3ba880719b2279c2a590b922ca27d41c0833d06860d1409f916887030afc16489f904ce0e6c33e83808f53176c53b89e114f210ac3d449cba22a464a3e8c9370546251a3acca0f05462a12210c35713cd04763ac811d08411ea62a590b907411d760a386e121a91d660f8806f0eb919e633c82351971124649d835714591206611852c87430e843ac411d83e201bc08e43d38c2a184c517411d930a07c42bb87a909321b7407285db13b624ec51e8a41147e0d640a3863d0c26198c240881f0fa21c8c248917902ca0f4c23a811f023a3fb41eb8f0e8ebb1ea40f880e5130a176c2f185690a9642e44ed8a45147a28ec215875907421d7415e47a9930a176c2bb89db148a28f451d842b194a184c51f47599e3a09347a544818aee178c2b48ca50f523c7c15e803b0eb10e8612d82551d8107c61d081f10902128c48243a1874207c44c285bb120d0e8665081f1117a32dc240805f00d226142bb85db0aa615442a7854d0d9e0e8447088f711f21b7447d861309ea126447e8b47068a0d444769171004641e40b488c50cfe23fc1fd89ca82d3028c1d2811b02d12d1e30986dd22ce207c40c87d10e46) (ReplayFast.packedGroup 6 0x18a442b88f11016099c46b88c51cca23dc68588ff07f60f847b248d7840e176c47b8d0b09e2028c63f8cd28a63235c46288fb06ae081c372811f0fa623f455e88ff09aa2fd429848d786ae1b941cf81191702218e27888f68ed304640ff86dd0c2a3d2a2adc5191336156a396c67b09ce061c3964311823207fc3318ceb103e20640ed872b0ed206bc146831090ab136c0c3882e8ee705143b9480d828a18fc103861517bd05463728150901716b413b47f38b5a446a0a8c20709da054408d909519620a3c3f481db20b206c209ed179088e04f480447d3828e18f41ab8d3a8ccf31c433347cf89ce2c123b5c67d0cf62bcc6ee8b308eab184c54f46bb8dba07fc08d86131e951a0640b8d6c8cf3078c0f086c90d9e183c18c811282a332c40ed81508cd30b444bc415182361fca0a5c32b0ee21db43f78723102e14c40b1847d0cc501ae0a584a700d5052e334815100de01ac0a581510bb61b2436086cf127628fc33c86811a5a19d45168625149628f446a8433130628ea340c15100d60d8c340814514651a060a8806b06ce28b408f8345040e052c2ed88d7197a13a451d4679829617642eb811d1a5105460a8866980d6128c5224665859a055a187c6e112fd05460a585d92172176c51e89db1dca0e820a5cd8f148d02f635585ca80d701ac25280bc80d729245228151017a362451f811d0dca14642ec85db0bae1b242e786cf1456216c42e8a3d076a159c1878a330c7e19a41a789db02962664760806b14722354498869b07be1f9c3fa91990d02292c67d8a4282971b3c42d85d90bae21742b3830f146628ac2ed8a3d01ae0ed437284ed10ae28e40c2882f02961992334c6cf10b617642eb885d0ace0c3c519863f14560ed42ed8a3d0dca146436486c10b9e19a47608a390cf2292c3148e650d5a290c26987fb147519e630986788cd31b3c42d85d90bae21742b3830f14661b944cc90950fd619a4332c4a114810c3e1ae8d1a82a3054452241d588b6183a0a8ca2d061e02f46c48a3f0bb2176c2eb811d0d9e05441a289c91b8e4314515885d147a0afc430856705ae28e40ea87af148628ec26a84bd0856253a0eaca390c2e292c4b884eb0cfa41c40ea913482a3199405e8d89147e0c3c08e86170bb628f40a88a330c7e28ec21584808d370824219853482a3216c2ec85d710ba159c2ed86cf02a20d8419f88610c060b5c76287af07f6039c7d446659b1228fc18785db0cca1a6c5198f5f0c7e120451d4665947e1a6c37285d90bb6175c08e86c91456216c42e8a3d0ace3d7c3328a3b09d21204296863d0fce29043d28abd1112290a332c69b18ce13ac65c895512e10c3e05e8d89147e04743328a2d0bb2175c36486cf061e0d144e490c51b8e177442e89991016159c7a08edb1722061451c430f861e266430b86e50d764252187c5d90bae1b24367815106c20cfc6e382bf1332185c3728121212a1fac42e876b0ace3d041874665945a1b9430b869b13b6266484a86650d771fac4d28a328ccb185c37285d7023a1b2409090950fd6216c42e876b1036426c3328f4104b60c4234dc35513b502f605e893a824f1b743098dbe817b292405e87cf1b1e047436485cf0d9e049c1a2835706a2291c5198a2b10b6217451f8a2d0bb6373c1da909b147a28ec51c8d1f059a147c06b813f02b60cf4520822f0c7a42cc52586dd09ea0f4c3fd820514862354282918a87a70ed436e861309ea19f48cc86bb104a1d54397869b06fe0a82093c7cf017a3624093811d0bae462c28485ca824f1f3c05e8d890bb604741e98ec1216628fc65b85cf1496184c46a8a3d0a3e049c33cc6dd145628e451983b50cfa18fc4ac412786b6184c08e85cf147a28ec28f842f1f6218c4301903b0dba28ac520812714710f4e3e780bd216628b451f83d31496235410286dd023e31dc624441b8d6a201c83840bd823a1b243678d890bb619e405e880d068a106c6e38a2b10ba266451e909b076a035c0ff851f0c520b3468f903b0c1e04fc0f58a41088e3c848bc8a391af21f4a406c6791b12203442a89988ff7147c25e86810ff521562ed8a3f023625ca406cd890cf202f443189990f9e28fc36788552316140c08e81ff0236176436486cf10ba203484d835b0c520b3485c860f0686056c7f948639b12176c51f89990236218c4b9c1ff145628f451983b501ae147c0a281630e361db4381832b0302061415f8f211471218e65b835b0d9e215451f811d03fe046c406c6c90d9e217484d86291a3e0b3409f815b0c1e058c5208447130902f64cc8981026e124433c87cf1b12176c2eb880d06e202f48c5850307f639f4073ca3d14760f8452140bd901a0dc451f8cb7130204dc2488c27185207fc6c485db023a1b24515885b10ba28f45168a3311aa035c84d8617028a3ac40b180e71cfe180c38d8a3901d21c0c6f4818100d202f41c8480d826e124433c87cf1b12047440689812316140c2eb85db07f61b2442d885d147a28b451d8a4321360f847a08e8a901b26046c48a2d11aa1b242eb811d10b6217484d85db147a147c4aa8a3901ce051c62446799b1217642eb811d0d921b3c33c8863068a106c515885b10ba266451f8a4b076a426c30986dd1a3e056c520863d1019218e4cc89730d9204746c485d70bb219e443186cf10aa07fc08e8a4b147e1b7408d861318ee))) (q (q (ReplayFast.packedGroup 6 0x1bc64f82071fe633f466987eb10361fa440387ed0b9a40041a2835b1a3640b437286c90d820ab42e08e9b0d5a18448b3901714f93a6e0e386ab1d3629ea816c35b1a3633f41a280971bc6408c813ca83019603b2811c2ad19de29da800d1651b113fce04f8c45068a01bc64f82071eca1b9436486c11fe60d6c4708c531972334c3f5881b0b824004356861122ce23f480bc6370c021d22800c1c70d5623ec74dc617023e3aaa629c2070dca241c47b8615062213bc74d8c529fe701bc64f8f65133b23b465c9164924b134c4ce8924988b3d940378c9f012e31147f9835b1a3630e66f48cfd040e32ec61c84f116013fce622806f1eca327c6c48cfd22c9311603780971eca327c622835b10c732e44708207118a218c61c4c4580de3d941a28c9f11da31144814fa997de00b27b2c09f00de41f42df806f20fa176c04b890504122a2c8a68b4316161b8427787129e83081c37084ef150a2c5c29987eb0fce1f243d28889166a064426884471646047c30d84829e770ed43fa8ae30c822cb2389c7130a653b9603789049d8b129463f4ec1893229f2758cd691ba93a2e24c88fc9cfb04442344e5b91c224141ab88bc9b1336245704deb825e0c8a6f4c9b7055a267a6f3c6c90d9e028e16480a30719378e5a082ad150d376e0ad84a89b7f241445e8d8f86a223b26c4c2ad14d9246e30a861712351aee476890711f61aec4624cb183c214ea5f2ccb117c935e635d8a7a9a770784289853a9a531b8c4814d1b954e0ab45334cfd887210f458449498c7a2522673ca7d11f932e6658890298ff31fc4804b2b887a2f9253eca7d055a2caa658c43711ed31fe63f8b38993f25ac67e88bc98ff0ab45404c719ad2004c05f8c4982ba120261ac019004a02fa51ec6cf10660cfc51e909a8027004c64f4c2982560722613c6dd1679307e0258236939713cc4e54c058542099414a497d831e25f41c64bff8aee170a5fac629059a0c725f7c6d70daa04245f04bdf8dae1b544bf8b15213d2e461308371029e0d0a5c0c33f04c20d0a58ac08f12fd01566268263029e0152563c9b515e60e7459e4abd89b62c12523c899112a10dc43f4a438d92134426784670d560c84520c107026928f601582e294472a8454a8aa310422a7a2acc3c50ab2282606e8424931f2a9c57a8395136d253e4c781db028e253c56349c98dca2ce24d2c94712ca25844ad8967076a234a4cdd1bd12d519e6169867880ab015415749858406081c49649838bba45c24c0c51d1bb525fe2d6827c92f72c7c2708b3092e7008c171497194462a9a4acc11b164125565a089b7073a2bd24a7cbff028e2caa494c94b125a0e8c4b74685954a2cf44da89690d0a2cc2419c5dd1065234e31e87fa91a321b444f8357108d214e111856705b24322396c96903fe26d238ccb150e322c4c2168b068e3310c421b8afe8bc313ec2738b668ab315642f042af8dae1b2436a86c1055d19962d583fe89732ce45848ce71681120636b86d5073f021404181fa831b1c64469842b11a1027e0c68cb700da027a157c58704910636038809e80cb120447d405b841604bc1b281cd00ca016c0c5818d005a088c18d409f813e01ac39687d0814707ac19f409f9b12028c035809f00de1d62051c09f1bce028c1cf820d0bae176c03582af054624a40378a0318462804215876282a3225c440842b1109028e6f385d90bb601ac15782a3013e0474367872d0e7220dc4c98a0310a6426c0518c2302a20d141ab881d0cca279a051c11b03fe0a8c8c5850309a6280450480a3030e0f840d887250faa12e424c8a0691af175c13b8279011e378a432c041018a215e01181348ec71d8c77d82831da1202e43083208e5b01bc04f468582321cb2298c6171d2512fe1e383c5112625ec43e43118dba13bc85742af855e363c54142af950a379c04f82af133e0c44540839f8a12462a188ca7714f6081c2ed8a790856334c3f387d50fd61c7c08e84e90622299c1ab811f02c90c4643488672136176c53c86c11d8218a45378e65097a29fa157c1ff0bb601ac08e886710d229e453b909b01460abc540918b09a6140c53d8a7f0236061c1f081b10e4a1f5425e880f14de1abc35a885714ce0d5c1cf861706210abe051886910ce426c2ed8a7903fe10ac2788cd318721fa4533905910ae307c537426783c6219204fc06b013e06be45e82a5128d027e04f806b1bce0a9a04fc06b023a1b242e782a70bb646ec133853114f2219c434909b035e0abc372869b12621fa482c84bf14ce215c5378a7707be027c1f08a7f19f630d44cf44bf8dca173c2ed8a7912620f7c21986c9180a267c67d8a7f07c229da0d7c86710d2426c2ed8a79019a081436486c10d0a299c3148a77085e027c0d78bef133d06be43388692136215c53783b10c5229dc2ed8a790a3e1b242e78399030a29ec08d81af0e4a1dd43d287d50e0612fc20f814714fe0f7c53e850308b61322342c6852166267a342ca77013e0b9c0cf839f0232030c09b8dea8a632374133c06b23760a9c08e86c90d820a9441e883f213614c4480868511c218a442b88f11016099c46b8bef1189235e47b806b033e0e6406180a31c291a1634290b311891a1608c839f033e0b9c09b819f11ee030c0518dea8a63047403582a5107a0a9c41f909b0bb623e436786d70daa1a14360853111c2) (ReplayFast.packedGroup 6 0x16f44bc82af20c207f4496895f12de14e427d8ae28e6730d4009803d017e009c2df80850bae23648e885db20ae35a404b86c90b9e081439985bd12f20abc8308539099e1f3c4d5899f1376269c4d989a9135a0ed436e863f09c61fea3e7cae316661f3c5864b3389f6139427b8b9695c723cc4c78ae3117710bc45d4ae39ed20a5c7a448bb961a22ec575498f96321b7458c90bd15d923ce5438a6f11771b7485e4733812e0854240813f16262c1c54089b515e6147c06683b5030a1ccc2e6842f01d9011604f80eb00de30d401e80bf004e16fc46c8d690d02176c2eb809713722c2c545896d1686080427d85bd12f22a145718af7162e0ed40a28185073a147c0224681813e1a042df80ea8f8f1b5c36a84811a1d1a0603786811cb6019404f86c90d82173c4808905117a423448387c7093214ec14981e1071e22ec47e48c991ee13ec46248bf91fe061c46247c7812e22f448386dd211a173c26982930932144c62f87c711771b7428e863d028e059c38d919911e11a06340809f01d6175c04b806f186a35a446c803d017e009c2de89791b7e241424c8c7103fa241c36e86bb116622fc8bb88ba8f8f23cc85e88c88d030194037890081d701940378ec50d020194037809f0d821f1c05d80b320fa3dd463f8c9f041e42cc29d81c7131e03ac7608de30dba2ccc57e8d1a9667218c5788577068a0d6c1908d8915730afc0a291431841263e3e386c100de019404f8c7f0d02083c29d81c72166327c83e898f0c6a238448d89030bd22ae475a498f920e263c64f41b1885e2e2209ecec106ae08146f4811902ca1c6c38e87cb20b206c429d849903c204f467341b189a6140c0d8818716653b06156843b14ed02b60a28b4901592366364803d017e021c82d468180de1a040328ec48d03019403787c718fe42cc0378c9f20a21a040328c7f11b2346c102907d1bc61b7457ecec1164123660378c9f20fa41443408d1b040a019463f87738dc6424a340d0510f8e01bc032809f18fe327c7ba80b301761b24431834506b60a4c5788d8922a615dc360907d0c7e0ecc10785cf0d02378c36e87f70a762bf424c81c719ce0c8428e82bf0ee51a0631f83b30b9e1b8c1568de314de19f45ca88d91b861fd434050518f8e01bc032809f18fe327c83e90510d8241f448388e10c2a083c31a853b1fa23c7c0e39089860e3aaa828c907131f3dd405980bb10c60d141ad8af10aee23b431f820f0d8214ec0e38321057e30843b688171ada23ea4a7c3711d351f1e04f806f00ca41f482890892122346c64f80971bd2046484a8b0906ae31fc1498b210c2e13dc24c8ce7129e1f1c4c78c5f2011425604f806f00ca41f48289089193e424468d8c7f0dc60814849cb951d831f4c7605091813e01bc032907d20a2422463f8d29193e23848468e8b91f61f4c7455089812e1b247ba8c7f193e30d46b4803d017e4244044808517f6168c2e089791b1205141a882052112059c371871d1bd22ccc5848b2120b2061c2729106a123327c8468d291eea30d46b4803d0b4617044bc8d8f211223b24bcc35b18a208f42b382cd12f142260a2908902cd42360ff88c4a11318fc38d87230eda207c6108663057e1844842c1350641420e40b8a5c9af30ab46f18d791bd1418601e849918e141460379050a0b702141c75051807a02fc04480831ecb2bc42128bd695e3168c2e145358fea12e68cc867b15e1019625c85db00ca410c1048f650dca025c29a87ed0b9a4112826c96f06ae2aaa822c20901da03340658a78a08710e481ac43315fd40be4d1905f152940b65868b1911122cda811cad514da2b5c4448adca02f1b5c36486d50322133c0e281fa9a1b1b944cf8a87149a299a032c4b90bb601bc685806492f304d418d406580e201bc04f806512f202ec0598c4d097217642eb86cf1d3620cc41f90ca92f3019425c8f6500de027c4bc8e5b1a1925e629482150bb61b9474d803d1bce02fc240815b11ba231447c88bd11fa23c41da80d7030a1ca2032c06f0972176c685897906c20d941a28f6500de23b447b88e10c7e0192686c5bf1a1a1b9448388c5149a2382622c8dd11f223dc44488fe92f3311404f8979016602ec25c85d90bae01bc367805f0b7a20f441f8b9186e22e4401682d90acd31167b2806f06b630e2477c02d0ace0b4c095818b06421844300866322ce044c31f815511dd30e645e916511d925e6294806f042a0d147b2803d017e120409f9159117917765ca8b208ab70afc160897911e112e60388f6500de027c3678c9f1eea081c6228c4d0ab6405c68d8357187202ec0598cfd19a645943f587e91b12206c40385dd1066053c0168341067e08f416a900119fa14a46f190230972409e1cb8af49873025c61c5017989a327c1038f750a521b5c36a86cf04c63a6c01e8983016602140418cfd042a334c0fd87eb027e0cdc38f8161022a0c6a2adcc45189a01bc7ba8c9f1eca027c367855b017602cc43188e11cb6314c74d8833029e0d0411e90018b463fce2e0856690c7313436789831d35156e622806f193e3d942948097042a218c3678e9b0bba31347ba86e50d92173c6f38d69007a00b404480850902056c673863d118a237465c88f1076a09742ad844709a223fa74dc26300a20aba622c06f193e081c7b280971fe633f466987ed0b9a409c04f8c451eca)) (q (ReplayFast.packedGroup 6 0x41f40d98e5b0ab631fc3ee88e1120e075c4788397120e23fc30a88f709c61d742f48af10aee3f420ebc045015a01bc04f907d0366396c2ad8c7f041e327c47081d701d63dd436b86c90daa063c8a98271071a072411082d52231156e4708c53193d075e48386c90c7e297440b876d0ab630820d9c06f013e02b464f8f7520fa011414a822103ae170420d80eb036631fc10790730a122c540e7441b8dae1b2436a86c106b62fd4800858718a106ce10385191a523dd436486c10b9e0ecc31f81b3121e106c31486691cca1ab449288f4883712dc653916483af027c056804500de327c83e81d718fe106c29ac20f013e01142d182950dae1b2436a835b1b9e09f458a808b03f630dc18e833718a1106e03780ad013e41f464f804503ae31fc3ee820f120e34a42e780eb1b1e0ecc31f829911f623fc6b6851b0a6a205a14cc6c912fa3a6a0ebc903120e1b244ce8dcf11e219f41d882950442075c2a78af083af081c28c85a31a523dd42e78c51047a159c2bb88f717ca32e462d8311022a1f9c4a9865d0fe906ce47b843722c904f682f8684815b02b4022806f013e1b0483e8f75193e075c0d9841b1a360a6409b8b211bd21aec08c8b09013a04f46f846bb86ae31fc4e490f4853301bc64f81d7013e01140568f750366106c68d8de9023204dc1568a771d8202746f841b380de327c0eb907d015a01140d98d1b0532378c30a8de9026e18d4590885916110a6683e8d1b055a378c6f48615026e18d45ca885914ed06ce1ad8de70366378c4aa8de915ea01bc83e82050dba2a0c14c87790e561aec27d8b088d7706148c68b088d0b1b7441c41b386b6379c102806f20fa173c37182ad1bc637a45378b9509f2046c0c2839d1b4e06cc15f87252076260467341d780de027c02280ad1eea075c20d8c9f11c2396c846907d1a523a2c462907d1a5231fc87a88fa88371b3c1ad82951b8e379c2d185c104fa0054011897883af01bc64f907d015a241c3428e5b11c2240c30a908d1a52231408c83a31192075c0d981db02c633ac20d871c8d0b01bc462806f06b6379c478818b211a41f4694818511ba1a1414c87790e5623240d94299830a19f41d885cf0d9e1fe41c282bf053240ec19f8ce7027e147431e90468d0b01bc08d88fa8cf30e143ba88252326134c2738bbe831723141ce88f0830f1db43ba916d052e0e12056c0ad00de41f464f80eb0316061c102814506a21b246f48b091642027427b811b02c61c6c38e876d20b2308488382bf030206141c68af4830f37a415686e3040a05141a886c90d8219e453b8b95013a13dc08d81631e961c7430890590d5a441c281818714fd19e61a88d78831701bc056907d1a5203ac64f835103161aec462908d028a0d441d986c90d8223ec08d81631e961c6c308876d0d5a45b4281829d117e23fc28d8702831701bc46e40ad9d360d14037907d18fe327c4c280eb0dca459405685e919fa240a075cd8911d90116038804480ab0e541cb89ba809b138c5a3404580aa1b2402280eb0bae176c04f9057009a062c2df85cf12da0a4c86e915309a612644b7895f0dba2692032c06f11790156364804501d6175c2ed809f20ae01340c585bf041e02cc05d806f00ca0a4c86e915309a606fc0e386790f8e04fc0a9815b201a1c0462d8685040a1c3c39087cf068a234402a47cf8dba059c38d871d0e461f54403881f14461854399c8db14b91c8645188a7029d1c3e44f889d029d1a1641e883f029d19e636b86d52095062e28290b080cb0114026820f013e02cc05d80eb0bb617642eb809700de1b5c36486d5052616f486e867f22a6253c74d84d3037e071c1a2904b01c61f1c24c813f02ba00ac0148bef06421844032820502ce1c6c38e87210e461e9440385cd103e062c16986dd18210b4e5868b19150e10bc816418b95162c2c076842f162d019648289070dba23bc40c88070d2e19f4478404d813e03ac2df8065013e011444b818b016602ec44a814f05a62cec07585d70bb6415c2ec86c90b9e1b3c14985bd22a6426c51e8b9104c201346999017184e2c1c5898a81167a2cc45948af3076a138c46942d386b6218a0c5c065013e011444b80eb0bae176c82b80b301761b242df85bd129e3a6c02f8895213600b4095818b05a60c8430084d10cf2142c0e64681819a032c544450f807a02fa022c0eb013e16fc0378d69008a375434080eb0bb6143c4af8961125210bc2a48e8c8a1f027c07585db0d0201140378d691baa1ccc61a80970d920814287884b1356267c4dd89a3135a10bc06586dd0c2a0a4c2de909b201a03b4042870f071e201c4d4867d072e1a62287c681040a027c07585db008a01bc6b48dd50e6630d404b86c90a1e407c468904d06ae1b7454d84fb052616f485e909b152a0b5c1c5450f80ca03ac2ed804500de35a46ea85d720ae1b24360868509a61c4429d849903c21524267846516662c14580850f16051c4658384fb16791a1603780eb0bb61a04022809f1ad237543998205012e1b24149803d017e02141c788f3131e22ec065820501da1c4438f87ce83732cf455283a302321a140dc872b1056431c838819b0cfa2bca3e7c54902c91cce4dc8b0b12da2d0c554811907462c5c2178e8c808b01bc34080eb00ca027c0228c35002600f405f80270b7e175c46c91d10bb635a404b873312d2) (ReplayFast.packedGroup 6 0x176c442841b1101060e04f8045015a033c13d81d70b7a08d407686dd03fe176c2eb85cf052a0a6413e8015004625e40c183b50196061c28f841b15d62dec56a41878dba2b5c5768aff0cfa061c27d88250d39060e14c81ff0bb629bc53c8a6d070a0ec40c2851f019a051439840ed8bb61b241ce8295204a03b44428881097e027421783e11c7903b614a8221073a0b9c0ff85db0bb2175c2e782990ace29bc13e8aed10f621dc57585ef01960054011851f013a10bc4bc8e031c8a2b4c2b780ed06a2060c38643858bb60a541328299070a29cc20d8a70846b16f445385d90bae228c2b385ef150e229445085db16320b9c13f824b052a409414c8b0d12fe02742178015003a008c7228e031c7a25e42b7822707c62b9415787450e6e08d4708441b813a10bc71841d784f601bc0eb836f11c2046420d448384420a5220dc91b03650fae05685bd013d0dbe48383a311c1075e13d80cf015a0114037809f0b7a0dbc36e81d7107e20f42ed86c9052a0994812829911e22c5433c42998bb2175c36486c10532159a0ebc6dd03fe176c2ec85d70d92173c0c581d7107a237447c883f11da159c1da80d70a3e377445f88ff0cf6294a1b7c06f120d0a666ee82d11a760e3213dc0ad0bb62c5c77282bd168609ec55483a30bb62c5c15e804505310af62178b0a84f702b42ed8b17113e011413d82999c620274585427b913a176c04f86c9073a0a5457b85bd1616409484d809d1bba38f41f08b3483730d5c31e814716d106ce09b86351d2504f641a8748819f06cc4b4806f015a176c06786c9027a06cc59d8c27154a2cf430a820506ae26d408c8c771652085436b86d50ed22b7c0ad8711160e02740dc8665012202340fd41b38d9201bc05685db019e04f42e781b30dca09ec4b78961125a252c06684330c2a1c9c3ec905d12b61f9c4b387a50336107c1ef90c68473012c11c427b80de02b42ed80cf036609ec14c89a30c2a26ac09b86350a9214542778eb2853302b42ed80cf0d9201bc09e85cf036609ec37289850d0a0a641ab8a9d205e24c41ef8a9b07c22a8c0cd90c6853301bc05685db019e04f40d9898504f61a143f685cd0dca343452680cb153a10cc54d809d01d909ee55589bb19762c920d9c985155225b44dc8b43229e0dba09ec9011cb62314483890514622382067c13d12d209ec09e8b3d015a176c34081b3184e027c02280cf0b9e1b3c1028af3136a2c4c1d8839d030a19f428f8a5315be0d6c89087250e224634583413d813e011405681b304f6033c2ed813d12de2584496895b0866439209ec98503661b9428c809f008a02b413d80cf0bb617642eb85cf057a04f420d834506a20fac6289043045e120c66989a90fce466431e89b120760a643a4448381961a143f3875318090fae4d383eb0d09106e04f80ad130a04f42ed85d90bae173c367841b06b6371c8219159027e347c241884b2195120e06586e50d0a13cc3f5871f0e26059404e81a713962baa20dc3b50dca146420d89a9134e26b433e863f20aa1a6a20dc6850fce0fac0c38aed086645921f5d05f15a504f64cf813d14dd0af628c85db0bb2175c3678b1915f226ec06684330d360ec40c287290fce2cbc381813f028a2b9424b835b20760a662de8860819f176c2ec85d70d92075c14a85bd04420a64613889715be159c31f8ddd05a20e340c08969167a0ecc36485cf040a05145408b3116261dac28d80ce85331b944c290430532457429987e70f4a2584423895f128e159c4448ddd12cd0a6666991650fce1e9443a90231bba159a13dc06f12020a640d9809f05ce02b42ed806f130a22f437285e304fe092c483818b118a237415e88f911e21a1427983b50eae035c0c2867d0fce20bc3af91350eea061c0a0827b0ff10a660d980ad0bb601bc0eb89011a1630e20ebc35b1bcd06ce05685db16763b944dc8b430366075c8a687d883af417c57b41b3967626e45a184f3113a227c04f85db0bb2175c02286c90b7a410c5858567013a37742888e42815b0114037809f015a41f464f81b303ae142436786e519fa0a6468d835707d6365459043eb86ae081467e8cd30fd61f2437282ad172a29dc30b811f0fa613a44e08a7d090604fc223849685333dd414a82210836459407541d7836601bc64f907d03ae0a6468d83eb1bc61b741028afc8a6b051c5a4916687d7346c102877320f90a6605681d7041e027c02286d70daa14d414a85a3053209f458a801d0046022c0fd849902b9075e03780ad193e06cc83e8c7f03ae378c2ad8d1b12e20fac813891916410fae03780ad193e06cc2ad8d1b18fe41f402281d71bc625c440680eb0d92063c1c682d50cba0fac0e8465d80de02b464f81b30ab6346c63f907d03ae378c4b886150dca081426990af0fd61fa440d88070e65156e037809f015a011483e8c9f036631fc0eb855b052a413c2d1827d01163d922adc0ad00de327c83e81b3040a1b240c78dcf071a03ac4cd8ab883af081421e8de319a61fac3f4881b100e156c68d835703ad156e102843d19a61fa440387eb10361f9c15686e50a321b242e78b2b22ca03ac6e78a6f233219740ebcd9f172906ce04f80ad008a01bc0eb81b30a1331fc10790730a12073c58a8294836701bc481806f11ee01bc83e81b31cb6327c69488e1086e365447d41d780de240c02280ad00de))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c36a815b09861d22150c019004a031214cc9b5163e25a44bd8feb023609ee75684731d3109764b58959136d08d620682018aea2eb20edc1090641075e082813483731b04367862d0ce906761ad8dc71b51065e1ad8dc702b62f3c68f8c96831706740fd41879e16065c790416982d210442038fb882d33f242028fbe829319f40c2814882c3025c14a414987021a72076c4bd1669033e2c18c1e819b10347d3404580e20112056c6cf092d02760c589068133378c1d18de880cb1b5c36a85ad04fa2c5404581fa809b0cac0ed8382808b011404f80ad0bb6019404c85bf013a01344b7896d12c2211c36e85bd21ba19fc26980cd1296061c0b4895b072e1a7c415877f12be12f44b340cd8bb62584066851f0b7e25bc36e8847041e17642eb86d70d921b542e78295090609942b3866912b609f458a83b10cfa126400e8023011611940fd815d18a20b3411785f70c221a5c41287530fea0a844a4404d813a01940568099013e16fc2ed85d7008a081433f83fb02c2033c0268b0d16162a6c58086dd0fa61264581404d8c6a052402680ec819f05840328099041e0114067404d840a06e4217804d0c2a3fec723840d1fc501360268a6683731b7454e8b0f0fa606ce24c8b1081db2aac58c8b2501da2cda0a4c63516862c5c15e8aa916462cd430d814882c3019404c80ad21ba134c33f809f0b7a027410285bf0bb617642eb80450d92120c0d981b911022c3436e816083731b2404f80ad0bae17642ed8065013202742de867f21ba134c022848303660fec10285bf03721b740b08563110a222c4498701085e184c0a4416189060a5410785d90bae1b5c36486d50b9e159c334827d162a0074011808b1e9e12640fd811508ca04fc0ae82cd02c217dc38d871d0c22201c34b86b70d6a12e20dccb19114e0b4c59b85670f4e19a43eb84bd15f106ce44f8b17057a2c2c5428b350ace222433487a71be62bda026ca95009a2a8a0a4c3e11ff503b621783e10c2e3fea04ec065015a026404f85bf0bb617642eb806f0d92241c47c883f120a23dc41e86dd0b7a437433f856709a623ec47f86130cf61a5c415877f097a027447840cf831e061c0e4801b005604e204ec669030d026604f8065015a176c2ec85d70d9216fc2de81b3013225bc4b68961108e1b74422894712d2257c2b38209208613bc29987e70f4a2224877896707be075a04cc1b3013e02b42de85bf00ca176c2ec85d7008a1b2410280991676225c44a8b3d184e2c1c5408b130ace10bc04e8aa5030e18540dc8af316520e5c33e869910561eb444490ef16620f7c22d89a0813b2c4c28f8c270d921b3c334829515e6409458a809d06b60b3468f831d20361804268850a813b173c74d8adf068a052204cc1b3040a027c05685bf00ca176c8218099013a1b9466987eb0fce1fa43e4881b0f4a201c1008187019e03b454d8a9509de19f43aa869681db0d5c1028cd30fd2201c3f5881b0dca03b42bd839715d5033e0678aaa84032344453886d19de220204cc09f036602b42ed8065208608142de85d90bae011436782e7052a120c812820119a645943f587ed0e3e173411a897f00ea009c2b3904501320d6c1668d1f21b20c6a04cc5ef040a334c3f387a522ca1b9436485cf1d36408c437887315aa2b5c1a289a1013224c48ac88610dfa10347be42358d9219a46e788752135080604f80ad0bb601940228295204a099424181b32086146410285bd0b7e17642eb86c90b9e227c5a18b1715162c2c54285670dc213bc334853315ee1f9c33e87530f4a0a84444822f166a31444d0845b1e7506ce03781b31179075e4d0845b095106ce04f80ad0b7a01942ed85d90bae01bc364890111ba23e441f8905107a081c6858cd30ace1f9c3d28c4521de0f7c4d0844708b6097447e4187813e02b42de80650bb2175c02286c9031e0e34241856705ae253a0c1c4f5163d03b61028cad19a5033e37286c90b9e0b4c58c819112620f7c26884cf088e134c592861719fd02761028065015a176c36485cf167645345a18b1715162c2c04e86e109de0f7c89e8532813b2cec8a68b4315523d045854065813e01942df80ac80cb02b42ed8045013a01940678961125a24a420d895e819f019404e80cf015a176c022809f0d9e16f44b7896d12c2147c066892d0402211c0c3895b18ba19f40c2818306b64484076418392de19f449686dd0b9e060a0c3c4830531060e07691990c7e255a076c96f0dba209434e84fb12bd0196032809d815a176c037809d01da23144dc89bb135a268c4d58615085e04dc31a85491d5503b604e80cf015a176c2ec85d7008a027c2e786cf0b7a03b410289b9109226ec425899f135a26ac2b380cb0a3e060c1a28e9b1a3e098c6f3813f02b608bc4d489b10c7a0f4c4d741838b7a08142ed89ad0a3e26ec36e884b1092175c2e78295053225fc4d48015004625e44d381498c7e05148cc814881db01bc462809d815a176c022827b03ae03b40c18357153a2a6c04e842f0c6a32520c1c0ad07d609ec0c186dd01da075c0ff85db0bb2175c02286c9030e185408c83a30365061e54e886d10d62a6c2b3809d09f610bc7128e43217a0dc454a82d7071a066c289418381da075c05685db008a2aac58c8119161a027421781371be103b60eb827b019e02b4022809f0b7a08d407684830306) (q (ReplayFast.packedGroup 6 0x147c3ec480b879a1e143fdc7b30fb11fe603d83ee8fdb06a427f47dd8a36147407c84528fb317a421f47d3820e00b2262c4c51ae11f3e28f85190f9d131664c851f0a321314609841301d21f3e3cd87570881131664c85750a3e1464262879b0eba1e143d9844105660ad45d644c5807e2f1c28b8411080a377c6d581c71946169c0449057098a02fc06e80f102e2351a3e4c4450f6b1ed439f475d8a3e14643ae43a98aea0ea23e3c6e70a6509b62a590b88437086c13647ad8772192436c47878b6e432a3bfc09315311de608e85ec8587005c1614777a02609223b9c773061a0bdc73747739ca60be476f476b8c261dda304c6090c0a1b623b4cb5b155a18545ac475d8f3610fc3abc7b50f0d1d562ff85fd0db11d4e32286430acd1d462dc8ff28b6b1bbc2da86430c4a19d23a3c5db0e6f1bac2f6446188c213422e9c5d3141917762ee88fa8e67346c47045d393c20ab446743c387863f9c2e94731849a0964799472d872e2bba2e2c57714d217121e1c3c31fd91ca60f281ed01721d1c614813101b51c9e8598923086e242a0e5c1cb00211c9637785ec8e43277c3a385148e3b024c827916f00591c4e4d68aed073a2c62388c99319ba284236ac6e70dc22d0220dc41b14151aee23f869a8d3f08440979183039119a61389080897f071c25f461d840a42322f5c6e31391173e3438bfa8b17193468f455986a2308222fc6531a650c56346866883b71a1c67d41b98ca62f3a0aac15508bd020628f8080822f2804585835912bd028603681db014206e436086ab231212a431481170b821b243678315052a120c3c08267092e0f1c38984b7204a133a18ac1170b7e018c02c806d014203bc07880b10172130c18d855907a5076e050811706460c7408282230b7e018c036813520de156406d4117814206e404f4111882e104471240a1814216fc036806f0142120436781110c5a1aac8c58314822302842dd88d700de018c03685db0bb2175c36b86c90daa1b0436786ad013e128c24f81170f0204442838747062604ac232860f00d61d8c0a8907702831ce443341118d921b0435681110a1a2f242608023026a01ac41b81db0281045e04f835f093e1b0425186c90d5a01bc031805900da120436b86d501de03c42c58117037e2fbc8a5458b80c6016403680f1018a0eac62444c3807e3582240c051048911de3f087868703102c71e428989ca13c45c941db8702076c34f82891c0a11cc70541db85220a1c70c84731c35062e2ba803b19ad05067e981411f7a11dc74440a182fe076c03180a104261b0425190b30a76140c355806f00b209143678375185a1b5c24080dd084a35840c5809106420cc42c5448197ae360c1338bdf052910c670184051c010e061c086ba8787402c23a8eb487030a1c1488e1682cf00ec62c41438286130c72e414388e611fc72b414188e611fc74741178dae1b543678321203a050c6b0849f06be06f48a540a182fe01bc36783c3014218b418a40a183b6099c3c0806302fe1b2436080a1093e1564388848307021704356850d02820a545218117209e0b4425b414183b61c44241878104ce15641c086c90d821ab4050850d0b820d7c24f817f00de1b3c0a080dd084a12dc260860e82833c8436486c10d5a134c1a285cf0e3a0b4c20d871902cd045e14a902514861432050c3c303b6099c3c0806300b205fc03786c90d82173c3678375185a0d0c111831305960b343a386ad09a615640168075013e170480084b70af2028438c83a081430b4c49b82bd0282264c5008117014237c21e1c05900de091215eca17086210dc1e141db80de03c4077803d02fe1b040ed84a30a7642cc28183750d5635840c58321066212020edc05902fe0af4316849f06be17ac0ae810103b517ae07884810dae03bc36a81fb057a18b402c803d02fe15641e985ea857b01bc07780f100b209140bf83751bb61b3c1ba83150d921b041a182cd057a1ab22f5c3210376358212ec11b07c2112475142438b0a090a0b3c52f0fd6059c2f5825c82cf1dbc38f825502ce255c8be896482cf059c0a2814715b50976570896b04ba1ea21c0c20d0702073a136c59f0ea209b215ec3750d9e050c30e84a9057a39f218ac31502851c7649b89f513c2264c50689f91416280c1d981450dce061406b882e8e27421c73e831a8bd71b9c2f585328c3b0dd43a484a882870dd465584a88283278449b8993141a214442689f91416280c1da81850dce035c30e882f0e5205040a190d68e2301bc36f4431942a10c4509470f840e32f2386c20313251bf603f8cb48d773b2c1448dfc87d700641f546b786f607ba34fced91d9611cc769469b87ce15d401d91048d0b15c479346818556219a33cce7b1d0e11cc740465d81f211d4847461b87ce43443cd45cd8646075c18e459186460cbc19042458b0a09122bdc251007632ba2adc57f0a93094465745118be640ca284c50908fe11d47d945099f4611dc7ce44c388ea3c8a25fc04114810eae00b83aa897b17cc31144b99e12394c23b8f0e888f0aac4a3441b96720aac54043eb8052088c84241118d56143408884d1026a202a088c6ab0a1a134408381110641062e36b86d51ac20c841918bef06ea0b24198818a87a7088c7d443b1807211fc81943858c1a39f21c1c59112750e060e4812b1b710b4e4c2872c857b) (ReplayFast.packedGroup 6 0x2d2c281849b168a2d443098b4e8137146c28e8b8a805f169c2b3400387ea03e42b5809b000604ec1f28413082205c4044802f02ce11fc2b580030276022401785a702e62f540b582b3190e01040e38309017e03941eb41738cb232320b3c27f02e632340b38d3e82e7169c13f8bd502d6321c0b3c30902cd00be2b5851f0a3211cc4178451005e00ec01c87bd191a30643d981c70bd21e7c05f4171800604ec2d38c0702e230042398451042e1ef20b8c4c10e2a0054011808d01222eac28b817108ca11fc24a8bcb03f605cc3ec43e581f2000c09d85a707ca00ec01a856b0a3e14645e885e9087e1ecc3c283c907d211cc5ea8c8687cb03e42b5851f0a32202a001c56b0a3e1464202880b080a147c28d851900060fbc3fd879c850f00d425a87f8827715ac09d8bf9082600d42138757079904ee13f813b18f234c4208847906120f9209dc27f0ad6025c63c8d3100760c24417869b08fe114a04dc0f90ad6010c28b809b08261044202813b050e36845de83ed0aba16942d18445088212746ce847f0d5230ec36c849320f512762ae856b088a3674220847f1876071c25f907b093a1452220c56b08820f3c3c186f9101a35da222c82f088300ec63c43ed977a15ac28b85c70b961bac3498d31088217bc22286090c1636741f68cec888b15042228ccc8883171c28f84410bb617642a0885f05063332220c5cb0e6e171a143c5a70b8e1e4c2e5413b8a2e2fe45d58c070b4e171c2e586eb0d261a8c5f382870276110436c87f317b21116141806a888317bc302860718022f741f6c47305e6114431187c310210a1e3758bab0a2e147428c85d90db2193c1438429011a100438a8503180211cc5c642878a3e147428c83fb0a062dfa09dc3c52116159c5ec802504461c545e88bdd180200ec14386b68137010c07c851f0a3204ec222875d088210fc07285e30b8e360c2cd85a70ec2030c1f6809b084626f23b0c51b0a3242cc0ed8b6687db147c28d8bf907da1e7410bc761042d1d762b5851f0a361ec43d986f90f1e1e1440683cd20720f24001803508f211cc1f7875d0b8e114c5f987938e8e415a229cbf91b4236742298c3a8ebb169c6bb44458086147c28d85190b9617242cd85a70bc610fc3d886f90f1e20341f68d76884f147c28c85e901d211121fac3f517da1e6463643f581f215ac1fa827f18da349c184825b0f250fd602184270eba171c2e586eb07ea40a428f851b0a32415c0ed8b8687eb178c28f85190186039422287b10f1e1504663807f1aaa00f484e407f8a3e146c03f859f07e91d7628f851b0eb9109e021851f0a36109c3aec59b0b4e16a46aa8cc700fe0fd43ce87610eb9109e28f851b0a3a171c2e590b30186462c24c850316fa328c2ed84268c97171c2e585db0dd61a1c36c864b17b51e7e07284448f3715542e345698f661e72021c0f9008615a23ccc51f0a3217a41f980e90f9115a62b48d2687af147c28c85e904b60a2c1eb84448ad331b41848d6b0ad2096c1458793844e1cec37c875d901a353a1ebc7b5044d04ee28e851914a1010e07c804302760f5c2098411191a301c32cc03b1b0e20342a08799205633521ebc56907d21e0c37c880d07ad0fa63cd83c908f232321ebc75d18e504ee021856902760f5c2098035079a1e0c37c83e887af04ec02180f907ae11cc22887bd0ec20fa64068c7287af010c09d8bd10a9a15a428f851b190e2f5463c840518e620343c986f90f3e1e0c1f780030799085e4068bf28277010c07c854f0a9a15a401d882f0f9e1d74202813b06120c3410b816b9a622f5469c413b8276170413f875d080a15a401d882f0a9a147c28c83e702ce1cec3a1847f0df21edc4068bf30566071c28a853902d603942f4844482d7010428b80bf1ad202240418085026a2ef40b5413b8eba10142b4803b105e15343f285c902760fa406181c705660c3401d847f0cb20f5a1f4c569007620bc2a7854d18022fe438a84c1004611a209dc5e30ad200ec28f851901ca11143d887b90f661be43a28785101a0f3c23f8bf30ad200ec1f482e7061204ec61747e58eba101401d85690a3e146441280e50bd2096c22287b90f661edc3a2878510021f941e786170b3120962b4803b105e153c4128bf91b3a030c161850708d120962b4803b105e153c2a6882518022f9c2608309210e1dfc5e58bd9050e11fc0b3482597aa414c3d780c28ebb17a43ae47cf882603a43e747f98a3e146c3fc42179802085c5e542b398762f54623421786522fe2021c04301f105c628d851d0a322e2c24c8b92808715a4649803b105e20943e7875d19261e6c3c186f90f1a1d1428f851d042e313c0b8804307b236320b8c569007620bc6e68107007e2f143cd87890fc61e0c3c785530aa2147c28d85170a3220dc0168dd900ea0fbc6d28091011a11e427f8171033e290210bc2b3042d20de2a985510a9e147c28d803f020e421c01684c100ea0fbc6d2482588222092417c473105d20962098405104920be1e7906508a120962a68c0d1bb236945ea8dcc88a3146c28e85f308a12066044802c8fb3070c52044c5820e1b0a229c177097d03e63ec84c518aa146c28e8d710072104c20884051826377c6d585a717aa374c07c847508a61bfc3c483cf0aea32623ecc8190fb2379240ccde50f621be46c9880d8a3e147460e47d98a32))) (q (q (ReplayFast.packedGroup 6 0xa5404b812300fa33941bd82ef14d629941938d09063235bc2b985f5044e1cec3a6875f034a09a224ac0e91ab1122680a80d288ef26fc5ad84f316ad0ff66478d670aea00ec24a84770a46149c24482290e861e2c1e683fd096512562448d67181200cc23b857504521d0c3c58495115a322c6d14495892a378467c8dc908ea003a24ac47f08e61c14625447785163502220c4370f8d109e3708ca887ef0fdc73b84731ce50fde23f84751f110d2e0ca8112809b0d2c160863f0cfa420c3b6877500990fd60c8820f0a0a07321f6c4df10410f663eb87cc83c3083405c81ce8367426c2f641678e5241ba000c1670002147c28e81b282cf00040b340f9833203e20ecc03d103105c623b84fe815b1bbc375863080030004056866f03c205c4375861e82e30004056866f03b205c435386f483bb010c254417182e202b4000912d0aee1a948e041d982e202b400086f30dda14dc89683f717fd05c61f680ad07b2076428d85190a3a2e641a286c10d7e1284021898d070a05c20ecc3d90002184435c851b03b20774359851d0a320fb45cc84a116c226321f6c3d9015a1bb432b81e10c3e00021ecc0ad07b2146c28e851917321bc45ce43d9893202b4000851b0a3219bc5d241e1815a1b0435f80010c020784021844083c302b435e86c1000218040f084cd03da10a20f0c51d0a32078459485370159078605680010c021b0435f8043808610a2056c0ad084e00041fa86c907da14ec0f0844122661334300907900520f6425b44418a36147459343f5815a109c28e83ed231217b467343ed87da1aac00043ed8a3a0fb40568b2e87db109c056844107da1fdc28e89b087db00041fa865707b218c42fe86010bfe17bc226863505ce146c28b851d07da1b645e08bb501fe11643e28767058e0e745db44418a3602b428e8b5d00020fd432b83d90c6217f42ff8517092a176c36c81f71772110465184131755125661b80008927066c348838c87eb0fd4213c0ad0a3a146459443f5815a128c28e8b2c815b02b41fa84990a36146424f8ba487eb02b424c84a10002184435c851b03b207743598519131a0fd4574835116c10fd63088749070a40ec1a28b60815b02b41fa842709260fd405684270c8e1b1c0fb851700021d540f687010999109e0fb81f30a2e1b6424b84c708450fd624f86cf015a07cc24b845d000218041e380e101be037424c85db00021ae40ec81dd0d661464488842709420fd2213c5db0a320f6425b88b1087621021fac611115625dc016806916c20d6450a40ad8002184435c81d903ba1acc28c83f5093202b4250849f084a10a41e283f90d9e22ac4bb8b6f16c20d141ac835106ae28545738ab300d2260a056c49f093612641fa842700021464212903f085202b42a98565116218dc21d80a1108102b60008495015a180401744958d0e00040f584950d56133224dc001093e40fc61b445383c60722222c5530aca18c2220c7c107db0f641f644278bbe10a21fac51b0a32126424f903f08522a3c5d182ab008a2882017c3c50aee00ba1ecc577000103e60ca802c8003146c28c80f900022cc2021c1f3092d000600083d90086108c21286c903da1342021c3d90002108c00083d914120f1c07c80430a32176c1fa845b096e22c4420843b11550fd628e85191742147428c8a09123e10ec5af43e98d0e13421f2c19b21990f6607c81678a32147c58940f98946126428d851d164e126400080f90a3a0acc0b383e885671bb41f241678002059c1598d5508223682159c405080e35920b3c4a50932000407c82b307b2059a1f6c5db15e10ace07c82b3000214742118a090bb6245c21d8b8e87d32d8c5b2861316a50f962818cb10b9d0f6620884730826101423f8da117f230ec25f8d9c87af1a2c34785668007176c3e0400187ae1264000800301f214646ec8d6b082211e45ab43d78002147428c83d716be000c6ec84111ad50f5e28e8b0309460f6402180f90a3614741eb86f30dda0fa41f683e517390fb628e8613165d0fa628d851d17160f961fb85c287af147458d80010a76083c25284a307b2000c02180f90a3a0fa41eb89d309ee37621ebc53b03c6146c28e86130c2e0f5c4c483e513150f5e1e2851b0a3a0f5c1a2835906a222345508b2715b6281c1fb858b033a19442b343e988fa37621ecc00101f2147c28d851d0a322df45bf83d917062ddc3098b850dda0f9634386ac87b3147428c851f09462dfa1ebc6b903b207743598666813703742144001800603e404d84c100010ace28f851d0a322dfc251850316ee2e0c3098b848003147c28e8d8d1b9a35ac2b88473105e1144000879507b104ee2b8882e813704ec07c851f0a36147428c8b5d16fa2e6404d84a3173a184c30b8b9f158a0acc5cd843b123a03740508428856704ec28e851b0a3e2df481f808d042f169c200413b81f2169c09d83fb0802023428d85190932127c81f8b930a1a2d9c2858ba508522e8c30b843b0e4e02845644173812210020b8c35120762ba209dc49901f2000c0b384c1027611cc6e6413b827603e402180030b4e059c26083c50a2e14645ab88af082605c46e684510c961f1413f87451926351418483e682e314641db8bab1bae048c5d98bb515f60dec5db413b81f2000c2d3816720ae04ec2098c0c82d7005442b4167800635aa09dc51f0a32) (ReplayFast.packedGroup 6 0x10e41048cbe81f71b8442a40d78aea08a2015c4ad1761009e2c182388043135c5a3401b824e00ac0108027003603ec06b849a81f70f1450440d782a6225c28c812701f6229c43483b5078e22140a880d70322224c3d78821027e212c2698181040614bc3f3870303c2223c0a380fc83c30f1c3a484a10c7906460a98151110a225c09380fb114e21a4013855f09ae0f844448b470f4e1e9443e87d70fce097442590f9031e09e40f081911115097640786af0d4d06461e28fd9078e3fd4255815301f6229c2a88473089211d42868ffb111e3a845d4849f0575054e09380fb114e00ac00d83c5078e19644408893094a12644458a092166211c09a888f110a09744254127824e3dd209fc3c5078e0fa2093c0fb114e16fc40440fb82a6226c28280fb104a054207dc505112e22040a9889b024e212c07d880b11260f14412917f110903ee282869301f612ac28540fb824e212c449888b078a0f1c4d086c90a0a225c440851f10d220ec2118885027e03ec1048207107e03f6036884681f7035c2ea84ef0dc214641da83bb078e14cc3e787e70fd21e943fa8807083e160434b83e30be2186439a87c301f63f742068e4081f7121c22c80fb01fa1c0a09fc869024e212c1e283c713421b24211888501ae222c36683e510fa009c2af827d0322148c2828897110213bc37085190a3e0ed40108097038a071c2b180b9107e1f34104813f0a6642dc3f387e90e061e8c1bf84191ece11d473545638abe1a4c2a885ca82a71a4c2f181528a0b1a4c0a981271096222c440850511261a4c2b18551078a0f1c412888507c21264251888f113e18c422486131ff918f643a8145108d147e1e283c70cfa19ea093c7db10321f6c3498153104a22143d5888b078e0f141f2887d10d2175428f888109f618f409347db8d26054c1e28811112e080c370888109f621a41e283c7110a054429987e70fd21e94403888911260f9440a887c8f57224c44084fb033e1a4c43483e120621f6c3d58889085e10b441f889b0a26462a412c3c51021196628188208c97196432543b3828a0ecc85f91468a5b1b942964821878a0f1c5fb463d878e18fc31e88750e92223a282c50510152066251889e902b0e748c9467b90fa19ec1f28892902707ac0f181cc9023176c211480b832244ca404c83f10ba0a9443447fb9f623c7c17d8fd08ff33c3c7d183011d391fde3fb83090c951fde3fb8e5d05e639323fbc2f106163b9a3f9c6a90d461b623f2ca77055223da38bc2c906ed1c1626b84f109d22732129c70504a61c5a39fc75d0eb61034126c7e5049a1cfa3f2ce1304b637d23b9c4ef09d2287a119c77304651f661a489f48fa7168c2d286d88f9f035c2ea8a2e8f9b0e7c68747c98a9636023e3c57519911ee63dc8aa6856b24dc15a88bc8f7b15dc30086388f73238415a89e68f6f180405647b5a1fa08340fd80f3015e053a3d8cae112d60d24553462b8c4a18ac2b3479f959e10e4474479d856a28123ccc3a315f11e56209803507990fce25790e707e51dd601f87748f2719241a1477582ea04e23b4ca7b05562c823b3c6ef03651d8653d82a911f51d763ae8ebd04aa3c323aec25b049a3cf23adc75b04b609347a3475b9e2e095475f4757885e2c4a39fc2551c111cc640a8a830552240a06ec0dd01b20ffa397c5f5058d001e2b680068e533ebc2098e288e4f37e42098eec8e2f1c1475c82551de11c2604f87370b951c1612d87308def04ac05f46f5816605aa378c6bf0d9e17b235cc57518151ade3558bfe8d67037400146a78406136c299434f869e2a42347c653195508ce1198f0e8d1713041c24685a1d20fca33ccad90801199e3008469898211a232cc2f706120c34736464b8c960bd41838f7a8c973a4c1778e768c8f3f5423f8fbe8c3f1a446e5460989ce202209ec13d207515362a6855d0c71181e4d18055135117fe0ff8a5a8b9f1494879459b8c160b922c5c54f0b8514de01f87d28a2f0ecc0a2872e8a1319341a08343059a0dda27fc68d1ae5090e12185ec898f152c8d1404d872e013225ac5090cf112ce3b4876b16e912761c287488937220443f802c892b15bc11344898912418c78944898812104c78244458d9e12041a042b78ac2154c2e540cd819a388471284051c4503360668f9b08123e62066c413019909a65008a7705562c22132c445063908ce3b98f7f05ea3a7210cc56d0d0906962b085530b85054e2af85510b8503de1dc815317c202ae324833e80f743f40e440319a4a00c48db8cc509120a0c51540319a4a0edc63581a5091216a4149827d17d609a401882e706120bbc8d2403198d600cc01180d3049a09fc112873b0e861c5c384803119ca03dc03d819f02ea05aa03dcc6b00660edc244904f1aa601ec13280aa81ef0edc244904f1aa601ec1e080d30432079c1dc8c331e9e069c07b86f70466269a018c3b70772470c40982b71abe35bc0188c3284d30694244829317d609fc0698c6b049a00cc6928d0905f608943a18709076e12248278d5300f612540538265881235620d2c0d318d6093413f8d25076e069466285a9052609f45f58033093609a468482fb04c9126e0f38c331e9e069c4cf426980460adc1348ce4856f0edc1dc831305b909a65f580d3049a00cc1778265844a125439f875b056d06960698c6b049a09fc1db83b904ca)) (q (ReplayFast.packedGroup 6 0x6c34f439180360f4a0cec01b0339065e00d81968713006c87f437d8036214a02dc01b00b50de600d84b6865b006c2fb432b80361b2a188c01b2305036e00d80da8253006c09442c780364462160c01b21910ade00d909a80a7006c02942a98036419a150c01b1061074e00d81d2818f006c063414f8036053a0a6c01b0299056600d8158805b006c016429d8036159a0d1c0d3034607ea144c0d31922095c63142038446087c3c94029840600a2143c40d050d099601d83a88043159401040d78076035a10cc575043106560ca84608003000462041db8002356a0dbc0011b7906d60008db6834b00046784189800234520b1c001190105860008bfc82a300046cc4149800236c20a0c0011b8504ce0008d7c81970e740a440298dc2272a012c1ff1ac500863268832803313dc14440058032001401090b3148e225443f87470856220a010c0290032088c11080051e1600942b090b304ca1d1c1ff81db10f2219c43f889511060084448402980520e4400c4029907a00a443381b7054a216a030c9ed06a2058c3f5402990ce20f41568898803321240a883e9000a0584376822304423c2c8c486ab003206d414e831c803300140a881610dda4624355818904fe1a4c0148019034a032c0a08573026617d41138741100a188c252813507d6018408d8842831306240a8429d84460c840bc83ea82a3054442d42658aa615842e34151800a0a8411182211e16054443c41df8a76078c1a141b590f20e54435416182c200142df816103be20f403781b483bf03941f44189831206de2df800482c3058442d82830502032a0dac84f03131a0444c4161912a062400282230442058424180970b7e212444c887f030a080c37384f1086e110441487e9022a41640da83951ed221ac355832082c3058442d4189844608840028f0b10f105861118221000a3c2c43c822110920e64764827f0542147a0a8c3990aa10016002827f056d032e433821f0442032a0a0c867043e08841884133834a219c10f822105ee032e76482971d750186433821f044239a414b8e5e800b050411182211146216c00280cb10f201841c4855f02a222440c088711092146c1548c4d02660d941b38845113a07fc36e8516826721244338029043e0064435832b06d6211409981ff02320ecc14e8e5e81970694451826510e20b0443580cb0dba077c44e40cb9146120c0b08891055206941328871058221ac0c4851b012e088c8a2882b105a1cac06588490a2e06dc0ff8115108a0d9418d40cb8906219c05c883d189a032c1b282c710890aa6271887e84cb088c154832b06b60992154c223043e0cb20b0c223043e058443882a906560cb61b18190865721ac45188670aca154c10f8221113a18cc30a83119e6a0a5c7b142a98446087c438835b032209920b0c1a502c20b0443581df86ce31320d2c8670446087c1108f51052e3cb20b0c8a304462274026886b04ca228c026886b09060d944228161040a07fc41e80b91091058645186dd0906025c0b0883d017221fc8bb884882c3120c45180e502c230d40d281df10fd0a7e0008d3482c31b7433e882b0d32184c44340058442216c24188a30282219c1da800510f21d9433e839701720694435883d189a21fc065834506ca0d9c1ad8845113a21c40a282050dba18fc0b0889103be1dc4196832b053e0a5c1be8a530463000466741df840a1fbc188867f1129058631f8145076a146c0c481df14a61dc414f832c800b228c0a0824b10ce0ed4111822106f201841c583890abe054465188910cee060443888490a36139c1d1886b0a26001414f8297053a3d4c1938f5706ca0d9c42285ff11390016111821f04423d147618f2b0b3e41a43a6873b044e089429f80051e5d050643387390282219c42788490552120c05c883c828308c40a0818510f10506118819f0eca228c1f08141105621e444a867d0dc20fb20a0c72b0462067c3b288a307c20504110889502c224821f0c8670e72228c11888790ac613e41f0456383fe129442243e190fe45dc36e84a3113908c6451822304420e240c7884910ce088c1108389031e213c2af88710462018442d889109ce0a54030889110ce087c65185131e8a0aa4155883d11321acc43f83e11105157e111821f04420e2c1c486c718490cf6320833c8aa3088428f8dfb050a3b2228fc281051a385228bc221052a025c30445059faa3bfc17b8f7889f3025c2414151844608840a843918172120a108c2f91db901860cd839080af006c108805700c2432488741678036059a0b1c63f028a1c7c3b7881b02c61564331811522e5132e1c683890b6212c21c9c39313f112b6335866f0db102260e38089218512ae2bf856f04a2165224dc6450b11121e0f281ed0399112627084f909da2e9a20fc39d155510667188fcd03523a321c8c22304421a441c843ed89e61a721f4cc3509050f9e39885d287c7134426586870a290f66590879d11f50ad615a896a878f15c41e742bb8c820aea1e2c78f0df9052e10386e50c7e05140a5437f8c7e0dfa1ddc6c70d590dfe1a8894c867b0aec1ec83ec858f081428b42bb8892265a12ec42b004108e675584731d2908ae1a9835915510826103831082a717ec0a941e18aea08aa0c8c6490679054e07f837b058e1d3c8344151831e0e2209fc2fb07cd049e2ba919681fb) (ReplayFast.packedGroup 6 0x152c08e826303d20922273c27f0b91132e2a0827f0b520a3c090828b12ea12bc2e340fb84fe16a413b892b011e46dc0028311054e0abc04f84cb0dd61a242dd826301f6035414e42af803a098c39280050d92047415b86b1055d132e13f85a90a820a3c090828b237638243308e0b099315dc2e544af8aee38243308e0a895b0014016824903260b54265431184fe32da090c12105160a0c1478ec70a8237e2097c12f062200141dc84ad016a03bc02c826a895b083400282670f0203cc19d805900c6072406c8397820a00b2188c27f056242e42a585550e1104be10680050796207409784e706220e5c04b80ef00fa011a235c12104b2097c78041219dd20a041468f550a82387a08cc11908d622e409088b288d7046c08f88c2823323044728119118d118607c84cc88af079c0fb80f288ab036c04ac095005910fe1eb84c882bb04240ae43fd86020c1478f4225993a0892151c2a314f10fc61868e8c87df0fbc18082eb1ce10fbe73f82f51edd06660118199206e13421f2cc5f0709084632582111ca109be2b5826e870f0e1c02343db8ae242a217cc2f912b90f5601181388057102c01543d19a920bdc670431f807e0c7a13dc27b07a23abc23c8e9687a311b42378e9c84f709ec75943cf861a1aea0cdc19b071e0e34812886107c90f2e81089e6801b003488b43c9801a15421cfc00d09590c7e0068802858f00343e642c5801a1f4a154c00d0fe509ae006846082fb00340be4257801a166a07bc00d01ed0876006839e83f700343aa41f9801a1dda0f4c00d0f59072e006860a821700340854125801a0b1a07dc00d21d90356006858680a7003402940d1801a0aa2052c00d2039012600686d8808f00340fd4011a2be158a007c5570c0a0d0c5c090b8801b0034007800d0b2a02940238049179a33041628c1503d2195c00881cb01a215ec5e94049801a154c1fe85210a460f5422b40478092004402385950796029401d846a808f00342ca80470ae2306c2a983fd038e154c1fe80d51935011e22a800d07961654052801108ae149c63d83c90f061e2437c878f100a049410e81cb083a326c02380fb0c4104962ca83cb0a4e0f243c186f908aa31ec2468c7481f7195c0f44049801a07e2023c5450a860fc400583da801b322c1e7831f0022149412a8baf0796165401c801104ae448c3c287b30f1220143c1878f0df215b40688525014a08740e5826b083a326c1ed83d10016003402480470762188c1f781250b1a03ec21f43cf98f60c7e00883cb0b2a00e412b91230f0a1bec06884ae84af1654008856d01a200e41e58257079e1e1437d84af0a4d095e1e58595080a104c292826b08fe340412b84550b2e0c7c6d645258b2a00e41e5855307fa14842918525002215b48918795079e1014680847f0a1611543558dac8a4f0f2c2ca84050a46149c6428c7a8a4b1e1437d83cb0b2a0044068856d1a990f2e2ca80a50796195c2928db319f233044c38dc50a56310a292c3cb0cae00446bf8595014a14946e2831f0396345c12b892f190514961e586570b2a029423985f3206600ec64143cb8b2a00442b685210a4a07a46218a750795165e688845517c516566018d511aba322c6ab841d0a42149c2cb85951711165e6ae8d511916355c20e8c030b2e149c21c8437122a01bc50e801104b631ba2cbc527169a16562f480108a5716541d843cb814a19746d98cf9130e37140fa8cf285e31cf437d8d0483eb15c42cc40a583ea0c7c1788c9b1a960c1c0528d0318ae0414173855307fa46d40078c1485e30bc4634830d186207d4173855307fa003c5f481c722490bc62a983fd06120c2c60d800f17a6071c1e541f58a5607d46918d07061231920fac52b014a337c0fa86d1039608bc1a087ff0b2d029605282f105de154c1fe85210a46115c00783d517a5029629582e7014a0be46838d4b0aa646ac1fe4573993e047c2ee40a5857e02921e5c52b05ce15cc09b40a5814a0f2c63440a5986214ac0528d068a5714ac2cf45b1807e01c4227452b839614ac1a285968a570d1436881f5045e0d04295859f8b3e326c17f8c688b3f0c0c17d8d4a8a570d143ff852b18c20ba4634459985f23cfa2cbc5970b3230ac17d8c308b330c041838d068b2f319460d82fd18d10f2e2cb8d4b05de340a092c039024a40441e5459785ee0c2467143d18be617d4644898718c107860f0857521a20f422a4c0370a9116562f785f30bea41fc67b458389d6135453045738fbe306a2a9c5530ae6160c26a8b008b07154c2918b550aa6148c2c0c4d5160915ce2908b068acf159c27584d516d5159e5ad84d916a9158e26d89c709b2270a26dc4db09e62daa2b0cabd138613544df455f8aba153c2e345539916154c203840b1ab9154e6ab84111b35140e322864307510a262819188849f093c1444551807a445a29fc62f0c4e0a7229ec7251a5a0ada29bc68f06e1145e0a28147004d13e60cd861e84f3024c2d982788423084478140e181c200b2273c20b03d6072405780b50299138e36786c10ce9009e3a58026896f166429e85968037006c3b3448380361c72230c01b0f69110600d862a87db006c29b41d9803607621f5c01b0ea10f5e00d83d681f3006c07c407b803601ea0d9c01b03650fa600d90fc87c3006c2da43d380361d4a1d9c01b219d0ea600d8786872f)))) (q (q (q (ReplayFast.packedGroup 6 0x3c407791c70a46008c042821d0a8e039a062c2670f02142420e8343053a209c16585a708a902be03180590de2254412083b9000e153c12680f101de471c0578523018a0eac04280e782b607c4073875a849b0e84003824d0eba104c51d42418ac6092c1ba824104a501ae003806a8483016412045638dde1586003855380d617b22a8c39d1471151652483591275150e8cd85888a7f175c2ec853f09c514ae06980d48a4f336452f45259fbe3f6c71c42d185a20b5c1b6439b9d923bec77b839b1df102d67e28f611f9e0e6c7e540af815e02d4291c3b9029e00b4023810d068512260168bc9032910c607c8172861f12242188dfc828b051418745218dde1bc400d85770ce9101e20a8407082238d2270c51f16ce2d5c27089c48a3f1c142b044f3944213944ca44e793d227944f589f113ba09744f7422b8456139c1aa896c89cf2aa41ac894a88631224218411182223eb42098e2687230e44016810b06590d3e810834e888713544eb441d86821c5c1a1414d829e05341ba44038a96155c3184091812203e4201439b883a110c2b486fc87330e644d4839b13750f2e002802c874b27cc49c835714510d3e1e5834f15510e661d2839915f10ff6378833e835f06bc1fe83031d5512c6152833e895f0a9486242a7854e3a0a256c2c50b8d12362f089b488d7101471f40c5843a0312213c91b11c10d26466834911690fc6152804887c3380c35c8e36878b2cf45868b1922fe2cda123c0d5048d0e4e58e8b0109ae2c7a19cc47b04f50c4613d847f1fd50c162d2868d05390ac62e7864f053907561eb81d4855f11d423f8e48854f0a9c23d847d1f450a9e7cf847f1f6d0a96328864d05390a8e1eb80f9099d0a36484828c851f16bc024428d8872249a145c5a905390a16336867300910a0e04580e28503082c0e442778b961a0c14e427587a619d2063c589018d072e11780d303960ce4162829c813f05a404f8fba83f308bc0698047029e07e20fdc6c70d7a19d20d7c3fd1ca904be167802c817b15dc05e41219f2e0c3473c409f82d2027a08ec2db053903ee1f88fd0813f3f342058fc680131a940fd400781f61504003806f01de1d8c2a0809f056240fc8e38009023a0a0c766841d1d9d047677c841d1ded03ee003806f013e09fc15887bb001203ec141828f1bee380c6ff8279083a380207dc09f04fe3bec6fd8ef7050a107476482791df100261518a02800f09fc65b80fb0506027c004806904c204742a08b791dae3b4475b8ecf1d9609fc5e185e3196e092c2028007054a23da08ec27f196e00241308bc30bc6092c07d828f0506027c7048df71bea09e46fe8e010afe380c2b685930ffa1be42468dfe81f709fc5e185e3196e027c07d85411d923c040048efb049600f41308b791d763be414b8ef5080a001a07dc27f013e37ec1428ec91256022c13f809f050a3b2413c8efb01d2027c77d8ef91dee109420e88f8813f027c140828b001209fc01e80fb049601bc1308bc30bc615045bc87631ec23ca47ae856f0afe164c3fe86f9091a3d6a07dc281051609fc65b82b10f7615048e387631ec23d6c7ae825b0241027e146828b001238c4719828b051a09fc28f82791c5e15bc12d85e9013e32dc1308e0d0afe164c3fe86f9091a38b2015c16d02f6011a004c27f001209e407d811d1df200ac235806f05621acc77b8efb02431074501411d81f611ac004802b013f0a3413f827900de0ac43598a030a8238bc716841d1c61021e1828f02805709fc004802b062216a413b892b011e03ec780812117860abc8dd86611e0615dc384402b8622017c034800904fe098c01584b1010e1554256827480570c4403881af04fe2f0c004828d04f203ec23581211c5e24ac2d4808f04ee0abc04f8e31023a38aa004c02b00de002407d8ec9050a37ec235827f1e0200f45bc8ef91dea3bdc77d84050ada361420e83c50ff9002613f802b00de2f0c2f18071035e0a0407d851f007a2de47ae8f6108d604843b1812f0cae12dc3fe88011eb63d6437c878b001104be140827f0a3e00f45bc8f5d013e3d6408ec4050315027e1ab91ba8057047407d8ec901f63c041428dfb0562178c235800504fe027c32b86ef094612dc3bc85ed0366308c3fe85db0bb2138c300878f094e471c1f086111dfa1f4477c8c671dea081c0158426823b0a0407d8f610562001413f809f0dde1de42f685d90bae0f842e5409f86220ac407d846b024209fc04f8759025e17b433089930dd61bcc6338c2309e61c3421340fb81f601bc08e40fb854e0ac4141828b01f6048476b825f0dde001413f8779003617b42ab855d09c614fc835839313cd0a9e141828b01f63b5c08e875905620a2c14180fb0242097c330812f1db2264c4b186ab1402462c76a84f118450476141828b01f60a3c6fb827f06220a9c08e803d16f212bc76744cb81aa0922257c24b0bc63b5c32b84b710021e2c3fe86f91d9a3b440048eca823b09fc04f8283051603ec1478df7007a2de408e40c1843a030208ececf1da2108c766841d11f20a9453c40098ada101420e8009079903ee002827f236e16a413b811d01f612bc37786890b760f4c02485d907c112be377827f0ef2305a07dc0fb023a16a42a0812100de09fc04f828f05161d642578737182d047613f85a904ee24ac00e82b10996139c34486e90b8e) (ReplayFast.packedGroup 6 0xbce18383091d0d0a0600a903c842715144ed41f1805a04760c9811c830716cc218848281c7038c1c840e78ec22812067c1af232102be7e88fbb08fe3a3202bcf9b1cfe11fc7d8404b815e16fc05780570b7a440c2ed895100b2462c3798063009602e40588513000a12240d9404b80ae440c2ec806f2172175c25284a3077a0374067804b103a03341298a00819f015c88182670426176403790b900c61bc402c84a50946039c0f840b5a092257a02bc0b50dde17b4067864900ae01bc0578a1b00c6060c24080b101e203bc002852284bb154c59e424d86120bcc7714183819e02d432486ef00ae01bc2f6826709020d0a05ac06d0169043e59e8183160d03b61ac8a0a816b033c1dc833901de03c405780b7016200140a7804701720b4c02b806f01ca178c2df85b70b7a0a4c1fe82a5068a0ddc50d8523005a03e4218824d0f76064c08781030a261b6c3a485910c2202d4563839d08ee42bc3f387d50e260974076917f0a6a2c9a05ac09f016a2802094c00502520a021aac4b1043e0cea19cc339015e16f42db80cf00ae0d5410f817f21310d560bf84ae8673015c03780cf015e0164031878104ce1bc42df8951067e0d0c10f87bb06ee059c10f834506721454267827d002308fc008848d07890ce61bb8483052909f625b8b06847f06647fb8e43081a3f7a0ccc40708d5043654d8a0106aa2c2a062c47106723fa202bc0af018a015c06785bd044616dc00d855700b20df202bc0cf015e03140588223016e053c2de85b7054a0ee40cc8057021a42ea02bc199019e0cbc05780c5044616f42db82a500ae007c16c84ed06f9066606280af019e088c2de85b7054a066416582cd05820ea415b823f0b11066605780cf077203140588223016e053c2de85b7054a01bc1bb8341021b088c07880ef00a2043402340c58f7601b405785bd019e088c2db82a50332031421f86030035031611180af019e09f416682cb033216f42db82a504ce059c0d9834100c602bc2de80cf018a12a21f9cf911dd23e541f98e1e84fb066405785bd019e088c2db82a500de099c1a08051052a018c1c490b904fa155c4b9435992d20d6459d45338e4e3baa0e7ceed0f8e3e6a0ccc0cf0a660d7c1978331015e16f411185bf00de0ee43c0801b12a2183416b860305b20164031829517e21b0c39081cf204a06642a1827309c20c445804553954a0e8c4da4543940228145058773062114ce067832f066202bc2de82230b6e0a94037850909ff0ea4276c2b70b1112466e383b2821b0434160425d92ce256c4b4894704ba258220ac1110486105471040cf80de13b4067411d800a04741c742db821a011a067c0cf09220b6a279c01109e51246057829312a200141c5838f021a0164160443f8dde19d216dc0cf015e0a54138800512a21e041c686f1015e16f402c8063005a0b6c11bc3a9056e150a067c0af087e02e411b804b000e178c07282932336094c3888b3f1eaa3cc40678f8e887f02bc11b804b167e1eec21f919b04a510fe50080cd072b409414a424382223e7a11bc6ef009602bc2db85bd046e02e4058800504ea184400286ef048617b40d982530bb2176c33286010e22145404f843f142a28644fd84e10e1a330a11bc0af0b7a1bbc02582430de225442f687810cea176c02c8063032a18e43de82530c060e5428a84cd190a139c11b8a0a872b02bc2de86390f02115c13381ce846f28043b980cd061e11ac1758f82832b001429f404b815e16fc025411b936a2a941ca8af2809701bc025918b015e046c05880b9220625442ed86650b7a001415b823700ae06542894237846e012a139c3a10eb610143ae404d93ee289c4f88a25009a27f2025c06f02fe2544057811b052600142de80b10172012c1ba86ef003617b42ed866504e62b1c28a809f160d09ce168838a823701bc08d817f046f128c1ba411b80da01bc1ba86ef0bda1764057878100960db400282370752145427f8ac704e625a459e89b5160e2c7c27d811b1d2109ce0b58bf0823b09cc08e838c883f107c54a43918dae0e4202ac0550f31073e002820d039e12442854529a09e13fc845404b80de13b402540ed95ee03b458b44ed8b7e02ba047c08f04f90e7657589ab073a2c32188cfeb06223f9413d44778a52456c23b404b82fe012c1ba447788ee13ac27689c68a4b1b8473a85328097001437785ed00b2018c1218345046e012a235c5251fb611aa025c529015e14542ec83a90bb6254400385e301ca26142a984b70ad202c402544b7961a257c4d584b71601012e02584ef0a5f13a4592404b885614bc89d804a8ad310ac294866509120f148bf86e112ce1e5c56e455396322c3c4b089ad096f1b8487a4237815e059c1b6404ba0063fc47218f491fbe1df4025840d04aa43bc11b44919046122222ac49114910e6e003839a819f0a5c06743ab9ebe291206ac22f01a6087c377824312a21bc429080d50cea180c0ab42b1856201221cdc6eb0aa5093624085ec80530e7401440af80de02ba120c4b721ce035a057c0af000e276a057c06d049602bc12080a10902158c125837704a5090639b80ae83e30ddc22240e784ce03cc1a180d904460b2c01640c58e9204d43db8590815f0eb405740b5816a096c1cd40af800a092c85c824b0f76158c129837700c60164378895104820ee400380af018a)) (q (ReplayFast.packedGroup 6 0x16bc14242899ff6103472342458e7a1bec25540ed9c6e103c7ec40cf9212243c2198b4c816b003c0768011048a0a2422b826704be08ac1a289e7016a033c36181051eed02d6337866b0aee0b142e180b50d560c3c17d809e84bf097c12c8f1c8513001c1ec82b50f72112c1a9811f1d2a39546f882351d41091600780ed048a08aa13ac0071f363ebc776825b040103b607680cd05a103b6007801106ee0db433683b90512112c361813704ce016408280ed04e90a660b2820713210a2600783770ce20a241bb865706da001c14c85a1065e0e84500830f009a035401b84ab0ade2a3214cca9b061e00dc06a82371fae38ec2068fee81ab3f8406a8ff884730f6415a87b9023e168411c84671d490a260078377048b128c00883e714121c6205ac3450d420e7c22280b481db19b41b68343048a0aa4076427584ea0d0a13ec54d17fd08ae11589370842283a13ac7c92171091e028848103d2091a068c00501a109ce72a8f1f07623c1a032c425084607940f9806484db0ee432482c484872ad4471843d1565069e2e08274806f00ec01b41678dd21ab206dc3b907e102561f4809481b33f3472181a71d4d003e1d282d5000a01640318781001e0a54812809b0d92120a007c3a505aa001406c816700c6003c00883070b990366168800f019a004400283a505aa059c0318b3f052a16a412185cc81ab1034722400f800a003c16880d5007e0c4c25182d5052a0e943c0816714820ce41f1850d047e1c1400c89b481ab0044168800f060e001424f84a305aa0c8414a8467074a018c02c878102ce0354812832d013503561f1850d047e1c1414c40a184fa26da007c00505aa0e940b382670f020dd4007816b17e230f41368272801f001416a83a504ce1e040318375014212641de80d901b60b2c089800f01aa118a050c011000a0b541d2816700c6001c1ba83b9068a0b4414a85a904860c842c8833305960b2414480db0126106c212830f0e7e0af44c984f1047e0284388832b1fa20f3c7dd43a580220f9a1c8c2b1095101360268e11081a3d0a1c4cfdd08de3f8a050c0a10551090e1dc857704861a9435082a5014201221acc35913b50df632890b886b328cc1a6893a86a31da45024037806600dc6f642378afa08da1a4c90d169610d45b643398efe124c827432d8d92060a195ca0b126e1b544a943078c5a090a16ec66b0cde0b145ff40b5816a280216ac0110dbd0b460088268851301640318267005a0b2c1a1427d93260aac4cf427385920e34363841c84db0a542d4801104da170a137c5770d4a12b2132c61b028509762a5879a848717245ff85a9052909062ae858a846f096c657421b800a124432686510751052e1a8814a80f7001403d4039807209ba007c60d001d084e27884da832f194c0cb41bf8dda0a220d7c00704c9066e034805f07950656117852a83230f0410d415784460e22076c0050655013e47b9035160d0046008804e81cf001c51d404f809632da026cf391e6e1024707401f800e084a008c04b050200142db85bd002200f414980bf00e6007c8aa805107fe013432b86ef0bda254436b91530946127c0ab8671009e42c4232832d01da027c073827303221b0c2738e59060e09ea0c8c2e70626398472c83c304f606362bf8548809f0714027415792a21bbc2f685bd0b6e012c00283d30b7e10fc0ca82530f7a24d44d084e71eee0634505404d80960a04008803d017e013488190dd041e1b5c027c1bf079101360258011007a01cc0288281017e013c378818f0a120dd4129829312a2454c8aa801f0b7e055c02682dd031a3ddc4f3418f8b7a001427f4157809600f40398051050202fc00283b302ae063c3008acb0951063e2de8005046d055e04b8323063a07040dd812307910046025801101d9006e79c8f4d0762398a00bc42b11f100460258011000a1bbc2f685bd003616dc4a882810bb6199400b86710946120432b85bf04fe178c139830f02ae112c4f3818f05a22fc20c7c59d048208ca0abc55717e20c540cd851502ad0046025801101d9045e5858b0d0c262c02008c01706ea0ddc02589510de216dc2df8281022e0ffc5f88dcf05920e3427c81eb0a26107400884812205045e00b837506ee012c14085db0846085c06ac4f917e1005e02586f10b7a0a0400280170dde128c21f801b01aa17b431386030896176c3328191022d055e279823e822f094c02580ed019a0c3c4f18a0b069210e41f740178096005c076c7e51401005e00b804b12a21bc42df8281019a207408b80ed17e2028c1158e5b074a10e4277823f0c6a14540c7838d05aa1b0c0d789e6822f005c066881d061e012c37885bd0b7e0a0400286f3220606cc2ec848102ae094c1d98603059a0e94502803f0ed6279c3fc81af0602104c2028dee802f005c14a40438e523e8200bc04b05022f248aa8073007e176c881903f03ca07b42df81c9002e045c13e401780960a045e485db22064554039803f207e07940f685bf0b7a07241698951209e0e342f686db03e6085c37885b7000a005c129858906820ea42948861103a180c02189e72322090c12e84390671090e1f98f950afe3cc200bc073002e466c85c8edb09f215e4319824309510ce64828427117a14d447e4243808611a419c83f3048611dc12e433981da08ac72d8477074a281421c876b2009) (ReplayFast.packedGroup 6 0xd8c15ec537095107260f681e503910ad611780d280ab0ad402a8606856b107c30340ed81da244c2168926801f003c4aa40e181be0382157cfdf0f8e3c6a155c217084502d638380b4854310a406f82168103020412b428f8d7e0eea142c53b09510a060ca83ea837b070c0de804684f71b8c8044015802a0f52115c22b0e9109d66e084731b5d031e00285c1018d090e12184e90b0109a62598268818f1ab436480c684d73bec34d8fba84d33c0c1008fc084cf3bfc3e38fbe84bf3bfc30d8fbe84ab2b0c26c8abe84a72afc26b8aac84a31cb4592424d89aa13ac566423384662ac426a8ab28033147c00c84e0848f191c7484243981e2c1a11fc4e109ba13dc4ea42399ffe40142398fde846f276426f89d4816302d40588388846713a426e8ac884570e1462f8834843b0874282422786d2002a10ec24d1e4a0bbc7c541738b4e05ca081c35d001503c61f291c2806f040c121401b84e6006c01b861b0ab63f82077c0f101dd040e081879e81e303c478f830b1ca9086e5338a8506ae251a10cc1c1018108561eb84d084230a9485d420d8ace2d5a101ca93152e2abc558833d156d068e37a81a3026e070429d41eb800e24ea0d8c6ef000a14fc2f641a3838e430a0cfc36f118906662778524830b02342004181811a011a0acc15d070d054e7cd818b1dd904be334812f0715053605d80b30921050e10a8121843a02fa027c31d1b160c8a021c12b00a5005e00b804e80230044021411186123e42008c01112960d34548410b82423ba2084c41502223e6a081c43b086e239a07dc44909d6110a07bc9af0fe22c92078c309211103be07d8efa81db10ec0d8401781da10e400b40ed8eae240206ec143097101660cc823f00b203b206dc251044d03162028413055e37ba05acfdf0c363c6a00cc019139d02c630d80ab9e3211cc78f407980f24212050cfff1ed23fdc0a98f8280e701cc54d4079814a01e204dc7f7042101ce58683a31355018e35286a101b5016620b8380804b07ac229400f886e2b1a005c3a50016001402c807301520b0405880b900c6128c07780f1007a009405a809b01ee02a4129800f0087278c0218936813719b4291836c804b012c05284c301a6026c050841b01560d4438c8d7b1b76009412a8516816b002c00280a9058203bc07880c50ce2002c00280a9058203bc078809700fa01e6040832080e7018c005803d00a201cc25180ef01e2087c03c82c1016a03dc8cd40b5801600f4028807301e203bc8ce821f058202c405c86712336020408580a506be0cd41df86790a1a01dc5808a9f0b4208cc2ce8411080a00e478a4079801600f402880a900e5018e1d280590016037403c83730456001416a82c1016a003e00580b9012e003c09b807c801f002c05c80ef01e20c7c04082530096003c7bb80630bd2283205ad19b00f3037405a807900b2002c05880ef01e20ee401e8377000a0b040a7808106760df419f407981ba01e2079c49d095101e61bb8078816b02d4054807881bb002c04b83a50096016407880ef01ba0424079919b05aa02e4058881d014202ac00282c107da040c08080a51a320d440d183b70062344c68e846d222617a412a818513fd04261ba80f381ba001400583a501de03c402c804b0772029416086de81bb002c1d280ef01e2016405a80a9000a0b04062c09700fa020418d40b586ea0e9400582d5016202e41a280ef01e2012c01e8097077200140a680470302028413480ab06a213dc88940ab926e111c4b540a980961b7a053c159092d020608482da80f3002c01e807300a232dc140821b07cd01de188827b08fa0312007c00f13cd018e7428ef105ea3dca021c3530fb100e6003825b0f8d00461a9834712ad003e55382ab14cd002e05a85a7001e002c11583450022001c021825f07ce1e04133826b01ba0ffc81283fb077a03cc24f8023041a00e414a835880731924055913f08ce133435b85150dd219d2005c043016a003c00885a7001601dc1bb836d0cae0c94338820301ba03cc10680791e0e3c7478f8f11224a395401c87830f0a1d7c37d82f9235a018c77040798022003c02180b50b4e002c03b83770ce2080c06e80f3041a0ddc3388657224a00dc03c8fe11fae3f8c74a830d046d01e60038079200e0f3c754407986ee195c1b6800704b6035c4f3873d0b421bec197877d20d901de0038faf1f363bb4088825b0d6e1f1c7d8847f08e639fc2628faa8017001c02180b507be003c008827506ee0db432b83b90ce619c410180e504723c1c78e8c7d1c06058c7888219006a15f41e687830f1a1e1437c870b0df6029c05491ad0b1e002c03c8077033e0e842f385e50f220f7414282d3048e02042e886770916436a11cc04304723f847eb8e370ade096c2be86848473001c100861b0742096c652832f05ee3e12101c49f089608e2031c32f0741010e00780430406010c1d2826705a2018c0078011056a026c20d8445086e1ec2021c2d100c6004429980430bd2096c506426b8136177c271884f0541080e251822a80c702d4007836d07720ddc3368673051e19c416880110946127c15e83a504ce016403180dd0136080c13585df090244941a184670dbe028420d835109e20c4428a850d07f200b416c83ea857b003c1bb84a3056b004438c428f8b560a3a067c0cf06910a161de80dd0b56))) (q (q (ReplayFast.packedGroup 6 0x366182915280673f7c0c58f1a803b0f841358153055e06b40198f071e3a3c7c330801c806700cc11240ab81d6036203dc20f00f5023e0038382811b16a40c3812c81170b0c06190f905c902060038454808705cc0c08216806f08cc1298ac0801b2f0c0308037028a37ac1f38145001a083c01b83230256020402190b3052a09040cd8271009d010e14a85a9063a0ee41648bf1011e022c023833704c500767018f19015600d4288400d87ce00dc18e800d0296051400280430aae0b3418a801d010302cc046401d97e20074029c24904c5010e18e812b07d634ac131823d00a6020414a400d87ce00340a28037029609046958043052a0c74095827f0496066c131808101160cdc0de80f3019e016408b814c81e703cc85886c90f8103ce079831c808704ac00281c1016606ec092400d848200dc695814b028a04ac2d3800d052a024c0cd800a801b406409880430382098c006414d9e3e391c7fd82351fc5052e191803780c200da0a3c22f01a6014a01bc733021600dc120814505da1dec08282e11b2e051c138819b07cd051e14a915300a61b1c0a640cd819a12cc77982011f450446117826282171ccc043c10b02ba04440438e5082230bfc17e8e5c8217042c1798ef30616393a01bc061006d03461058f4f22c6019c02e802c806f00dc03883e6806f051408890b3006e0bb415f80cf122217042dc800507ce12a4068816b05ae04f2088c73302221fec17f83031df505160a283e682231fec0888eec828b01840a5816500e204dc0a3814482d70a9414e8379047a16220b2c14b0e65057618082fb06063a4a0a1c01302ba050a0a5c061064601c40a54159854a06720abc07304d1052e01f85cc828f396c0a3907d06ae327a0a3caa7055a086a0a2d07d0bba15cc6ba411d9cfe3ec477683cf1f3504662f0829681e32904078832081db3a4477f830d1fa903ae0d5841881a3177464f8c7f029603aa063c22f01a6132a04cc31301d901e67df81e11dfd006e077801a80c305fc030806f068a002c03c84a301a20d8c063407980f20262048c1ed0852024207cc175007e1dd48d381050c1d026604c817f00160d8c25180d100c20d1403780c681a30d9c11340b581c210a204cc17f0016098408c8295016a03441b883310772018412080f9229201a402f806f000a08ac04c83e9041e0fd405982ab058d0466068817f06e20184120800b016a01a402f829302ae0b8c0118bf081f301a402f863b0b6204143bd819b02ae02cc14a40b580c209040689149016a026c0378732816b03440bf800b00d20984037800506e202d414a8eb10166053c5c0822b0d7e068a05ac17f0016017c130806f0672108c141817f06e20ee489282bd041e02d2068c061186e05fc005835b00c201bc1a280f906420afc06840818b5202040d082e481a3327c075907d05a218fc2ac876d102e034207cc17f00160d6c0308345022a01bc64f80eb20fa0b440b2863f0e46207c068cd6d0bb9031e63f85dd0e66327c168814501d5031607c8214817f1bd404640b5814a1dd2046c0690dee066a040c271059e066a030c0610dd216e42e0834500de00141e9817f094619c424f800b04c20d8c1b380810d921ab42698c7f193e1ccc2b9828d053233f437389028103126c06881f7006210a463f8c9f01d617743998573019e1ea423c8dc080c301840bf8079808a002a032c29503e21094032811d01c10186030806f000a1bb40bf800b04c20b2c4e8808d00be01a424c90b3068a01e414980bf1ad207640ff808502d60acc83e8c9f01d6339c83a861d028e18fc85a82570e360c843e58611091e09ec29a407985ce01bc00286ed05961264859827f052a409415980810a7601e4355803119d21774011816b08ca09940628274810307f429c8059193e03ac2ee8ce7216a1c6c3e582bb160901e614a86ed00de0014165828300f205640404079a1661bb429d86ab00f101860bf800b04c201bc04680cf00c20a4c63f907d193e4594075835b04550186037817f0016023406782d302fe00142dc85c100c21a84352839080c305fc005808d00de001414a9025019e017c03482610b72170413f811900b20a3c2c480c705461b6c0c980ef03a2018405a419382fe0d1408a8c7f12a6327a08cc005068a1a8c35482b105a9023602f806900de00142dc85c1084610a408c843103ca02340708d6919461ebc28383ed039904660388261052a04643448271033604740c98589071a1944167837083b300146b481d885df01643bf829485b705fc005406f80de01b400542d5a0fa327c63f916119cd0b4e1dc806106e10b466f18906859716e42e083b9054a018c06342a9808204d41b2900e83ff025c0ff80971a5e01f214bcb7109ca2e9a103c4a908be0dc20d5c1ab035a37c20f8c005209e024c0f841ff82f201f208cc29517e2413c08c406186b631fc83e8c9f01d617ac030411981161f02065c8eb11ca032c27a88e2819722e446188eb11be04640ff86dd019506467548e951cd6398c750857f0ada0a5c0c84061840e01820cfce071c9600e471c40c78552031a04cc1370e6602642b985dd0a6241f204cc7330132067a146cc7f0e66339c2b98c9f028e1c3a11fc6a10d4a18a41404043845e034c02140198a3e08fc00c422b89520af4115837081db05e449940cf819e0a3407642c186c2) (ReplayFast.packedGroup 6 0x132039c0c3038a0302029c0531279019e12e865504dd01960018bc2806f1ad401b40138586004a02fc52709ea298a02ec007147d016606180410431014e4a08439116d013e0ba800a806724f452a8a59146a295c1bf8a4e804b001c51640218006172200ec003196d006e17882288027010409c4003800a000c0098021003a00cc35286a1004a006a019c6a50d4216e42bb84af0422180c14040218006004c35286a10b7216fc002801d004211040ca826307cd00ae35286a1004900860018013003a006c01585770b72008435286ab0c6e1804301874906aa078c142402b8006004c00d86a10d4a0074012c26300be031a010c16504c5007603a80128037004c00cc5bf07cd004e00c8003002609f200cc013000615dc12087c9029a006c14a804f0031006e00980030aee09043e4814d052a025c03e818080330f9c009c01b0b6e000c2bb8005004a00cc31a84c703a6129c00980150336017c034802b00a5004e00185770b6e00cc31a8945004a1bbc81486030036001425184c70f7a09fc131801300be01a406282490a16008400e83af0032015406d809f04bd00ce012801b0b6e000c2bb8032809f01c405f403384c601c402f80050a7a100c019804d812612a201bc6dd0d2d00ce0cb8248804b000c012804d0c69009600581770006006c0058577094e113418d401d80be00740e8401b800619c4001801b063218d200dc0030ce2006a00ec81307d202cc089819a80370b6c049801b000a000c16d863506ca15dc31885fd05ce472434a85b704fe12a403480a7092e0ebc0f98813207e00dc009802500b2007404f4025873a097a00ec09d0526028200dc00500060b6c2bb91c90d2a16dc049851512a21bc428589df1342004c8aa85db07f217b40ee81290d8a05f40b780bb0696038200cc11901f5004e82b83948007006c00185bf0019000e00e8003094a002c00d8092800700744a880030b6e16f400d805d0016017c0348013063a0c8c13181530cd212a40cb8d91009d004e001805d001601a402f824b003a254437882e70b7a006c13f800504c2063c2ab8067052612a40328183002602640ea850b00b2045c00b80328027155c00283210c1a125c06280250a16006403b801311f5019e02e800b020601a402f824b04fe001414a812f095205540cd80b30dea145401b80f100ee03dc133405d82ee05fc191403788ee043a015c14f17020b641d4823d031d004e15780e9033d000e00184a100260074252815f0b6e16f400d800502ee019c0bf805d12a2021c039802b0526034428a803708ce12bc1a78f711d063edc0fa8f9e806f01dc23082ef155900ae0bb817f010e05b40bd827f000a0a5404b807d02420fa4470802b019200dc23384af069e465408e4037810e2a7c03984b501ba043412c80fd13e1004e03880038006006c1bb801d0006006c3788261031e024c10340038016007412585bd003609fc034895100f60a4c01b81370a1e055c0758013010602145548003071e032c02a8a9d085e02bc135403792a21bc4034805f000a02cc8a9819b006e1bcc881820f2052038a01bc4a900f2029c09e808708ba407c54f80370a160a9a03dc01d0036001403d809101270114881409180d2092c13f8157052a254402f85b709521454022805905de024404984cd08ba066a03dc295003a2544378806900be098c125801b04fe001403d84a900f20744012850b092e130422d83a9047a407c066407b800a0fa4379807b20520654141820f002a051203cc015234e029a00ec00d0037006c00e80758b7e018200dc01b009b129c005401b80ea007403085b70b7a001437784a32052127c1b3836b06c6195c13f801b012e0a4c8e3807d0e4a06cc4a885d90bde017c034826100f20a8c067804d013603bc430807704a205a410680ec809b01cc02680b0819f001406c8143071501360268203155902c60c88f4904e6063480140798a161454059814a80e701cc5608ad109ea2aca039c073155a13ac55b407389d213bc561404d809a2aec21788e6809b10e4470401b80ea007403085bd000a1bbc25185032052127c1b3824b0cae09fc14a902500be01a4130818f12a2155c2f7801b00b2074415180730032091c07680788037142c28a89a108ce026c8ca804d003501d600e80610b7a001428186ef06ce06cc4a880f8803b001409580f3064600140b9816701e60f9c173827f000a092c03881fb09c6127c2518263063a017c034810508ce075c0a98147016a17e403a8295127e016406780b1003903ce079800502e6042a079c0f3000a05cc1f340f3894e128c24f84e303f6059c0028173002a04dc120907b0bf2085c2fc805f00d2108c0a980cf05da03cc11c8a9e82cf00140b381738b7a16dc1e9843e82cf128c0b383230215059e28a850b0482059c0fd849f20f626820b3c515038e0f9c14a80930336041419c409d958e10e404e412b83f605cc0b340db9dfe3de41758f9281ab077c160404d81aa0c3c026824501b502560e88f6d025602520c0c2dd186d03ce079824d15a2137c56441738b721aa40d3416b96e6021a009c01303b10466109811882cb087c11f40db8ade036a0aec5ad1941040e1ad810282a7088c1cb414d84420a2a0a5c5650911051610f81f8824b088c0e5411784860e4a07dc22d01f608da079c255158103ae043844f05d9)) (q (ReplayFast.packedGroup 6 0x28ec21c81990412198432d87e71ed60a6c0004019840a24ea008c011001e25446e780808023023c007c009001e15742a780730b95003e00283450a4100360258003001a0d140d88345001a1bbc00480110c9209b4264843e801b01cc00f400ba20612a2004c019001e0034026806f001601ac004400b8aee2f0c0058636801f008c0388541001a1aac026806f216600ac40980170d4a15dc314862d000a0c6c04581590aaa168c00784a88057008c00690b300e218b401881c103760c640238ddb005500c6011800d0d56013403781f30072121a011c06f000a003435586a50d4215dc0e8901b00621b3c01a802321f212ec0228319026200ac1aa833b0b4e08ec04a40458bfa1b3c2bb86a10d4a005c31b91e104c607a4063403580b6014a018c00d0d421a94026806b0091008e00686ab203607442bb806f000a16a401186030ffe053401882a50b0a005c1a04023809a0232000c0010fe90036011806f001a16fc1cd4023809a1ba403585ed00de019200cc05f00de0062005c005004600d431286a1001500d603980230aee1bbc33580590b95008e0258725002e138a000c1db00de00d40218001036a0076002800300c50006037800108160544001801c8003008c00081488047015401181b68003011402a829f006a000418b81a503b6058428d851d01fe17ec22c87c50e8a01848d983190312058c148813e80c300d433881b703120ba432f816280ab01840214045836e01140a481db02c2146c28c856d004601840da847b035205c4454402383b615b401a816100460a1c0a840238b4e1c540118666808b05840ed80350aee01143558043081a05448e085a70096000c05e404583b611d43ee87bf0fc2058428d851900c21fb40da40358282011402681db02c200d409d81490ae20a1c0a885a7036e01a4000805508f206d4260832907f6061481f855e80d311fc0db8055806a0154099406182c206d420b81da80ab0f1c820880c808b01a400181b700d2058c0a0829f0612150411880b7017201b413f80450a32096c24a873b0f1e01fc0a88ca318be01842e6811b037e0152034c069008a01e465185c90a3206fc01b406982a2076c03c806d028201a423c847308fe06d40a484bf000101a62a0823100fe1e3c3c187a10fc61bfc0a080450b921a4c03c806d08a2052403d81b5097e01a4000407b8a36146420584fc80f32f0c022c0450de601cc2b040458096000c0038519148900ee02285ec8017002c01d40538016014a031c00b00f50026005800880b3002c162404f80160292024c00b0091011e0058046804f0e6401389988087010c03980e6808701bc042404184f20222005c00b0082034c1178263008601dc02f40418da6018422b8bc2807b01e402f400b812e002c03e403b8aee0adc1cf403980160162018c57700c5006e01d856f000e096c00d401d807a2de2007d03b024a06e2005c00f0d8a079c29d81c7001600e4369806110c9002e01c800f012e048c018800b0772010418e91a7003a128c80f401d876e0ee40b5801d153d00e6252800f801e071c04b81230da6002c01c8107097e46d4036831d05520f9a01cc0d30062025c15c81af0e8220142ba803b000e003c0e381230016024402780391a9207bc1bd8dd719b5013e2ba8473009e0c241e8404f809e12f2048c0d30062025c15c81af0e761d7c091800b1ba233d417b80911a6e025c0918cf50016374400781c7008205e409a80f50e5e0dec6eb8cd0812333d4069831d1a320c9c16f404f8d261452007c00b0122025c00382b9009e00c43698201012e048c10e86c50d9a1ab42e4800f0e66018418e400f817234f436286cd0d5a0edc0078db481231b1400586cd0d5a025c15c804f00621b4c0498099012200dc59e80b909f626d2048c0310132013c04b82b90d8a002c36686ad000e024429740998062013c04b82b9000e0802049c00718fe0b44048c4eb09de049a027c24b009e093a005c17700160e9c08880d280870ad40214089884605742124085961232cc47b407b8d5602f42a383ad0b461c042bb807b073d020e1508c8480f7169413b406988fe0f6a01cc06901ca3b9c7c6825b0ade001c7bf803b01ae1d0c3c58f8701d2387401c83cd082210147c58f810112169c5ea83f680d301a477380071f1a096c037807a80d3001c7738f8d04b63dfc100806f00d23e1c20984051c3a3e040018b7880f7000c4654079801601de036800280e7012c001406780de005a02fc0a9196d014e024839f2212074a026c06f0005010e131800a806f001c5224033800e2662013c5511495007661f8d20802f000c5e1800300d617b43758067003a000c03585ed0dd61b14130804d22061c9400386f1090a01a4038824b000a005c1b88079064a1d240ad868f004a0174073807500be185c0198053023e3a7c0138e66806714047f180730d160a2200bc003003a01c403587252206001c1ad85ed0dd600cc36286db0de20134034800500ba017c01b8017102240fc0ee80b503ca07cc22e8042806f000c1a2800700ea291429687eb0fd2206c40380770c2600dc6b6407792861e5c51b4075800e2922026c065009a000c2b140678aee151c056404d803a098403880030952013403a85770b8a1a9435586950a76079c033863713a217f406a40678b8a0d6c314806680eb0034026c01d00e2) (ReplayFast.packedGroup 4 0x134037800717760134035804d0002000c003910307550006026804b000a019c2ed88110bda1bac2a383ad000200bc04380088007000c2ed842901be204402585e3009a01042f6805f0dd6066c16180010106317c00981c9004d000e0258001000600f4125804d0096019c0358563007601c400e91030dd61454006801080130c8c0124003807a092c0268067001e002c8e3807121ba000c2f18007006e25440068009039e42c42c18014801f013402580c30017013402580010031000e026800300de0002001c0070016266400180071d2a350c0f5400b80ce3e6c007800b001900567778fa500363ed2009cfcf1f763bec00d8fc2801701dc001c07100bd000600080170006008a000d10b02ee000c00a8013007a05dc01f801704c601440008005005a04048d38009000a00842a386f10a42007c24b800a80030014016804f026e00040e181090085000600480010b91008e011805f17861b6c35f86bd0dd61bbc3798071000e291402e811503d600a44cc800119b20a62014d0f50706028c51c80291495008e2b08bc2803f176c665401983a202ac019401180ae001c0e7400f80121722006c0730003003c006804b0012004400388d5003201d40f58a2b076a292c51c86dd0cfa00ec09686f3148a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29466 : (runProg 6 (evenMask 217) (s29466,get4 s29466 0) p29466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h68 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R Z7822 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),Z6079,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6909 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z218,(R (R (R Z4520 u32 32) u96 96) u102 102),Z218,Z218⟩,⟨(R u24 Z1077 24),(R (R (R Z5460 u32 32) u87 87) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2157 u44 44),(R (R Z6207 u82 82) u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3140 63),Z7112,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4855 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1302,(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),Z1302,Z1302⟩,⟨Z2373,Z6446,Z2373,Z2373⟩,⟨Z3325,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z5036 u106 106),Z618,Z618⟩,⟨Z1469,Z5825,Z1469,Z1469⟩,⟨(R u49 Z2608 49),(R Z6578 u99 99),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3620,Z7611,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5303,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,Z6112,Z2002,Z2002⟩,⟨Z2989,(R Z6972 u98 98),Z2989,Z2989⟩⟩,⟨⟨Z265,(R (R Z4549 u32 32) u96 96),Z265,Z265⟩,⟨Z1155,(R (R Z5536 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6244,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u118 Z3208 118),(R Z7145 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z478,Z4891,Z478,Z478⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5735 u32 32) u96 96) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6490,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3436,(R Z7279 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z677,(R (R Z5095 u87 87) u106 106),Z677,Z677⟩,⟨Z1518,Z5857,Z1518,Z1518⟩,⟨(R Z2724 u54 54),Z6615,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3666,(R (R Z7649 u98 98) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u87 87),(R (R Z5367 u32 32) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z2052 u36 36),(R Z6143 u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3037 63),(R Z7016 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4744 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1236,(R Z5568 u106 106),Z1236,Z1236⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4948,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1392,(R (R Z5751 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u49 Z2514 49),(R Z6520 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R (R Z7363 u99 99) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z708,(R Z5159 u102 102),Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5931,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 Z2797 118),(R Z6650 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3703,(R (R Z7696 u94 94) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4284,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u68 Z1004 68),Z5411,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2128,(R Z6184 u82 82),Z2128,Z2128⟩,⟨Z3086,(R Z7058 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4815 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1285,(R (R Z5605 u32 32) u96 96),Z1285,Z1285⟩,⟨Z2355,(R Z6406 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3267 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z5004 u32 32) u96 96),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1428,(R Z5804 u102 102),Z1428,Z1428⟩,⟨(R u113 Z2536 113),(R Z6548 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3557,(R (R Z7441 u94 94) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5211 u32 32) u87 87) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,Z6054,Z1873,Z1873⟩,⟨(R Z2855 u87 87),Z6700,(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3745,(R (R (R Z7751 u98 98) u104 104) u116 116),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3829,Z7839,(R u1 Z7 1)⟩,⟨(R u15 Z767 15),(R (R Z5263 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1928,Z6088,Z1928,Z1928⟩,⟨(R u113 Z2955 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4527 u32 32) u96 96) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1084,(R Z5484 u87 87),Z1084,Z1084⟩,⟨Z2204,(R Z6212 u82 82),Z2204,Z2204⟩,⟨(R u127 Z3154 127),(R (R Z7118 u94 94) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4868 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,(R (R (R Z5722 u32 32) u96 96) u102 102),Z1306,Z1306⟩,⟨Z2390,(R Z6454 u98 98),Z2390,Z2390⟩,⟨Z3378,(R (R Z7251 u82 82) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z634 15),Z5042,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),Z5832,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6588 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3637,Z7622,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,Z5312,Z887,Z887⟩,⟨(R (R Z2028 u99 99) u104 104),Z6123,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z2998,(R Z6979 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z271,(R (R Z4593 u102 102) u106 106),Z271,Z271⟩,⟨(R u24 Z1188 24),(R (R Z5540 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6252 u94 94),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u118 Z3217 118),(R (R Z7155 u104 104) u116 116),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z486,Z4899,Z486,Z486⟩,⟨Z1355,(R (R Z5739 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2454,(R (R Z6496 u94 94) u98 98),Z2454,Z2454⟩,⟨Z3454,(R Z7296 u94 94),Z3454,Z3454⟩⟩,⟨⟨Z689,(R (R Z5127 u32 32) u96 96),Z689,Z689⟩,⟨(R Z1522 u32 32),Z5869,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6626,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3683,Z7666,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4146 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z969 u87 87),(R (R Z5371 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2084,Z6148,Z2084,Z2084⟩,⟨(R u127 Z3051 127),Z7026,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z300,Z4762,Z300,Z300⟩,⟨Z1262,Z5577,Z1262,Z1262⟩,⟨Z2342,(R Z6314 u99 99),Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4960 u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1397,(R Z5791 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2524 49),(R Z6530 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z7379 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z718 u94 94),Z5166,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1733 u36 36),Z6030,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6660,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,⟨Z3710,(R Z7708 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1044,(R (R Z5424 u87 87) u106 106),Z1044,Z1044⟩,⟨(R Z2134 u106 106),(R (R Z6192 u82 82) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3097 u44 44),(R Z7071 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u24 Z369 24),Z4823,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1289,Z5643,Z1289,Z1289⟩,⟨Z2359,(R Z6414 u99 99),Z2359,Z2359⟩,⟨(R u127 Z3291 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z5008 u32 32) u96 96),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1436,(R Z5808 u102 102),Z1436,Z1436⟩,⟨Z2541,(R (R Z6558 u98 98) u116 116),Z2541,Z2541⟩,⟨Z3564,(R Z7470 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z746 79),(R Z5226 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,(R Z6060 u94 94),Z1885,Z1885⟩,⟨(R u24 Z2878 24),Z6889,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3759,(R Z7758 u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),(R (R Z5267 u32 32) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1935,Z6098,Z1935,Z1935⟩,⟨Z2965,(R Z6925 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4534 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1093,(R (R Z5510 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z2214 u44 44),(R (R Z6222 u82 82) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R Z7124 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4874 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1314,(R (R Z5726 u32 32) u96 96),Z1314,Z1314⟩,⟨(R Z2398 u102 102),Z6464,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3394,(R (R (R Z7258 u82 82) u99 99) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z648 79),Z5053,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5842 u106 106),Z1499,Z1499⟩,⟨Z2669,(R Z6598 u99 99),Z2669,Z2669⟩,⟨Z3644,(R (R Z7636 u94 94) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z5339,Z922,Z922⟩,⟨Z2038,(R Z6128 u94 94),Z2038,Z2038⟩,⟨(R Z3012 u106 106),(R (R Z6985 u94 94) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z276,Z4710,Z276,Z276⟩,⟨(R u24 Z1195 24),(R Z5554 u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2303,(R Z6260 u99 99),Z2303,Z2303⟩,⟨(R u63 Z3233 63),(R Z7167 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z502,Z4916,Z502,Z502⟩,⟨Z1370,(R (R Z5743 u32 32) u96 96),Z1370,Z1370⟩,⟨(R Z2477 u44 44),(R Z6503 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3462,(R Z7332 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z693,(R (R Z5142 u32 32) u96 96),Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5891,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),(R Z6631 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3689,(R Z7672 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4211 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z974,(R Z5384 u102 102),Z974,Z974⟩,⟨Z2104,(R Z6160 u116 116),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4775 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1268,Z5583,Z1268,Z1268⟩,⟨Z2347,Z6326,Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4974,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1404,(R Z5795 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2528 113),(R (R Z6536 u98 98) u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,(R Z7412 u94 94),Z3525,Z3525⟩⟩,⟨⟨(R Z722 u94 94),(R Z5177 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1737,(R Z6035 u82 82),Z1737,Z1737⟩,⟨(R u63 Z2814 63),Z6670,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,(R (R Z7717 u94 94) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),(R (R Z4426 u32 32) u96 96),(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨Z1057,(R (R Z5445 u87 87) u102 102),Z1057,Z1057⟩,⟨Z2143,(R (R Z6198 u82 82) u99 99),Z2143,Z2143⟩,⟨(R u108 Z3113 108),(R Z7100 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u68 Z390 68),(R (R Z4838 u32 32) u96 96),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1294,(R (R Z5658 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2363,(R Z6423 u104 104),Z2363,Z2363⟩,⟨(R u127 Z3296 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u68 Z602 68),(R Z5021 u102 102),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1443 u96 96),(R Z5813 u102 102),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2549 49),(R Z6567 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3578,Z7574,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z750 79),Z5231,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R Z6066 u99 99),Z1894,Z1894⟩,⟨(R u49 Z2914 49),(R Z6894 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3763,(R (R Z7778 u99 99) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1950 u54 54),(R Z6103 u82 82),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2982,Z6940,Z2982,Z2982⟩⟩,⟨⟨Z260,(R (R Z4542 u32 32) u96 96),Z260,Z260⟩,⟨(R u24 Z1132 24),(R Z5525 u106 106),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6231 u82 82),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3199 u54 54),(R Z7133 u98 98),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z471,(R Z4886 u106 106),Z471,Z471⟩,⟨Z1330,(R (R Z5731 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6470,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R (R Z7272 u82 82) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5077 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z5853,Z1508,Z1508⟩,⟨(R Z2673 u36 36),(R Z6603 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3651,(R Z7644 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5352 u32 32) u96 96),Z941,Z941⟩,⟨Z2045,(R Z6136 u99 99),Z2045,Z2045⟩,⟨(R Z3016 u106 106),(R Z6997 u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z287,Z4737,Z287,Z287⟩,⟨(R (R u24 Z1204 24) u32 32),Z5561,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2317,(R Z6282 u116 116),Z2317,Z2317⟩,⟨(R u63 Z3242 63),(R Z7176 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4936,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1382,(R (R Z5747 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u108 Z2493 108),(R Z6511 u94 94),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3467,(R (R Z7355 u98 98) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z697,(R (R Z5146 u32 32) u96 96),Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5915 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 Z2788 118),(R Z6640 u104 104),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3696,(R (R Z7689 u94 94) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z4260,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨(R u24 Z981 24),(R Z5389 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2109,(R Z6170 u82 82),Z2109,Z2109⟩,⟨Z3073,(R Z7049 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z328 79),Z4791,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1277,Z1277⟩,⟨Z2351,(R Z6340 u116 116),Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R Z7201 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4984 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1414,(R (R Z5800 u102 102) u106 106),Z1414,Z1414⟩,⟨(R u113 Z2532 113),(R (R Z6542 u98 98) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3546,(R (R Z7434 u94 94) u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z730 15),Z5189,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1787 u36 36),Z6043,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6691 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3737,(R (R Z7741 u98 98) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4470 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1072 u87 87),(R (R (R Z5456 u32 32) u87 87) u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2153,(R Z6203 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3126 63),(R Z7107 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4851 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1298,(R (R Z5662 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2367,Z6434,Z2367,Z2367⟩,⟨Z3318,(R (R Z7240 u82 82) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z607 108),(R Z5028 u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1447,(R Z5818 u106 106),Z1447,Z1447⟩,⟨Z2594,(R Z6572 u99 99),Z2594,Z2594⟩,⟨Z3595,(R Z7584 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5247 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,Z6071,Z1912,Z1912⟩,⟨(R u49 Z2930 49),(R Z6905 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3773,(R (R Z7800 u104 104) u116 116),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R (R Z7827 u104 104) u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R Z5260 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z6080,Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4522 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1078 24),(R (R (R Z5461 u32 32) u87 87) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2159 u44 44),(R (R Z6208 u82 82) u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3151 127),Z7114,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4856 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1303,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1303,Z1303⟩,⟨Z2377,Z6448,Z2377,Z2377⟩,⟨Z3327,(R (R Z7247 u82 82) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z619 15),(R Z5037 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1470,Z5826,Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R Z6580 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,(R Z7614 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5307,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6118,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2990,Z6974,Z2990,Z2990⟩⟩,⟨⟨Z267,(R (R Z4550 u32 32) u96 96),Z267,Z267⟩,⟨(R u24 Z1183 24),(R (R Z5537 u32 32) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6246,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u118 Z3211 118),Z7146,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z483,Z4894,Z483,Z483⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5736 u32 32) u96 96) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6492,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,(R Z7282 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z678,(R (R Z5104 u32 32) u96 96),Z678,Z678⟩,⟨Z1519,Z5863,Z1519,Z1519⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6616,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3672,(R Z7651 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4066,Z88,Z88⟩,⟨(R Z965 u87 87),(R (R Z5368 u32 32) u96 96),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R Z2053 u36 36),(R Z6144 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3045 127),(R Z7018 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4754,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1248,(R Z5571 u106 106),Z1248,Z1248⟩,⟨Z2328,(R Z6306 u94 94),Z2328,Z2328⟩,⟨(R u127 Z3251 127),(R Z7184 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4951,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1393,(R (R Z5752 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7370 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z710,(R Z5160 u102 102),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5942 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6651 u104 104),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3704,(R (R (R Z7698 u94 94) u99 99) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4310,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5414,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2130 u106 106),(R Z6186 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3094 u44 44),(R Z7061 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4817 u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1286,(R (R Z5606 u32 32) u96 96),Z1286,Z1286⟩,⟨Z2356,(R Z6408 u94 94),Z2356,Z2356⟩,⟨(R u63 Z3269 63),(R Z7223 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5005 u32 32) u96 96) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1429,(R Z5805 u102 102),Z1429,Z1429⟩,⟨(R u113 Z2537 113),(R Z6554 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3559,(R Z7443 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z743 79),Z5222,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1874,Z6056,Z1874,Z1874⟩,⟨Z2859,(R Z6706 u116 116),Z2859,Z2859⟩,⟨Z3746,(R (R Z7753 u98 98) u104 104),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7841 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R (R Z5264 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1929,(R Z6090 u116 116),Z1929,Z1929⟩,⟨(R u113 Z2956 113),(R Z6916 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),(R Z5486 u87 87),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2209,(R Z6218 u82 82),Z2209,Z2209⟩,⟨(R u127 Z3162 127),(R Z7120 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4871 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1307,Z1307⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6456 u98 98),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3380,(R (R Z7253 u82 82) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z645 79),Z5046,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),(R Z5838 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2656,(R (R Z6590 u99 99) u116 116),Z2656,Z2656⟩,⟨Z3639,Z7629,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,(R (R (R Z5316 u32 32) u87 87) u96 96),Z888,Z888⟩,⟨Z2032,Z6124,Z2032,Z2032⟩,⟨Z3002,(R (R Z6982 u94 94) u98 98),Z3002,Z3002⟩⟩,⟨⟨Z272,(R Z4606 u102 102),Z272,Z272⟩,⟨(R u24 Z1189 24),(R (R Z5541 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2295,(R Z6254 u98 98),Z2295,Z2295⟩,⟨(R u118 Z3220 118),(R Z7157 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z491,Z4901,Z491,Z491⟩,⟨Z1364,(R (R Z5740 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2469,(R (R Z6498 u94 94) u99 99),Z2469,Z2469⟩,⟨Z3456,Z7303,Z3456,Z3456⟩⟩,⟨⟨Z690,(R (R (R Z5139 u32 32) u96 96) u102 102),Z690,Z690⟩,⟨Z1525,Z5879,Z1525,Z1525⟩,⟨(R u113 Z2738 113),Z6627,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3684,(R Z7667 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4148 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,(R (R Z5372 u32 32) u96 96),Z970,Z970⟩,⟨Z2086,Z6156,Z2086,Z2086⟩,⟨(R u127 Z3056 127),(R Z7031 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4768,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1264,Z5578,Z1264,Z1264⟩,⟨Z2343,(R Z6316 u99 99),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R (R Z7192 u82 82) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4968 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,(R Z5792 u102 102),Z1398,Z1398⟩,⟨(R u113 Z2525 113),(R Z6532 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,(R (R Z7380 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z719,(R Z5172 u106 106),Z719,Z719⟩,⟨(R Z1734 u36 36),Z6031,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6662 u116 116),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3716,(R (R Z7709 u94 94) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R Z4378 u32 32) u96 96),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1045,(R Z5431 u87 87),Z1045,Z1045⟩,⟨Z2135,(R (R Z6194 u82 82) u98 98),Z2135,Z2135⟩,⟨(R u108 Z3100 108),(R Z7075 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u24 Z373 24),Z4825,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1290,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1290,Z1290⟩,⟨Z2360,(R Z6416 u99 99),Z2360,Z2360⟩,⟨(R u127 Z3292 127),(R (R Z7228 u82 82) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z5009 u32 32) u96 96),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1440,(R Z5810 u102 102),Z1440,Z1440⟩,⟨(R u49 Z2543 49),(R (R Z6559 u98 98) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3566,(R (R Z7471 u104 104) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z747 79),Z5227,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,(R Z6062 u98 98),Z1886,Z1886⟩,⟨(R Z2880 u54 54),(R Z6890 u94 94),(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3760,(R Z7765 u98 98),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z5277 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1937,Z6099,Z1937,Z1937⟩,⟨Z2977,(R Z6929 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4536 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1112 118),(R Z5512 u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 Z2218 108),(R (R Z6223 u82 82) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3177,(R Z7127 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z455,Z4879,Z455,Z455⟩,⟨Z1317,(R (R Z5728 u32 32) u96 96),Z1317,Z1317⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6466 u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3395,(R (R Z7265 u82 82) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5062 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,(R Z5843 u106 106),Z1505,Z1505⟩,⟨(R Z2670 u36 36),(R Z6599 u99 99),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3645,(R Z7639 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R (R Z5341 u32 32) u96 96),Z934,Z934⟩,⟨Z2039,(R Z6130 u98 98),Z2039,Z2039⟩,⟨Z3013,(R (R Z6989 u94 94) u116 116),Z3013,Z3013⟩⟩,⟨⟨Z281,Z4733,Z281,Z281⟩,⟨(R u24 Z1198 24),(R Z5555 u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2304,Z6262,Z2304,Z2304⟩,⟨(R u63 Z3235 63),Z7169,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z506,Z4917,Z506,Z506⟩,⟨Z1371,(R (R Z5744 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2478,(R Z6504 u94 94),Z2478,Z2478⟩,⟨Z3463,(R Z7340 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z694,(R (R Z5143 u32 32) u96 96),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5895,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6632 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3690,Z7677,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4212 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z975 24),(R Z5385 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2105,Z6166,Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R (R Z7043 u82 82) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4776,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1271,(R (R Z5587 u32 32) u96 96),Z1271,Z1271⟩,⟨Z2348,Z6334,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7196 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4975,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1408,(R (R Z5796 u102 102) u106 106),Z1408,Z1408⟩,⟨(R u113 Z2529 113),(R Z6538 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,Z7419,Z3536,Z3536⟩⟩,⟨⟨(R Z723 u94 94),Z5181,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1782,(R Z6036 u82 82),Z1782,Z1782⟩,⟨(R u63 Z2820 63),Z6671,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3724,(R Z7722 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),(R (R Z4427 u32 32) u96 96),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1058,(R Z5446 u87 87),Z1058,Z1058⟩,⟨Z2144,(R (R Z6199 u82 82) u99 99),Z2144,Z2144⟩,⟨(R u108 Z3116 108),Z7101,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4843,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1295,(R (R Z5659 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2364,(R Z6424 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3298 127),(R Z7237 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z5022 u102 102) u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1444,(R Z5814 u102 102),Z1444,Z1444⟩,⟨(R u49 Z2550 49),(R Z6568 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3579,(R Z7575 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z751 79),Z5234,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R Z6067 u99 99),Z1896,Z1896⟩,⟨(R u49 Z2920 49),Z6900,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3764,(R (R Z7781 u99 99) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5288,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z6104 u82 82),Z1977,Z1977⟩,⟨Z2984,Z6945,Z2984,Z2984⟩⟩,⟨⟨Z261,(R (R Z4544 u32 32) u96 96),Z261,Z261⟩,⟨(R u24 Z1133 24),(R (R (R Z5533 u32 32) u96 96) u102 102),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2274 108),(R Z6232 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3200,(R (R Z7134 u98 98) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z472,(R Z4888 u106 106),Z472,Z472⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5732 u32 32) u96 96) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6472,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,(R (R Z7274 u82 82) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),(R Z5081 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,Z5854,Z1509,Z1509⟩,⟨Z2700,(R Z6604 u104 104),Z2700,Z2700⟩,⟨Z3661,(R (R Z7645 u98 98) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3930 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z951,(R (R (R Z5364 u32 32) u96 96) u102 102),Z951,Z951⟩,⟨Z2046,Z6139,Z2046,Z2046⟩,⟨(R Z3017 u106 106),(R (R Z7002 u99 99) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z290,Z4739,Z290,Z290⟩,⟨(R u24 Z1205 24),Z5562,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2318,(R Z6284 u116 116),Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4941 u32 32) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1388,(R (R Z5748 u32 32) u96 96),Z1388,Z1388⟩,⟨(R Z2504 u104 104),(R Z6512 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3488,(R Z7356 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z702,(R (R Z5147 u32 32) u96 96),Z702,Z702⟩,⟨Z1659,Z5922,Z1659,Z1659⟩,⟨(R u118 Z2790 118),(R (R Z6642 u104 104) u116 116),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3697,(R (R (R Z7690 u94 94) u98 98) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R Z4270 u32 32) u96 96),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u24 Z983 24),Z5392,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2121,(R Z6172 u82 82),Z2121,Z2121⟩,⟨Z3075,(R (R Z7050 u82 82) u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z331 79),Z4795,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,(R (R Z5602 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2352,Z6346,Z2352,Z2352⟩,⟨Z3264,(R Z7215 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4991 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1422,(R (R Z5801 u102 102) u106 106),Z1422,Z1422⟩,⟨(R u113 Z2533 113),(R (R Z6543 u98 98) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3547,(R (R Z7435 u94 94) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5197 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),Z6050,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6692 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3738,(R Z7744 u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4471 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1074,(R (R (R (R Z5457 u32 32) u87 87) u96 96) u106 106),Z1074,Z1074⟩,⟨Z2154,(R Z6204 u82 82),Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R Z7108 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1299,(R Z5689 u106 106),Z1299,Z1299⟩,⟨Z2368,Z6436,Z2368,Z2368⟩,⟨Z3320,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R Z5029 u106 106),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1452,(R Z5819 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2596 49),(R (R Z6574 u99 99) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3596,(R Z7587 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z757 79),(R Z5249 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z6072,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,(R Z7802 u104 104),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R Z7829 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1925,Z6086,Z1925,Z1925⟩,⟨(R u113 Z2952 113),(R Z6911 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4524 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1079 24),(R (R (R Z5462 u32 32) u87 87) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2189,(R Z6210 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z7115 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4857 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1304,Z1304⟩,⟨Z2378,(R Z6450 u94 94),Z2378,Z2378⟩,⟨Z3366,(R (R Z7249 u82 82) u98 98),Z3366,Z3366⟩⟩,⟨⟨(R u15 Z621 15),(R Z5038 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z5827,Z1471,Z1471⟩,⟨(R u113 Z2633 113),(R Z6586 u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3633,(R (R Z7615 u104 104) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,Z5308,Z885,Z885⟩,⟨(R (R Z2025 u99 99) u104 104),Z6120,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z2992,(R Z6975 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z269,(R (R Z4551 u32 32) u96 96),Z269,Z269⟩,⟨(R u24 Z1185 24),(R (R Z5538 u32 32) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6248,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u118 Z3214 118),(R Z7152 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z484,Z4895,Z484,Z484⟩,⟨Z1341,(R (R (R Z5737 u32 32) u96 96) u106 106),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6494 u94 94) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R Z7289 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z683,(R Z5106 u102 102),Z683,Z683⟩,⟨Z1520,Z5864,Z1520,Z1520⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6619 u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3680,(R Z7656 u99 99),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4078 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z966 u87 87),(R (R Z5369 u32 32) u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2055 u36 36),Z6146,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3049 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4757 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1259,Z5572,Z1259,Z1259⟩,⟨Z2330,(R Z6310 u98 98),Z2330,Z2330⟩,⟨(R u127 Z3252 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4954 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,(R (R Z5789 u102 102) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,Z7373,Z3496,Z3496⟩⟩,⟨⟨Z712,(R Z5161 u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5943 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 Z2801 118),(R Z6652 u104 104),(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3706,(R (R (R Z7702 u94 94) u99 99) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4312,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1023,(R Z5419 u87 87),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z6188 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3095 u44 44),Z7062,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z353,(R Z4819 u106 106),Z353,Z353⟩,⟨Z1287,(R (R Z5607 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2357,(R Z6410 u98 98),Z2357,Z2357⟩,⟨(R u63 Z3270 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z5006 u32 32) u96 96),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1434,(R Z5806 u102 102),Z1434,Z1434⟩,⟨(R u113 Z2538 113),(R Z6555 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3560,(R Z7461 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z744 79),Z5223,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1879,(R Z6058 u94 94),Z1879,Z1879⟩,⟨(R u24 Z2866 24),(R Z6707 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3756,(R Z7755 u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R Z5265 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,(R Z6091 u116 116),Z1931,Z1931⟩,⟨(R u113 Z2958 113),(R Z6921 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4530 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1088 24),(R (R Z5493 u87 87) u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2210 u44 44),(R Z6219 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3163 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4872 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1308,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1308,Z1308⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6458 u99 99),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3392,(R (R (R Z7254 u82 82) u98 98) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z646 79),Z5047,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),(R Z5839 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2665,(R (R Z6591 u99 99) u116 116),Z2665,Z2665⟩,⟨Z3641,(R Z7631 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z889,(R (R Z5329 u32 32) u96 96),Z889,Z889⟩,⟨Z2033,(R Z6126 u94 94),Z2033,Z2033⟩,⟨Z3004,(R (R Z6983 u94 94) u99 99),Z3004,Z3004⟩⟩,⟨⟨Z273,(R Z4657 u106 106),Z273,Z273⟩,⟨(R u24 Z1192 24),(R (R Z5552 u102 102) u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2300,(R Z6256 u98 98),Z2300,Z2300⟩,⟨(R Z3226 u94 94),Z7159,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z496,(R (R Z4910 u32 32) u96 96),Z496,Z496⟩,⟨Z1366,(R (R Z5741 u32 32) u96 96),Z1366,Z1366⟩,⟨(R Z2475 u44 44),(R (R Z6500 u94 94) u99 99),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3458,(R Z7321 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z691,(R (R Z5140 u32 32) u96 96),Z691,Z691⟩,⟨(R Z1526 u32 32),Z5882,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,(R Z7669 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4209 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z971 24),(R Z5382 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2095,(R Z6158 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z7040 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4771,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1265,Z5580,Z1265,Z1265⟩,⟨Z2344,Z6319,Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z7193 u82 82) u99 99),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4970 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1402,(R Z5793 u102 102),Z1402,Z1402⟩,⟨(R u113 Z2526 113),(R (R Z6534 u98 98) u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,(R Z7382 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z720 u94 94),(R Z5173 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1735 u36 36),Z6032,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u118 (R Z2805 u102 102) 118),(R Z6663 u116 116),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,⟨Z3718,(R (R Z7714 u94 94) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),(R (R Z4380 u32 32) u96 96),(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1046,(R (R (R Z5432 u32 32) u87 87) u96 96),Z1046,Z1046⟩,⟨Z2141,(R (R Z6195 u82 82) u98 98),Z2141,Z2141⟩,⟨(R u108 Z3107 108),(R Z7096 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z375 u4 4),(R (R Z4827 u32 32) u96 96),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1292,(R (R Z5655 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2361,Z6419,Z2361,Z2361⟩,⟨(R u127 Z3293 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R (R Z5010 u32 32) u96 96),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R Z1441 u96 96),(R Z5811 u102 102),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u49 Z2544 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3572,(R Z7567 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z748 79),(R Z5228 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1892,(R Z6063 u98 98),Z1892,Z1892⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6891 u98 98),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3761,(R (R Z7767 u98 98) u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u96 96),(R Z5281 u102 102),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1939,Z6100,Z1939,Z1939⟩,⟨Z2978,(R Z6935 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z244,(R (R Z4538 u32 32) u96 96),Z244,Z244⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5521 u32 32) u96 96),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u108 Z2219 108),(R (R Z6224 u82 82) u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3196,(R (R Z7130 u98 98) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z459,Z4880,Z459,Z459⟩,⟨Z1318,(R (R Z5729 u32 32) u96 96),Z1318,Z1318⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6467 u104 104),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3417,(R Z7268 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),Z5069,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,(R Z5845 u106 106),Z1506,Z1506⟩,⟨(R Z2671 u36 36),(R Z6600 u99 99),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3647,(R (R Z7640 u94 94) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z5343 u102 102),Z935,Z935⟩,⟨Z2040,(R Z6132 u98 98),Z2040,Z2040⟩,⟨(R Z3014 u106 106),(R Z6993 u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z284,Z4734,Z284,Z284⟩,⟨(R u24 Z1201 24),(R Z5556 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2312,Z6270,Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R Z7171 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4920,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1375,(R (R Z5745 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2479 u44 44),(R (R Z6507 u94 94) u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3464,(R Z7352 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z695,(R (R Z5144 u32 32) u96 96),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5903,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 Z2781 118),(R Z6638 u104 104),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3691,(R Z7682 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4254 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z977 24),(R Z5386 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2107,Z6167,Z2107,Z2107⟩,⟨Z3068,(R (R Z7046 u82 82) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4788 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1273,Z1273⟩,⟨Z2349,Z6335,Z2349,Z2349⟩,⟨(R u127 Z3260 127),(R Z7198 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4978,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1409,(R (R Z5797 u102 102) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2530 113),(R Z6539 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3543,(R Z7423 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z726 15),Z5183,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,Z6038,Z1783,Z1783⟩,⟨(R u63 Z2826 63),Z6672,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,(R Z7729 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4428 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1070 u87 87),(R (R Z5447 u87 87) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2145,(R (R Z6200 u82 82) u99 99),Z2145,Z2145⟩,⟨(R Z3119 u116 116),(R Z7104 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z406,Z4846,Z406,Z406⟩,⟨Z1296,(R (R Z5660 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2365,Z6426,Z2365,Z2365⟩,⟨(R Z3316 u96 96),(R (R (R Z7238 u82 82) u94 94) u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u68 Z605 68),(R Z5024 u102 102),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1445 u96 96),(R Z5816 u102 102),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2551 49),(R Z6570 u99 99),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3589,Z7577,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5236 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,(R Z6068 u99 99),Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R Z6901 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3765,(R Z7797 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5289,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,Z6106,Z1978,Z1978⟩,⟨Z2986,Z6970,Z2986,Z2986⟩⟩,⟨⟨Z262,(R (R Z4546 u32 32) u96 96),Z262,Z262⟩,⟨(R u24 Z1135 24),(R (R Z5534 u32 32) u96 96),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 Z2275 108),Z6234,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3201 u54 54),(R Z7136 u98 98),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z474,Z4889,Z474,Z474⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5733 u32 32) u96 96) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6482 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z669,(R Z5090 u87 87),Z669,Z669⟩,⟨Z1510,Z5855,Z1510,Z1510⟩,⟨(R u49 Z2712 49),Z6607,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3663,(R Z7646 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4006 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z952,(R (R Z5365 u32 32) u96 96),Z952,Z952⟩,⟨Z2050,Z6140,Z2050,Z2050⟩,⟨(R u63 Z3024 63),(R Z7009 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z294,(R (R Z4740 u32 32) u96 96),Z294,Z294⟩,⟨(R (R u24 Z1208 24) u32 32),Z5563,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2319,Z6290,Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R (R Z7178 u82 82) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4943 u102 102),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1389,(R (R Z5749 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u49 Z2509 49),(R Z6518 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R (R Z7359 u98 98) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z704,(R Z5157 u102 102),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5923,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 Z2792 118),(R (R Z6643 u104 104) u116 116),(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3699,(R (R Z7691 u94 94) u98 98),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),(R (R Z4272 u32 32) u96 96),(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨Z985,(R Z5401 u106 106),Z985,Z985⟩,⟨Z2122,(R Z6174 u82 82),Z2122,Z2122⟩,⟨Z3080,(R Z7052 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4802 u32 32) u87 87) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1282,(R (R Z5603 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2353,Z6402,Z2353,Z2353⟩,⟨(R u63 Z3265 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z562,(R Z4995 u106 106),Z562,Z562⟩,⟨Z1423,(R Z5802 u102 102),Z1423,Z1423⟩,⟨(R u113 Z2534 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3551,(R Z7436 u94 94),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z737 15),(R Z5208 u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1789 u36 36),Z6051,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),Z6698,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,(R (R Z7748 u98 98) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4472 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z5458 u32 32) u87 87) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2155,(R (R Z6205 u82 82) u104 104),Z2155,Z2155⟩,⟨(R u63 Z3128 63),Z7110,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4853 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1300,Z5699,Z1300,Z1300⟩,⟨Z2369,(R Z6438 u116 116),Z2369,Z2369⟩,⟨Z3323,(R (R Z7242 u82 82) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u108 Z610 108),Z5031,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1453,Z5823,Z1453,Z1453⟩,⟨(R u49 Z2597 49),(R (R Z6575 u99 99) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3602,(R (R Z7590 u98 98) u104 104),Z3602,Z3602⟩⟩,⟨⟨Z758,Z5254,Z758,Z758⟩,⟨(R Z1919 u102 102),(R Z6075 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z6907 u82 82) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3793,Z7807,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R (R Z7831 u104 104) u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R (R Z5262 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1926,Z6087,Z1926,Z1926⟩,⟨(R u113 Z2953 113),(R Z6913 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4526 u32 32) u96 96) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1081,(R (R (R Z5463 u32 32) u87 87) u96 96),Z1081,Z1081⟩,⟨Z2203,(R Z6211 u82 82),Z2203,Z2203⟩,⟨(R u127 Z3153 127),Z7117,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4858 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1305,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1305,Z1305⟩,⟨Z2384,(R Z6452 u94 94),Z2384,Z2384⟩,⟨Z3376,(R (R (R Z7250 u82 82) u98 98) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z622 15),(R Z5041 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,Z5828,Z1490,Z1490⟩,⟨(R u113 Z2635 113),(R Z6587 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,(R Z7617 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z886,Z5309,Z886,Z886⟩,⟨(R Z2027 u104 104),Z6121,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2995,Z6978,Z2995,Z2995⟩⟩,⟨⟨Z270,(R (R Z4552 u32 32) u96 96),Z270,Z270⟩,⟨(R u24 Z1186 24),(R (R Z5539 u32 32) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6250 u94 94),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3215,(R Z7154 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z485,Z4898,Z485,Z485⟩,⟨Z1343,(R (R Z5738 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6495 u94 94) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R (R Z7291 u82 82) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z688,(R (R Z5116 u32 32) u96 96),Z688,Z688⟩,⟨(R Z1521 u32 32),Z5865,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6620 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3682,(R Z7660 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4080 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z967,(R (R Z5370 u32 32) u96 96),Z967,Z967⟩,⟨Z2083,Z6147,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z7021 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4761 u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1260,Z5574,Z1260,Z1260⟩,⟨Z2338,(R Z6311 u98 98),Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R Z7190 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1396,(R Z5790 u102 102),Z1396,Z1396⟩,⟨(R u49 Z2520 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3498,(R Z7374 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z715,(R Z5164 u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5951,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6658,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,⟨Z3708,(R (R Z7705 u94 94) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨Z1025,(R (R (R Z5420 u32 32) u87 87) u96 96),Z1025,Z1025⟩,⟨(R Z2133 u106 106),(R (R Z6190 u82 82) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3096 u44 44),Z7067,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u24 Z356 24),Z4822,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1288,(R Z5621 u102 102),Z1288,Z1288⟩,⟨Z2358,(R Z6412 u98 98),Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R Z7226 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z5007 u32 32) u96 96),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1435,(R Z5807 u102 102),Z1435,Z1435⟩,⟨(R u113 Z2540 113),(R Z6556 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3561,(R Z7468 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5224 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1881,(R Z6059 u94 94),Z1881,Z1881⟩,⟨(R u24 Z2877 24),(R Z6708 u116 116),(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3758,(R (R Z7756 u98 98) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R (R Z5266 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1933,(R Z6092 u116 116),Z1933,Z1933⟩,⟨Z2961,(R Z6922 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4532 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1090 24),(R Z5499 u87 87),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2212 u44 44),(R Z6220 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7122 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4873 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1311,(R (R (R Z5725 u32 32) u96 96) u106 106),Z1311,Z1311⟩,⟨(R Z2397 u106 106),(R Z6460 u99 99),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3393,(R (R Z7256 u82 82) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z647 79),Z5050,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),(R Z5840 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2668 u36 36),(R (R Z6592 u99 99) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3642,(R (R Z7634 u94 94) u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z917,(R Z5333 u106 106),Z917,Z917⟩,⟨Z2034,(R Z6127 u94 94),Z2034,Z2034⟩,⟨Z3006,(R Z6984 u94 94),Z3006,Z3006⟩⟩,⟨⟨Z275,(R Z4658 u106 106),Z275,Z275⟩,⟨(R u24 Z1194 24),(R Z5553 u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2302,(R Z6258 u99 99),Z2302,Z2302⟩,⟨(R u63 Z3232 63),Z7162,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z497,(R Z4912 u102 102),Z497,Z497⟩,⟨Z1369,(R (R Z5742 u32 32) u96 96),Z1369,Z1369⟩,⟨(R Z2476 u44 44),(R Z6502 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3460,Z7328,Z3460,Z3460⟩⟩,⟨⟨Z692,(R (R (R Z5141 u32 32) u96 96) u106 106),Z692,Z692⟩,⟨Z1553,(R Z5886 u82 82),Z1553,Z1553⟩,⟨(R u113 Z2743 113),(R Z6630 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3688,(R (R Z7670 u104 104) u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4210 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z972,(R (R Z5383 u102 102) u106 106),Z972,Z972⟩,⟨Z2096,(R Z6159 u116 116),Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z7041 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4773 u32 32) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1267,Z5581,Z1267,Z1267⟩,⟨Z2345,(R Z6323 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z7194 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4972 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1403,(R Z5794 u102 102),Z1403,Z1403⟩,⟨(R u113 Z2527 113),(R (R Z6535 u98 98) u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,Z7387,Z3521,Z3521⟩⟩,⟨⟨(R Z721 u94 94),(R Z5174 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1736 u36 36),(R Z6034 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2806,(R Z6664 u116 116),Z2806,Z2806⟩,⟨Z3719,(R (R (R Z7715 u94 94) u104 104) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),(R (R Z4425 u32 32) u96 96),(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1048,(R (R (R Z5443 u32 32) u87 87) u96 96),Z1048,Z1048⟩,⟨Z2142,(R (R Z6196 u82 82) u98 98),Z2142,Z2142⟩,⟨(R u108 Z3109 108),(R Z7097 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u68 Z380 68),Z4832,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1293,(R (R (R Z5656 u32 32) u96 96) u106 106),Z1293,Z1293⟩,⟨Z2362,Z6420,Z2362,Z2362⟩,⟨(R u127 Z3295 127),(R Z7234 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5011 u32 32) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1442 u96 96),(R Z5812 u102 102),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u49 Z2545 49),(R Z6566 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3575,(R Z7571 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z749 79),Z5230,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1893,(R Z6064 u98 98),Z1893,Z1893⟩,⟨Z2912,Z6893,Z2912,Z2912⟩,⟨Z3762,(R (R Z7769 u99 99) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5282 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1942,(R Z6102 u82 82),Z1942,Z1942⟩,⟨Z2981,(R Z6936 u98 98),Z2981,Z2981⟩⟩,⟨⟨Z247,(R (R Z4540 u32 32) u96 96),Z247,Z247⟩,⟨(R u24 Z1130 24),(R Z5523 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2241 u99 99),(R Z6230 u82 82),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3198 u54 54),(R Z7131 u98 98),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z470,(R Z4883 u106 106),Z470,Z470⟩,⟨Z1324,(R (R Z5730 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2401,(R Z6468 u104 104),Z2401,Z2401⟩,⟨Z3418,(R (R Z7269 u82 82) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),Z5074,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R Z5846 u106 106),Z1507,Z1507⟩,⟨(R Z2672 u36 36),(R Z6602 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3649,(R Z7642 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,Z5351,Z940,Z940⟩,⟨Z2044,(R Z6134 u99 99),Z2044,Z2044⟩,⟨(R Z3015 u106 106),(R (R Z6994 u98 98) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z285,Z4735,Z285,Z285⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5558 u102 102),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,⟨(R u63 Z3239 63),(R Z7173 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4926 u32 32) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1381,(R (R Z5746 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u108 Z2492 108),(R Z6510 u94 94),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3465,(R Z7354 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z696,(R (R Z5145 u32 32) u96 96),Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5911 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 Z2783 118),(R Z6639 u104 104),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3694,Z7684,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4258,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z979,(R Z5388 u102 102),Z979,Z979⟩,⟨Z2108,Z6168,Z2108,Z2108⟩,⟨Z3071,(R Z7047 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4790 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R (R Z5600 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2350,(R Z6338 u116 116),Z2350,Z2350⟩,⟨(R u127 Z3261 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4980 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1410,(R (R Z5798 u102 102) u106 106),Z1410,Z1410⟩,⟨(R u113 Z2531 113),(R Z6540 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3545,Z7430,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z727 15),Z5186,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),Z6042,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6690 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,(R (R (R Z7734 u98 98) u99 99) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4469 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1071 u87 87),(R (R (R (R Z5455 u32 32) u87 87) u96 96) u102 102),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2146,(R Z6202 u82 82),Z2146,Z2146⟩,⟨Z3124,Z7106,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1297,(R (R Z5661 u32 32) u96 96),Z1297,Z1297⟩,⟨Z2366,Z6428,Z2366,Z2366⟩,⟨Z3317,(R (R (R Z7239 u82 82) u94 94) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z5025 u102 102),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1446 u96 96),(R Z5817 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6571 u99 99),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3591,(R (R Z7581 u94 94) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),Z5243,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z6070,Z1911,Z1911⟩,⟨(R u49 Z2929 49),(R Z6902 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3771,(R Z7799 u104 104),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5297 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,Z6110,Z2001,Z2001⟩,⟨Z2987,(R Z6971 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z263,(R (R Z4548 u32 32) u96 96),Z263,Z263⟩,⟨(R u24 Z1136 24),(R (R (R Z5535 u32 32) u96 96) u106 106),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6242,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3203 u54 54),(R Z7144 u99 99),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z475,Z4890,Z475,Z475⟩,⟨(R Z1338 u82 82),(R (R (R Z5734 u32 32) u96 96) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6484 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R (R Z7277 u82 82) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z671,(R (R (R Z5091 u32 32) u87 87) u96 96),Z671,Z671⟩,⟨Z1517,Z5856,Z1517,Z1517⟩,⟨(R u49 Z2719 49),Z6608,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R Z7648 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4008 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z963,(R (R (R Z5366 u32 32) u96 96) u106 106),Z963,Z963⟩,⟨(R Z2051 u36 36),(R Z6142 u104 104),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3025 63),Z7012,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4742 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,(R Z5567 u106 106),Z1235,Z1235⟩,⟨Z2321,Z6292,Z2321,Z2321⟩,⟨(R u127 Z3249 127),(R Z7180 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z512,Z4947,Z512,Z512⟩,⟨Z1390,(R (R Z5750 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u49 Z2511 49),(R Z6519 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,(R Z7361 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z706,(R (R Z5158 u102 102) u106 106),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5930,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 Z2794 118),(R (R Z6644 u104 104) u116 116),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3701,(R (R Z7693 u94 94) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z4282,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨(R u24 Z988 24),(R Z5402 u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2125,(R Z6182 u82 82),Z2125,Z2125⟩,⟨Z3082,(R Z7057 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),Z4814,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1283,(R (R Z5604 u32 32) u96 96),Z1283,Z1283⟩,⟨Z2354,Z6404,Z2354,Z2354⟩,⟨(R u63 Z3266 63),(R (R Z7217 u82 82) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z565,(R (R (R Z5003 u32 32) u96 96) u102 102),Z565,Z565⟩,⟨Z1424,(R Z5803 u102 102),Z1424,Z1424⟩,⟨(R u113 Z2535 113),(R Z6546 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R (R Z7437 u94 94) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z741 15),(R Z5210 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6699,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,(R (R Z7750 u98 98) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1076,(R (R (R Z5459 u32 32) u87 87) u96 96),Z1076,Z1076⟩,⟨Z2156,(R (R Z6206 u82 82) u104 104),Z2156,Z2156⟩,⟨(R u63 Z3138 63),(R Z7111 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4854 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1301,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1301,Z1301⟩,⟨Z2370,(R Z6440 u116 116),Z2370,Z2370⟩,⟨Z3324,(R (R Z7244 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z5035,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1455,Z5824,Z1455,Z1455⟩,⟨(R u49 Z2598 49),(R (R Z6576 u99 99) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,(R Z7596 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z759 15),Z5255,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),Z6078,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z6908 u82 82) u99 99),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3794,(R Z7819 u104 104),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29466 ok29466)
