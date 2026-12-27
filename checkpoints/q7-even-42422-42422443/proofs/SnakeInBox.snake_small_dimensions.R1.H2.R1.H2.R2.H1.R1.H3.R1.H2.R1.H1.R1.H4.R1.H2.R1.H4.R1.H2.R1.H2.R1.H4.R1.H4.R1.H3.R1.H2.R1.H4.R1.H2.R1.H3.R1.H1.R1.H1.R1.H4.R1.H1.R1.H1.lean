import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 891803991859052582) (lf 57349)) (node (lf 10805813393) (lf 8855355968876922372112) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 1004396184519131144) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 7231952413996934955016) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 3277107) (lf 909828285973217336) (lf 900799099506311300)) (node (lf 1351139264657915916) (lf 113260167282716) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12249124496039062568972) (lf 1004403881905946644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856946281) (lf 1044926379994693644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 3318163) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299797) (lf 8855364995867386429492) (lf 64325524299797) (lf 64325524299797)) (node (lf 134154513055892) (lf 122606687453222) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986667575) (lf 828743699055018004) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 85764256006168) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 8043699260418551283784) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 122609640243282) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 1098971775351734308) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335443) (lf 3522835) (lf 8560172049193664806954) (lf 1335443)) (node (lf 56628540203047) (lf 981870486713761816) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 105013292728332) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 7453376393276635529224) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946263563) (lf 3178821) (lf 882808888305942588) (lf 1946263563)) (node (lf 8781505959233624260750) (lf 7896134290838605381660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1098983322371915796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 97862709297164) (lf 8255332435) (lf 8255332435))) (node (node (lf 83417800140907063963435012) (lf 3260777) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675520925844) (lf 9150503894947532996662) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804116066455) (lf 1099000916571226162) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 6789203541226405904404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569869) (lf 13422362691) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665309) (lf 7896134317226884448332) (lf 103916399665309) (lf 103916399665309)) (node (lf 876647) (lf 74769206706184) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 101161244229668) (lf 1056863) (lf 1056863)))) (node (node (node (lf 107762072748165) (lf 3473693) (lf 846774592655032370) (lf 107762072748165)) (node (lf 1908903) (lf 16107044888) (lf 1908903) (lf 1908903)) (node (lf 58829174317131) (lf 122608163454988) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943787) (lf 765693303332175884) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3260747) (lf 9002902928456405270596) (lf 5301723143)) (node (lf 102816619602099) (lf 8855247898978539700270) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101141137) (lf 108864469516324) (lf 15101141137) (lf 15101141137)) (node (lf 66528306159669) (lf 1044938474622779404) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5838675991) (lf 3277173) (lf 5838675991) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072694811) (lf 1098983325056270396) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249018041) (lf 9002893894868871446548) (lf 17249018041) (lf 17249018041))) (node (node (lf 270359) (lf 16644333688) (lf 270359) (lf 270359)) (node (lf 565315) (lf 8265123242996786741326) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 6789068426640514777096) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 107759387836452) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 1098976173398786098) (lf 13355835527)) (node (lf 837765199679471754) (lf 1080987063388209176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 127556167467020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 107756703219724) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784716) (lf 3342675) (lf 945866979670638666) (lf 1224996691971784716)) (node (lf 31339638579221) (lf 112162266251316) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512453668770955282) (lf 14966161444) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028021) (lf 1044946171204288524) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 31338296188937) (lf 3473789) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 108864469827654) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 909818389160312868) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 7379508356586416799760) (lf 1269903) (lf 1269903)) (node (lf 15369609413) (lf 14965792804) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 1044909887320260616) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 7248511012) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 1044926380263669798) (lf 155659)) (node (lf 1335331) (lf 8855401004873196158992) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 882810539452432392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 828737105475076104) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3424567) (lf 945857084065988664) (lf 5033271307)) (node (lf 61026049810471) (lf 131951865233436) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758972100) (lf 891794096455729172) (lf 13758972100) (lf 13758972100)) (node (lf 1657395039200723052) (lf 828755793682972684) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013707411) (lf 3473761) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 9298140896832749518900) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672326) (lf 1004411579963850794) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 909808493555646484) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 10469269532) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 9298077857433082495048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585337444088922204) (lf 7248535644) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792886373586534460) (lf 891810587452260388) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 945849387484594218) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 11677319192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 12818087948) (lf 13490512009) (lf 13490512009)) (node (lf 16712016101) (lf 909801898767892488) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143965709) (lf 3293509) (lf 891816087560699964) (lf 42333143965709)) (node (lf 16107552912) (lf 8855401011470265925660) (lf 16107552912) (lf 16107552912)) (node (lf 13893214353) (lf 122606686879780) (lf 13893214353) (lf 13893214353)) (node (lf 16577896691) (lf 846777889042399244) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931262867980292) (lf 3211631) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 113262180548666) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040023) (lf 1004411580903374904) (lf 2040023) (lf 2040023)) (node (lf 13872496543863466164280) (lf 8560090972305744085012) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663781805736280076) (lf 13691805772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332548252) (lf 8265123241897275113548) (lf 103916332548252) (lf 103916332548252)) (node (lf 942187) (lf 828737101985054728) (lf 942187) (lf 942187)) (node (lf 974959) (lf 882808885621522468) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 882803389674061874) (lf 2617319431)) (node (lf 1908921) (lf 981896874993221656) (lf 1908921) (lf 1908921)) (node (lf 99740291233317385855918146) (lf 108864469516300) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1126030764498567338) (lf 882786895388639244) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892722831) (lf 3391821) (lf 107759388033092) (lf 13892722831)) (node (lf 133603213615283) (lf 112161863598126) (lf 133603213615283) (lf 133603213615283)) (node (lf 1080977173958426768) (lf 122609103093796) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 13724936103172250681444) (lf 909834881834975244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 3375481) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 113263388508236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 122608700588100) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 945837292856688660) (lf 8389615723) (lf 8389615723))) (node (node (lf 221199) (lf 981896874993221667) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 9298140915524447191126) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 666607518889443336) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 108858899480612) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 8560136028093227171896) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 1135043453861691416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 14966161420) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 6174310412) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187983) (lf 3490135) (lf 1098989367538319434) (lf 1187983)) (node (lf 64325524299827) (lf 123157382692916) (lf 64325524299827) (lf 64325524299827)) (node (lf 14698569875) (lf 1004396186532397094) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 1044950569250865164) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 136353804124246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 1004418179181199434) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 91266713174052) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 112159850332176) (lf 1564823) (lf 1564823)) (node (lf 8412634141899923931268) (lf 122608700391487) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 6936741458422261956616) (lf 7449944167) (lf 7449944167)) (node (lf 1157563659344281824) (lf 134148204101668) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 9002812842170206535722) (lf 1138821)) (node (lf 417827) (lf 9298167898639304491024) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 945860934235734024) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 7748479262460251439112) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5033517067) (lf 3359035) (lf 1098979471933538360) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 8043681221830785957916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322848423038629232654) (lf 1004418175557320724) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974511) (lf 93464662720524) (lf 1974511) (lf 1974511))) (node (node (lf 14161240211) (lf 3162467) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 109963377180726) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 1099000916034355242) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 81371108507668) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 1008895937198424092) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 8265105225299742343240) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088922144) (lf 127556167499880) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975676) (lf 1044932977064558628) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 1098971775352274986) (lf 2483134469)) (node (lf 15503581351) (lf 12214255640) (lf 15503581351) (lf 15503581351)) (node (lf 15638012101) (lf 122606686879756) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 1044909887320719368) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3260743) (lf 945859283089244220) (lf 1171471)) (node (lf 63225610018867) (lf 9150566931048665137180) (lf 63225610018867) (lf 63225610018867)) (node (lf 16175079631) (lf 122607492284452) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 945857082320945164) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 3441009) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 136351925076026) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040009) (lf 122607895412792) (lf 2040009) (lf 2040009)) (node (lf 136905775554745) (lf 828743701471100948) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914654638229) (lf 14362632278) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150149788) (lf 9298167931624653324364) (lf 138551150149788) (lf 138551150149788)) (node (lf 1892581) (lf 909801896485683208) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 1044938474622779428) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 8560181060790966075442) (lf 2617434119)) (node (lf 3959808043) (lf 963883575726948376) (lf 3959808043) (lf 3959808043)) (node (lf 99740291233317385788735498) (lf 115461539381260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 1044916484389896204) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3457359) (lf 1098986069003436100) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 131953073193006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 12818546724) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 1098986069003108364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429905047) (lf 3473785) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 131955086458956) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868826) (lf 122608700719172) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255332411) (lf 9003056024455457079316) (lf 8255332411) (lf 8255332411))) (node (node (lf 778255) (lf 702640708586242064) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 801715503818375176) (lf 7047258149) (lf 7047258149)) (node (lf 8658067577) (lf 1044946171204288548) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13745036271621) (lf 3522861) (lf 7453367412465659838520) (lf 13745036271621)) (node (lf 4093992973) (lf 7527082315773431414812) (lf 4093992973) (lf 4093992973)) (node (lf 59929625469003) (lf 105013292859412) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194319) (lf 765703198936973324) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3440987) (lf 1098993765584830546) (lf 1204243)) (node (lf 33538930286629) (lf 7527172400960118521908) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728661) (lf 1004411579695415334) (lf 1728661) (lf 1728661)) (node (lf 9298276040563618513076) (lf 7248510988) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3959660571) (lf 3506559) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 136354072559706) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441746460) (lf 111063493083210) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68727732084829) (lf 846770192460890148) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8191210140627507527822) (lf 123154966773776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 115461539487826) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927719) (lf 765686710691774472) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 9002812839971183280166) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 9002839863767970807850) (lf 1204359)) (node (lf 6778429477) (lf 783712100156669976) (lf 6778429477) (lf 6778429477)) (node (lf 1477237857281687560) (lf 1044909887320743944) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13282160193960349040712) (lf 7453367386077380771848) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624369291) (lf 3506491) (lf 7453367414664683094076) (lf 13624369291)) (node (lf 16040452267) (lf 8043699236229295472668) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1044916484390510612) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 828760191729549324) (lf 1990771) (lf 1990771))) (node (node (lf 29138736029715) (lf 3309923) (lf 29138736029715) (lf 29138736029715)) (node (lf 846777897163571348) (lf 123157516910646) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430036119) (lf 1004418177570586674) (lf 14430036119) (lf 14430036119)) (node (lf 66528440393833) (lf 747678909252026388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129505521677) (lf 12215148598) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094074909) (lf 9150593976835685220424) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 134153237332076) (lf 843877) (lf 843877)) (node (lf 140754468896956) (lf 882806686598234148) (lf 140754468896956) (lf 140754468896956)))) (node (node (node (lf 4630814725) (lf 3244315) (lf 828760194145517618) (lf 4630814725)) (node (lf 127005338427527) (lf 13825064984) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646729) (lf 105015306240012) (lf 1646729) (lf 1646729)) (node (lf 7449960523) (lf 9003056017858387312648) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301739535) (lf 3424585) (lf 1044938474891575356) (lf 5301739535)) (node (lf 92487031319406406334308386) (lf 9150666010240467468316) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13758963857) (lf 122608163455012) (lf 13758963857) (lf 13758963857)) (node (lf 16309182643) (lf 1098979471933243404) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 112163608428616) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 1004418178241675324) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 846758101054357524) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103364831715482) (lf 15033172035) (lf 103364831715482) (lf 103364831715482)) (node (lf 516143) (lf 8043744299713359953998) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 74774038544392) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 909834881834975268) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 97863783383090) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 1008926169741606936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 12818546700) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824881924623630630988) (lf 93461307228172) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9346855575561) (lf 3195219) (lf 108858899660870) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 100067638165556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63228026183699) (lf 127558314950692) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905641320629) (lf 108858899480588) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 31337759301641) (lf 3219847) (lf 31337759301641) (lf 31337759301641)) (node (lf 136901614297269) (lf 119860592590926) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057755) (lf 1004418178912763974) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 828753594659684388) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 7379400270195359711248) (lf 1319055) (lf 1319055)) (node (lf 11953940559313576148996) (lf 9298276037806919712880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 891787497707962376) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 1044950569250865188) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9740205143286557491204) (lf 3506479) (lf 9002893914660080746552) (lf 9740205143286557491204)) (node (lf 7315365925) (lf 100066027552796) (lf 7315365925) (lf 7315365925)) (node (lf 51132458639373) (lf 1004393986301149204) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 882796790993436684) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3244381) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 8043699249423435006004) (lf 64325255864357) (lf 64325255864357)) (node (lf 2007237) (lf 122606687322150) (lf 2007237) (lf 2007237)) (node (lf 7986896983) (lf 134148204101644) (lf 7986896983) (lf 7986896983))) (node (node (lf 6107389979) (lf 10939924496) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 138553498501216) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 115455097012306) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 945849385739436068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830173) (lf 7527172381168909221904) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 1004384089891045384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 7748434226463977652232) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 846767995585265702) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 891803992932794406) (lf 155653)) (node (lf 15100813469) (lf 9150503874056812068880) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 1004400582565707784) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 7305739390291907379208) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3309875) (lf 909828287046959160) (lf 1138699)) (node (lf 1351139265865924620) (lf 117658213859356) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12249124504285601153036) (lf 860290892853379092) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 70926084186217) (lf 91266713174028) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 82814444134824463330082835) (lf 3375457) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 8265105214304626065460) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1099000915765919782) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 846758097832935444) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 286744) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 8265060189303468556360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 828760191729549348) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 882798992701292586) (lf 7158066364012550996100)) (node (lf 56628540137479) (lf 1008892084880637976) (lf 56628540137479) (lf 56628540137479)) (node (lf 110514274869385) (lf 81370235961356) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 891787499184635912) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143932939) (lf 3195205) (lf 9002893916859104002108) (lf 42333143932939)) (node (lf 1433745) (lf 9298086840443081441308) (lf 1433745) (lf 1433745)) (node (lf 13893214409) (lf 1099000914557960212) (lf 13893214409) (lf 13893214409)) (node (lf 8255332403) (lf 1044932977064558604) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182728842672787832836) (lf 3309929) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 8265123229802647207990) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 860290895269298232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 6936777493816350752788) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85835946946058649289785356) (lf 13690830883) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021045) (lf 8043744298613848326220) (lf 139100906021045) (lf 139100906021045)) (node (lf 942183) (lf 747672307484426248) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 1044936275599491108) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1105927) (lf 3490077) (lf 846774593728774194) (lf 1105927)) (node (lf 12416508041) (lf 16643981336) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 107764957872140) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250187) (lf 801722100888010764) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3293515) (lf 909834883042984004) (lf 5301985295)) (node (lf 100617462112403) (lf 100067235512366) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174882961) (lf 122608834625572) (lf 16174882961) (lf 16174882961)) (node (lf 68727597867109) (lf 103361341259788) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691175955) (lf 3309941) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 1004411581708681284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712016057) (lf 9002902902068126203924) (lf 16712016057) (lf 16712016057))) (node (node (lf 270351) (lf 16912769148) (lf 270351) (lf 270351)) (node (lf 581699) (lf 9298140911126400680014) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 6936642379230459625480) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 1098986069003108388) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3260711) (lf 7231970454783723536440) (lf 11208417415)) (node (lf 1053944579064422562) (lf 1117015860944044056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634004080183119200394) (lf 127558314950668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 108856349065228) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784712) (lf 3359063) (lf 1044946171204436042) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 113261777895476) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698602707) (lf 134153237332004) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 111057922768908) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330320810210796666888) (lf 3506557) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 119861129461846) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 108858899685446) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315707) (lf 945847186716147748) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 100065222246416) (lf 1564827) (lf 1564827)) (node (lf 13758931077) (lf 122606687084582) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 74774038741000) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 134148203970596) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 1098969576329019430) (lf 286739)) (node (lf 303139) (lf 9298122862643030704144) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 1004410478170505224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 9002839845076273135624) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885804043) (lf 3473719) (lf 9002956965054864048184) (lf 2885804043)) (node (lf 61026049777679) (lf 136349911810076) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 846770192460890124) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 9298167918430513791028) (lf 103915996995733) (lf 103915996995733)) (node (lf 12617996332616565440534) (lf 105014769713194) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880279) (lf 945837291111481364) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 10940022812) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 7896134315027861192776) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348640) (lf 14966161500) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245757) (lf 909824986230177828) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 93465736871978) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 12080021528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012103) (lf 6375637004) (lf 15638012103) (lf 15638012103)) (node (lf 16712081641) (lf 945830694713180168) (lf 16712081641) (lf 16712081641))) (node (node (lf 5167521805) (lf 3342661) (lf 909830484996472892) (lf 5167521805)) (node (lf 1466419) (lf 9298122869240100470812) (lf 1466419) (lf 1466419)) (node (lf 15101190345) (lf 105014769303588) (lf 15101190345) (lf 15101190345)) (node (lf 16846332147) (lf 882806686598234124) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93694038668630720082395158) (lf 119859250413626) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711950551) (lf 1004413779926663224) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259417144) (lf 801722104780570644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663780156267462668) (lf 13825064995) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198964) (lf 9298140910026889052236) (lf 138551150198964) (lf 138551150198964)) (node (lf 876579) (lf 846751500762972168) (lf 876579) (lf 876579)) (node (lf 974943) (lf 909830483788398628) (lf 974943) (lf 974943)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 8560172053591711318066) (lf 4764803079)) (node (lf 1908873) (lf 1008918473160097816) (lf 1908873) (lf 1908873)) (node (lf 99739700883462732043010058) (lf 122608834625548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194667) (lf 909808493555515404) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222795) (lf 3490125) (lf 1098986069003305028) (lf 11745222795)) (node (lf 102816619585683) (lf 113261375242286) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069697327248) (lf 115461539381284) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 112434676557187077582389300) (lf 107758314094604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 3408249) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 117661435084876) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 1044942878508122180) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 81371108966420) (lf 8389615707) (lf 8389615707))) (node (node (lf 778267) (lf 1080976071694614604) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 8855446081551400173658) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 9002677715489687502856) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 1098987168514752548) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122313) (lf 3326251) (lf 846777892263657528) (lf 1122313)) (node (lf 4093992997) (lf 95667980976156) (lf 4093992997) (lf 4093992997)) (node (lf 51132458688581) (lf 134153237331980) (lf 51132458688581) (lf 51132458688581)) (node (lf 110620845065368920025317422) (lf 127550328438796) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715081) (lf 3539287) (lf 1044950569250947154) (lf 10805715081)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056095482002) (lf 1004400584578973734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461493) (lf 115455969345548) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428900450345582600) (lf 3408255) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 138552827412566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861196) (lf 111063492952138) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9298289549712696230074) (lf 1098969576328445988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826967) (lf 113259361976336) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 122608834625599) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 7231889363602151653384) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 6936741474914936373286) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 6936804527508742930474) (lf 1204357)) (node (lf 1368227) (lf 9150666003643397701648) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 945830694914506760) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 846751502910849032) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3391803) (lf 1044936275868319800) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 8265042150715703230492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339945998) (lf 105013293318164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 1044928579017981964) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161436819) (lf 3195235) (lf 14161436819) (lf 14161436819)) (node (lf 134702859493557) (lf 112162400469046) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134471) (lf 1004403883919212594) (lf 14430134471) (lf 14430134471)) (node (lf 16577650871) (lf 1098959680723779604) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 11678277678) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 8265123239698251857992) (lf 4094124061) (lf 4094124061)) (node (lf 2105569) (lf 127550597431391) (lf 2105569) (lf 2105569)) (node (lf 1153060609606975676) (lf 97863783039012) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 6936804531906789441586) (lf 4630618117)) (node (lf 12282290311) (lf 12482723864) (lf 12282290311) (lf 12282290311)) (node (lf 13490495625) (lf 105014769303564) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 74774039199752) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973579) (lf 3293511) (lf 1044938474623041596) (lf 1140973579)) (node (lf 63225475784723) (lf 9298140883638609985564) (lf 63225475784723) (lf 63225475784723)) (node (lf 15101190289) (lf 105015708942372) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 101161244229644) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990677) (lf 3457393) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957911) (lf 138550948364346) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950537) (lf 1098983324787834936) (lf 16711950537) (lf 16711950537)) (node (lf 16712130793) (lf 828743702544842772) (lf 16712130793) (lf 16712130793))) (node (node (lf 846764701413228692) (lf 14631067738) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 945830694041518088) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 103361341259812) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 9002902918560800620594) (lf 4764917767)) (node (lf 3154468875) (lf 981897974504865816) (lf 3154468875) (lf 3154468875)) (node (lf 120410416455883) (lf 115455096930316) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389533805) (lf 81371108376588) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 3490127) (lf 909835983628353606) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 136351119769646) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 63228026216531) (lf 6376095780) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250566708) (lf 945864778902454284) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 963870385950048390) (lf 3506553) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119897) (lf 136353133035596) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126021967331803290) (lf 1099000917779185732) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255266907) (lf 1098959680724369428) (lf 8255266907) (lf 8255266907))) (node (node (lf 86441664369572614215221262) (lf 9663873040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940561512800755778) (lf 9298276025712291807322) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852630117) (lf 828737101985251336) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 111057922768932) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40133852274697) (lf 3359023) (lf 882806688208945208) (lf 40133852274697)) (node (lf 7315365931) (lf 8264952078723155656732) (lf 7315365931) (lf 7315365931)) (node (lf 51132458688525) (lf 81370236092436) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 801731996492808204) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3490139) (lf 127550597431388) (lf 1543675923)) (node (lf 33538930286613) (lf 8043681235024925491252) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443400389) (lf 1004413778718703654) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 134148203970572) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 3539327) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 138553095848026) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 122609103372362) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 882798990016725028) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1318945) (lf 131951059927056) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 105012487356424) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 6789203534629336137736) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 7231952430489609371686) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 7231970447087142141994) (lf 1335431)) (node (lf 10773348927598900822020) (lf 10469212184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1477237857281671176) (lf 105012488142856) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13282196222757368004680) (lf 882780299929878536) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624500363) (lf 3522875) (lf 7748515319844572790844) (lf 13624500363)) (node (lf 11745419407) (lf 8265060165114212745244) (lf 11745419407) (lf 11745419407)) (node (lf 13893197967) (lf 105013293449236) (lf 13893197967) (lf 13893197967)) (node (lf 8255348851) (lf 846774590507466764) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944596496389) (lf 3342691) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675520925874) (lf 131953610063926) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16577650839) (lf 105015306584114) (lf 16577650839) (lf 16577650839)) (node (lf 66528440393785) (lf 6567806583544469602324) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 33537050976269) (lf 12483584058) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 9298167929425630068808) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 134148204101727) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 891813885987192868) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 828760195219259442) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 14362001432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012041) (lf 105015708942348) (lf 15638012041) (lf 15638012041)) (node (lf 8255266891) (lf 1098953083654602760) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154239499) (lf 3457353) (lf 1098981670956924988) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 9298239962830412316700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079629) (lf 107764957872164) (lf 16175079629) (lf 16175079629)) (node (lf 9224480056519836713138) (lf 882808885621522444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910035) (lf 3424627) (lf 1677910035) (lf 1677910035)) (node (lf 135801968418983) (lf 113263120072776) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278171) (lf 1044940129527726140) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712114409) (lf 9002857866071852417044) (lf 16712114409) (lf 16712114409))) (node (node (lf 103364630364308) (lf 16107044899) (lf 103364630364308) (lf 103364630364308)) (node (lf 1564859) (lf 8265105228598277226574) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 1098953083653816328) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 945863679390810148) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 1098976173398655026) (lf 11208302727)) (node (lf 102816082649227) (lf 1080983764853276696) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410282221707) (lf 6376095756) (lf 120410282221707) (lf 120410282221707)) (node (lf 1957999) (lf 97859890610188) (lf 1957999) (lf 1957999))) (node (node (lf 18143082815497) (lf 3227987) (lf 1044943972449714246) (lf 18143082815497)) (node (lf 1482805) (lf 8264961099116549947444) (lf 1482805) (lf 1482805)) (node (lf 12470512453668972421186) (lf 7248273444) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 1098987168514752524) (lf 16980549875) (lf 16980549875))) (node (node (lf 18143619751945) (lf 3375485) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 123159127523406) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 108858027245638) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 846767993437601828) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 9150287701274697891856) (lf 1564833) (lf 1564833)) (node (lf 11953940561512599404548) (lf 122604673818632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 909801896485879816) (lf 7852564517) (lf 7852564517)) (node (lf 8657969249) (lf 115455969345572) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9740205143287027277830) (lf 3522863) (lf 891813887463702584) (lf 9740205143287027277830)) (node (lf 7315169293) (lf 102265050841116) (lf 7315169293) (lf 7315169293)) (node (lf 59928551661581) (lf 860280997248581652) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040714415) (lf 891803990382395404) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570224147) (lf 3277149) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864341) (lf 8265060178308352278580) (lf 64325255864341) (lf 64325255864341)) (node (lf 1613973) (lf 1044957720237375526) (lf 1613973) (lf 1613973)) (node (lf 7986896951) (lf 747678904554389524) (lf 7986896951) (lf 7986896951))) (node (node (lf 85232590957988797898440714) (lf 9664225296) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001260109995) (lf 136355548954736) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1044950569250971730) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 93464662720548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214797329) (lf 7896125277042280857616) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 105012487553032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 8560090965708674318344) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 846767996659007526) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 909818391442309158) (lf 90119)) (node (lf 15100813457) (lf 9298077826646756917264) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 1004403881100640264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 828737104401334280) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3326259) (lf 9002920936257845018680) (lf 1006739467)) (node (lf 1351139265865875468) (lf 119857237147676) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 12249124504285601103884) (lf 1004406080929234964) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13577380161132323242088) (lf 1098969576328445964) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447603) (lf 8265123228703135580212) (lf 103916265447603) (lf 103916265447603)) (node (lf 65426781003847) (lf 1004403883382341674) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 882786895388770324) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 1335320) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 8855355999663247949896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 127556167467100) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 846774590507466788) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3195157) (lf 8560181056392919564330) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1116978477548142616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646791) (lf 122605478772748) (lf 1646791) (lf 1646791)) (node (lf 16712016103) (lf 891787500258377736) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957189) (lf 3227973) (lf 891816086486958140) (lf 1140957189)) (node (lf 1974447) (lf 8043744272225569259548) (lf 1974447) (lf 1974447)) (node (lf 15101190349) (lf 91263693275172) (lf 15101190349) (lf 15101190349)) (node (lf 7718199347) (lf 97863783038988) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182836931263069331474) (lf 3178861) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 31339772796967) (lf 109963645616186) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843415) (lf 1004406083345154104) (lf 1843415) (lf 1843415)) (node (lf 113643749955258445950943288) (lf 7231925398996240449556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127537679366701088780) (lf 13691543628) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 8265105227498765598796) (lf 139100906021021) (lf 139100906021021)) (node (lf 843843) (lf 765686706262343688) (lf 843843) (lf 843843)) (node (lf 1007727) (lf 101162317971492) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 9002857882564526833714) (lf 1006706695)) (node (lf 15637733513) (lf 16912449560) (lf 15637733513) (lf 15637733513)) (node (lf 50032947060747) (lf 107758515421196) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846250155) (lf 828743699054886924) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3342667) (lf 909834884116725828) (lf 9731956875)) (node (lf 133602945179827) (lf 102266258800686) (lf 133602945179827) (lf 133602945179827)) (node (lf 1080987069697327304) (lf 111063492804644) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 68727597867061) (lf 1098981670956531724) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838659603) (lf 3342709) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 136352864600136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 1004413780731969604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 909808495837659156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778273) (lf 918844286085726280) (lf 778273) (lf 778273)) (node (lf 614467) (lf 8265123247394833252438) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 7231790284410349322248) (lf 1990819) (lf 1990819)) (node (lf 2023647) (lf 108857825738788) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355901063) (lf 3309863) (lf 7305757431078695960632) (lf 13355901063)) (node (lf 1053937981793255562) (lf 1135030259721961496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058123378647646346) (lf 12818677772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 111055640756236) (lf 7449960527) (lf 7449960527))) (node (node (lf 1224996691971768328) (lf 3424599) (lf 111057922916426) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 117659824472116) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134419) (lf 134148203995172) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205941) (lf 1098989367538040844) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330428900450345598996) (lf 3539325) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67623924949035) (lf 123159664394326) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 1099000917913403462) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250203) (lf 91265639432228) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 102264245534736) (lf 1826971) (lf 1826971)) (node (lf 125907840311429) (lf 105014769737770) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155989721284) (lf 1098953083654012936) (lf 134155989721284) (lf 134155989721284)) (node (lf 17249018081) (lf 127550597431332) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 6789203553321033809962) (lf 77978150488493595035746308)) (node (lf 319523) (lf 8265123208911926280208) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1004411577682149384) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 7231970428395444469768) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033287691) (lf 3506487) (lf 1044936275599786040) (lf 5033287691)) (node (lf 11142112669538808283150) (lf 138548935098396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028197556295) (lf 909808494965243924) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200706664) (lf 882798990016725004) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460787) (lf 9298239976024551850036) (lf 134702859460787) (lf 134702859460787)) (node (lf 12618104422856248672278) (lf 105014769844266) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 81370034765844) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 10469531676) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 8043708267617806041160) (lf 4094124085) (lf 4094124085)) (node (lf 12987084341976450695200) (lf 134153237332060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719037) (lf 945853783786012708) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3326229) (lf 1098971775352143914) (lf 4630585349)) (node (lf 12282355879) (lf 1080962874132037656) (lf 12282355879) (lf 12282355879)) (node (lf 13490512009) (lf 14965571596) (lf 13490512009) (lf 13490512009)) (node (lf 16712016073) (lf 945830695786921992) (lf 16712016073) (lf 16712016073))) (node (node (lf 5167620109) (lf 3162439) (lf 909830486070214716) (lf 5167620109)) (node (lf 32439284441139) (lf 8265123215508996046876) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174932169) (lf 122606955348004) (lf 16174932169) (lf 16174932169)) (node (lf 16443662547) (lf 891813885987192844) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 3375473) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 123157785346106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843401) (lf 1004418177973239864) (lf 1843401) (lf 1843401)) (node (lf 13872528070710125199416) (lf 9002812830075578630164) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127663781805736230924) (lf 13825761358) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135011022429913244) (lf 8855446073854818779212) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942115) (lf 882780298318807048) (lf 942115) (lf 942115)) (node (lf 909407) (lf 945859281344233508) (lf 909407) (lf 909407)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 882803390747803698) (lf 2617368583)) (node (lf 127555698213000) (lf 1080976068271767576) (lf 127555698213000) (lf 127555698213000)) (node (lf 99740291179273090748661770) (lf 111063492804620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 945837291111350284) (lf 7315742797) (lf 7315742797))) (node (node (lf 13892706443) (lf 3359055) (lf 1044942872938086468) (lf 13892706443)) (node (lf 133603213631667) (lf 119858445107246) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069697294480) (lf 115455096930340) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936103172250681396) (lf 1044942872669356044) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12282159239) (lf 3424633) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813337) (lf 119860458373196) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331868874) (lf 107764958199876) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615675) (lf 1098959680724238356) (lf 8389615675) (lf 8389615675))) (node (node (lf 188431) (lf 1008919577168183374) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 9150593986731289870426) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 747672307484622856) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 945866977925742628) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13745036271623) (lf 3391789) (lf 9002857885863061717048) (lf 13745036271623)) (node (lf 2885984269) (lf 7600842270470639566876) (lf 2885984269) (lf 2885984269)) (node (lf 59928551710789) (lf 134148203995148) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 7248052236) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187977) (lf 3359067) (lf 115455969427538) (lf 1187977)) (node (lf 64324987412517) (lf 136351522422836) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728709) (lf 1004403883113906214) (lf 1728709) (lf 1728709)) (node (lf 16980549813) (lf 1098993765584617484) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 123159932829786) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839366271999406604316) (lf 111057050501194) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2072701) (lf 801734195516096548) (lf 2072701) (lf 2072701))) (node (node (lf 1564815) (lf 117657408552976) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 122609103093823) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 7305676339897124077576) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 765703203366191142) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 7231952432688632627242) (lf 1335429)) (node (lf 1400995) (lf 9298239956233342550032) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 1004418174752014344) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 8560136001704948105224) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624270987) (lf 3440955) (lf 1098979471933669432) (lf 13624270987)) (node (lf 11745452199) (lf 9298059818845317169180) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879339913230) (lf 81370236551188) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974505) (lf 93465736462348) (lf 1974505) (lf 1974505))) (node (node (lf 1220629) (lf 3228003) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 113261912113206) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 1004410480989077554) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 7305658332095684329492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237069845) (lf 12080021539) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107771) (lf 9150566955237920948296) (lf 8389107771) (lf 8389107771)) (node (lf 1843361) (lf 127558314983528) (lf 1843361) (lf 1843361)) (node (lf 140754468946108) (lf 1098976173398310948) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 7231952437086679138354) (lf 2483200005)) (node (lf 15503646887) (lf 13422362648) (lf 15503646887) (lf 15503646887)) (node (lf 13490495625) (lf 93464864047116) (lf 13490495625) (lf 13490495625)) (node (lf 7315742795) (lf 1098953083654471688) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973575) (lf 3342663) (lf 103361341521980) (lf 1140973575)) (node (lf 63225878437907) (lf 9150593952646429409308) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101173961) (lf 122607894986788) (lf 15101173961) (lf 15101173961)) (node (lf 16846315731) (lf 1044936275599491084) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147925125) (lf 3482023) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669491) (lf 8855419042361449857082) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354475983048) (lf 1099000916973879352) (lf 136354475983048) (lf 136354475983048)) (node (lf 16712130745) (lf 9002839851673342902292) (lf 16712130745) (lf 16712130745))) (node (node (lf 87971467575444) (lf 15033172003) (lf 87971467575444) (lf 87971467575444)) (node (lf 516155) (lf 9298239989218691383372) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 74772964802568) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 1098981670956531748) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 945853784457363506) (lf 4765048839)) (node (lf 7181033515) (lf 1135020364117164056) (lf 7181033515) (lf 7181033515)) (node (lf 129206509478091) (lf 122609640030220) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194637) (lf 1098959680723648524) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842263877932630150) (lf 3539279) (lf 945864779573641286) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 138550143057966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033618214931) (lf 14966030372) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 108857825738764) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13745439023113) (lf 3539321) (lf 13745439023113) (lf 13745439023113)) (node (lf 1405189058262908980) (lf 138552156323916) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956382669815962) (lf 1004413780866187334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266875) (lf 765703198936973348) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319067) (lf 981863889643962384) (lf 1319067) (lf 1319067)) (node (lf 11953832472922519257092) (lf 9298240000213807661152) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693637) (lf 846751500763168776) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 1098989367538040868) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9739988966106397196292) (lf 3408175) (lf 8560172056890246201400) (lf 9739988966106397196292)) (node (lf 7315218445) (lf 8855247889082935050268) (lf 7315218445) (lf 7315218445)) (node (lf 59928551710733) (lf 122605478903828) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 828753594659684364) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3539291) (lf 134148204101724) (lf 1812111379)) (node (lf 64325524332597) (lf 8265042163909842763828) (lf 64325524332597) (lf 64325524332597)) (node (lf 14161584277) (lf 945847187588923430) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 127550597431308) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959644179) (lf 734172510832263184) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 131956428636256) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 1099000918181838922) (lf 794719) (lf 794719)) (node (lf 70926889558109) (lf 891806189405683748) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 2214830105) (lf 136349106503696) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768226848834) (lf 122604673400840) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 7231925392399170682888) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 828753598149492774) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3490065) (lf 846770195682263082) (lf 1204363)) (node (lf 1368103) (lf 918820090991050776) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 122604674187272) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860044872) (lf 882780301003620360) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 909820593553129611) (lf 3350935) (lf 882808887232200764) (lf 909820593553129611)) (node (lf 16040452263) (lf 9150503880653881835548) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 81371108990996) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 882803388063301644) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004497941) (lf 3178857) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319124) (lf 136351656640566) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116164807) (lf 105015306715186) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122665) (lf 765693307761541140) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51129237020685) (lf 13422362659) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 9298239987019668127816) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 134155384815724) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 909828284765110308) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 9002839868166017318962) (lf 13221568645)) (node (lf 1515687) (lf 14630469656) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 122607894986764) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 81366276538380) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3162443) (lf 891820484533469252) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 9298275991627431346204) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101173905) (lf 107758515421220) (lf 15101173905) (lf 15101173905)) (node (lf 2007157) (lf 945859281344233484) (lf 2007157) (lf 2007157))) (node (node (lf 1677910023) (lf 3178869) (lf 1677910023) (lf 1677910023)) (node (lf 135801968418967) (lf 117661166649416) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978123) (lf 105015977803836) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712114361) (lf 7453367392674450538516) (lf 16712114361) (lf 16712114361))) (node (node (lf 103364831715476) (lf 16107462768) (lf 103364831715476) (lf 103364831715476)) (node (lf 1564855) (lf 8855401038958056620110) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 666607514057605128) (lf 1892515) (lf 1892515)) (node (lf 2056431) (lf 107758314094628) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 1044932977333436466) (lf 13355786375)) (node (lf 129205167055019) (lf 1117012562409111576) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 14966030348) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 101158828146700) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035172900632860393480) (lf 3277139) (lf 9003056051943247773766) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 102266661453876) (lf 33538930286643) (lf 33538930286643)) (node (lf 12470404365078690807826) (lf 12818677796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028069) (lf 945866977925742604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31338296188949) (lf 3391869) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711622837) (lf 131955220676686) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 122608834805830) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 882796790993436708) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826977) (lf 95667175669776) (lf 1826977) (lf 1826977)) (node (lf 13758963909) (lf 12818571276) (lf 13758963909) (lf 13758963909)) (node (lf 6778560549) (lf 945830694041714696) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 1098993765584617508) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740205143287027277828) (lf 3162419) (lf 8560181064089500958776) (lf 9740205143287027277828)) (node (lf 7315365901) (lf 109961632350236) (lf 7315365901) (lf 7315365901)) (node (lf 59929625468941) (lf 860285395295158292) (lf 59929625468941) (lf 59929625468941)) (node (lf 8855513644349823500462) (lf 909818389160312844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422773267) (lf 3293533) (lf 3422773267) (lf 3422773267)) (node (lf 33538661720085) (lf 8855355988668131672116) (lf 33538661720085) (lf 33538661720085)) (node (lf 2007189) (lf 91266713378854) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 765693303332306964) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361555) (lf 927831143100301328) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 138554572243056) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 115461539594322) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 1044928579017981988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830169) (lf 8043699229632225706000) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 122604673597448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 801715507710803976) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 7453367402570055188518) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 91266713616422) (lf 155655)) (node (lf 123156108116112) (lf 7896134284241535614992) (lf 123156108116112) (lf 123156108116112)) (node (lf 8486430125394151096454) (lf 1004406080123928584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 8560117987306438590472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3359031) (lf 945857082992246840) (lf 2885787659)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 1004410478975811604) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662171752) (lf 801734195516096524) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 8855419039062914973748) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 1004410480452206634) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 891794094777729044) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 548888) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 9150503904843137646664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 70925010313249) (lf 12818677852) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852565098911132447113276) (lf 882803388063301668) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3227925) (lf 891806191956049962) (lf 872488965)) (node (lf 10847144912193109418018) (lf 1134992876326060056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15638012103) (lf 4228153356) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 9002902895471056437256) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1946296333) (lf 3260741) (lf 8560181066288524214332) (lf 1946296333)) (node (lf 1974417) (lf 8265105201110486532124) (lf 1974417) (lf 1974417)) (node (lf 16174932173) (lf 105014500835364) (lf 16174932173) (lf 16174932173)) (node (lf 111830139851395719213236274) (lf 1098976173398310924) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182836929063844724740) (lf 3244397) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796951) (lf 112162668904506) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761481) (lf 1004410481391730744) (lf 1761481) (lf 1761481)) (node (lf 13872528070710259515448) (lf 7305712375291212873748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280084) (lf 13690830915) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905971869) (lf 9298122895628379537484) (lf 139100905971869) (lf 139100905971869)) (node (lf 843811) (lf 801715503818178568) (lf 843811) (lf 843811)) (node (lf 1007711) (lf 1098979471933243428) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 7305793456577180106802) (lf 1543577607)) (node (lf 1515657) (lf 1135017065582231576) (lf 1515657) (lf 1515657)) (node (lf 58829979639883) (lf 122608700391436) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 846758097832804364) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3375437) (lf 1044942872669552708) (lf 9731956871)) (node (lf 102816485367955) (lf 109962840309806) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008919579920498832) (lf 111057050353700) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 68727329300533) (lf 891820483057057804) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838921751) (lf 3252619) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 138551887888456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 1004418178778546244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 945837291782946836) (lf 2056315) (lf 2056315))) (node (node (lf 221207) (lf 1080973872671359048) (lf 221207) (lf 221207)) (node (lf 680003) (lf 8855419057754612645974) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 666607517815701512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023615) (lf 1044943972181000228) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 846777891189915704) (lf 13356032135)) (node (lf 1053944578863022218) (lf 1135039055815114776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 7248535564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 115454224138252) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956873) (lf 3473751) (lf 1044946171472969802) (lf 9731956873)) (node (lf 33538661834773) (lf 119858847760436) (lf 33538661834773) (lf 33538661834773)) (node (lf 16309248211) (lf 134155384815652) (lf 16309248211) (lf 16309248211)) (node (lf 16712114357) (lf 115454895603724) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428896601853558792) (lf 3359103) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665770) (lf 131955757547606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 945866978798223434) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 1044926379994693668) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 109960827043856) (lf 1237135) (lf 1237135)) (node (lf 15369543813) (lf 105015306608690) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 747672312182259720) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 1099005860212703268) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 801734198334734378) (lf 1106053)) (node (lf 352291) (lf 9298140877041540218896) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 1004413776705437704) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 7305757404690416893960) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033385995) (lf 3277113) (lf 101162318266424) (lf 5033385995)) (node (lf 11142328850567594852390) (lf 7527172387765978988572) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 43435743043599) (lf 1004413777510744084) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194345) (lf 891806189405683724) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 3539297) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573461) (lf 102266795671606) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248573974) (lf 122606955888682) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 1044916484390027284) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 900805692213190684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 8043744296414825070664) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695200) (lf 134155384815708) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140754468946164) (lf 97862709297188) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 1044928579286925354) (lf 1409392645)) (node (lf 11745419399) (lf 1135006070465789976) (lf 11745419399) (lf 11745419399)) (node (lf 1646789) (lf 105014500835340) (lf 1646789) (lf 1646789)) (node (lf 9150666052579048063176) (lf 9002956938666584981512) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 8560235109484052758588) (lf 81000833945388945089052676)) (node (lf 30240126951443) (lf 8855419025868775440412) (lf 30240126951443) (lf 30240126951443)) (node (lf 13893181585) (lf 105015306240036) (lf 13893181585) (lf 13893181585)) (node (lf 16443662515) (lf 909828284765110284) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925139) (lf 3408241) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 131953878499386) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2040033) (lf 105015709368376) (lf 2040033) (lf 2040033)) (node (lf 16712130805) (lf 6936804515414115024916) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914386186389) (lf 13825065027) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198940) (lf 9150593979034708475980) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 891787497707765768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 103360267517988) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 9002893911361545863218) (lf 4764852231)) (node (lf 1400875) (lf 1135019264605519896) (lf 1400875) (lf 1400875)) (node (lf 99740291233316286277107722) (lf 122609103093772) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584194661) (lf 81370034634764) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745222791) (lf 3440975) (lf 9003056050843736145988) (lf 11745222791)) (node (lf 133602945163411) (lf 123156980039726) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080987069563076752) (lf 122609640030244) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 13724918087124272316468) (lf 107759387836428) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642887) (lf 3449251) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136309) (lf 123158993305676) (lf 66524279136309) (lf 66524279136309)) (node (lf 999919527894007962) (lf 107759388057668) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8255332443) (lf 1044916484659019796) (lf 8255332443) (lf 8255332443))) (node (node (lf 778263) (lf 1135039055815114787) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 9298167939321234718810) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 765686706262540296) (lf 7047258181) (lf 7047258181)) (node (lf 2105473) (lf 111056849027108) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338247) (lf 3457325) (lf 7305793459875714990136) (lf 40133315338247)) (node (lf 7315218469) (lf 98966515908636) (lf 7315218469) (lf 7315218469)) (node (lf 42336231399437) (lf 134155384815628) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 134148203511820) (lf 16175194343) (lf 16175194343))) (node (node (lf 1319057) (lf 3391835) (lf 1044950569519480914) (lf 1319057)) (node (lf 64324987412501) (lf 138550545711156) (lf 64324987412501) (lf 64324987412501)) (node (lf 2007251) (lf 1004410480183771174) (lf 2007251) (lf 2007251)) (node (lf 16443547829) (lf 127550328897548) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378251) (lf 3473791) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648923) (lf 131956025983066) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788972978204) (lf 122609103241290) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727732084845) (lf 828755793682972708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826959) (lf 119856431841296) (lf 1826959) (lf 1826959)) (node (lf 56630687948871) (lf 122609640030271) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 8560054936911655288840) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 801732000385220646) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 828755797172748330) (lf 1138823)) (node (lf 1466531) (lf 9298275985030361579536) (lf 1466531) (lf 1466531)) (node (lf 1477220814650114056) (lf 122604674056200) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13282196226605860044900) (lf 846751503984590856) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476885643) (lf 3473723) (lf 7305793462074738245692) (lf 11476885643)) (node (lf 11745452175) (lf 7896125283639350624284) (lf 11745452175) (lf 11745452175)) (node (lf 13893198023) (lf 122605479362580) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 1098971775351734284) (lf 2105585) (lf 2105585))) (node (node (lf 15944596496403) (lf 3260771) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460757) (lf 119858981978166) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577650887) (lf 1004411580500721714) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 7453232284685629177876) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521685) (lf 12080930868) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860061) (lf 9298140907827865796680) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821409) (lf 1099005865245966440) (lf 17248821409) (lf 17248821409)) (node (lf 139105000128700) (lf 846777889042399268) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 4630683653) (lf 3522841) (lf 7748461271151486107698) (lf 4630683653)) (node (lf 127005875364007) (lf 13690830872) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908937) (lf 122606955347980) (lf 1908937) (lf 1908937)) (node (lf 7315742763) (lf 1044909887589253128) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3375433) (lf 1098981670956793916) (lf 3154255887)) (node (lf 92484965266054652776169490) (lf 9298167905236374257692) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16174915785) (lf 105015977410596) (lf 16174915785) (lf 16174915785)) (node (lf 16846315699) (lf 101162317971468) (lf 16846315699) (lf 16846315699))) (node (node (lf 810733704834072708) (lf 3506545) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 9150566947541339553850) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1004410481660166204) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 846758099980615700) (lf 17249018101) (lf 17249018101))) (node (node (lf 846764701413228692) (lf 15033720928) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516151) (lf 9298276018015710412876) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1044909887320064008) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 891820483057057828) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 945853785531105330) (lf 9597689991)) (node (lf 58827831894059) (lf 1135024762163740696) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455051) (lf 6174531596) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389501005) (lf 91262015537164) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3162451) (lf 1044943972181180486) (lf 1187857)) (node (lf 8929061900174174208146) (lf 7600959373956556062766) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63227757748243) (lf 127556167467044) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114419) (lf 1044943972181000204) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301653) (lf 3187075) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639157) (lf 117661569302606) (lf 12416639157) (lf 12416639157)) (node (lf 53332555817037) (lf 945864779774967878) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255135803) (lf 801731996492808228) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 85771570872336) (lf 1319063) (lf 1319063)) (node (lf 97926681079912863791333380) (lf 9298276029010826690656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 882780298319003656) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 115454895603748) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740205138888510980100) (lf 3457327) (lf 882806689282687032) (lf 9740205138888510980100)) (node (lf 4093943821) (lf 9297969746852769595420) (lf 4093943821) (lf 4093943821)) (node (lf 59929625468997) (lf 747678908379611156) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911055) (lf 846767993437601804) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3178845) (lf 1099005860212736104) (lf 3422724115)) (node (lf 31339638464533) (lf 9298059832039456702516) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443400341) (lf 1004418176765280294) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 1099005860212703244) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 9663963152) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393243) (lf 136354475212896) (lf 138001394393243) (lf 138001394393243)) (node (lf 778331) (lf 115461539463250) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 909820588183601188) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214830097) (lf 138548129792016) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 666607518017028104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 7305712368694143107080) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 7305757421183091310630) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3522833) (lf 7305793452179133595690) (lf 1335435)) (node (lf 30239724199943) (lf 963856087935844376) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512069) (lf 1099000913752653832) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860028488) (lf 9002893888271801679880) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1140957195) (lf 3547567) (lf 8560172059089269456956) (lf 1140957195)) (node (lf 16040452239) (lf 9298077833243826683932) (lf 16040452239) (lf 16040452239)) (node (lf 13893165199) (lf 122605479493652) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 945853783786012684) (lf 7852679219) (lf 7852679219))) (node (node (lf 29138736029701) (lf 3211625) (lf 29138736029701) (lf 29138736029701)) (node (lf 1098981675319574676) (lf 138550679928886) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 1098983324385181746) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122617) (lf 9002776801278559600660) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 51131384569877) (lf 13423108168) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 9298276015816687157320) (lf 8389107741) (lf 8389107741)) (node (lf 827427) (lf 666607512983797768) (lf 827427) (lf 827427)) (node (lf 1056879) (lf 945857082320945188) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 7231970451485188653106) (lf 13221666949)) (node (lf 1368201) (lf 15033171992) (lf 1368201) (lf 1368201)) (node (lf 50033081294923) (lf 105015977410572) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 747678904554258444) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3244363) (lf 891820485607211076) (lf 3154239495)) (node (lf 92487031319406406267060242) (lf 98967723868206) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16175079625) (lf 122608700391460) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867123) (lf 103360267517964) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691192343) (lf 3195253) (lf 3691192343) (lf 3691192343)) (node (lf 135801968320663) (lf 119860189937736) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 122608163848252) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018089) (lf 882786898073387028) (lf 17249018089) (lf 17249018089))) (node (node (lf 270363) (lf 16107044931) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 9298122896727891165262) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 6567707497755597504520) (lf 1990891) (lf 1990891)) (node (lf 2056415) (lf 1044942872669356068) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 9003056040948131495986) (lf 11208351879)) (node (lf 129205167022219) (lf 1135026961187029016) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058124478226456770) (lf 127550328659980) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211047) (lf 103358119837708) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224988445433233416) (lf 3293523) (lf 945866978596896842) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470512451469747699730) (lf 7248535588) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 111056849027084) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759285257) (lf 3416479) (lf 31337759285257) (lf 31337759285257)) (node (lf 136351858475188) (lf 136353267253326) (lf 136351858475188) (lf 136351858475188)) (node (lf 51133398229021) (lf 1044943972181205062) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 891803990382395428) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 98965710602256) (lf 1269911) (lf 1269911)) (node (lf 13490495621) (lf 122605479125012) (lf 13490495621) (lf 13490495621)) (node (lf 16443580645) (lf 74772964999176) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 127550328897572) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9731907717) (lf 3195187) (lf 891813888537444408) (lf 9731907717)) (node (lf 1351139265865924644) (lf 112160655638556) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 12249052438445024641036) (lf 1004400583371014164) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974385) (lf 945847186716147724) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 3342685) (lf 5570256915) (lf 5570256915)) (node (lf 64325524299813) (lf 9298077846437966217268) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443285653) (lf 105014501408806) (lf 16443285653) (lf 16443285653)) (node (lf 7986798647) (lf 801722100888141844) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361547) (lf 1008895936393117712) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 138555109113976) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 115455969452114) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 93465736462372) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830161) (lf 8265060158517142978576) (lf 6509830161) (lf 6509830161)) (node (lf 118211393167559) (lf 1004393985495842824) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 9002812823478508863496) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 882796793678037030) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113e1e2844e88930f1422444e1878e13822c6c5750b1916262ba85888b1715d42c551e5842a47921c1c3bb070544fe2bf913ea3ab08548ea51d38776474a11cc1ff0b1d033e0678238a3230f348c851978d72465a8aac3c122a9454e10b9152a2fb0ed48be516d878645b28bac3c922e90a861df82a08943160c2504261842a0982132c21504c9098e10a826287d30f241f4454d8afe1532233c3cd08cd11861e6846088bf0f3422f510b842e442a1a1c3bd06850d1e1de834686930ef41a4438987760e221c0c3bb070108ee109823a84cf085413342d1842e0b4216ac21705a913ae1e784ea88130f2c20445238b02148a1a0c3bd06810d161de834485b3085c16c42d3842e0b4a16bc21705ad09a610a826888170f2c20544078796101a201c3cb080510161e5840488c70f342314465879a11922aac57f0aa915462bf85508a9f15fc2a745538afe154a881c3cd220547861e591e0a38708548e141bd842e06f28acc3bd22b147e62ef86f0a3ef05948fac9071067253c41948499092074a8f9c03707b147c68da83d8a3df16ec378487d90fa255c49e86ce91d324344744889929e22228f6d1e90d9d47ae36783d923d322a44a151e781ee475a8f2c297012609928f1c82b1285180e30185fb0e89478603386050815477e06780cb00450f661e083d8a3bb07e448781a7108b227c42243838ebe0e0a2c8c5750b2119b6337866d0b8d476e483894d929e25326e1cdc323b6067c0d08d9ea3b7371c0cd8db49b87370c6d5819d1c2547663d987bb0f1d475e1e08037024e46d41ec51d5879a191c2e3438587760e12435c89d10d517fe30185ff0f990aee10882baa3a71d7c1c251798fbe45e28e8c5ed0096186c8e7c079239b248c404c901101144ce1e5842b0bf2101a439d13310e5472e05b8292a39308041d291c4870f0eec1c351c787761d7c1c351c5830206e28e1c6470136099a8dfc7d10d8a1e0a764c5cf0c352a3e33c86750b8d27e64fc80a7151d11ae764846b1d9611b4778446b9d9246fc2358ecea38310542e783d8a37f11c47644ee38932119a764cee31dbe11dc76451bda21246f456c835115d946f68848a2aa37711cc23790c8a37300cc1edc5d507b522a648088a89057240441551b7878211e40ce915522e246d6455882d913a20b28d9c47708f236e28d8c5b90b761daa8d7c7c10f7a1eec11b834903ce0a8211cc7c10f7a08e415051ad8cc60ee405b8290a3571f4c3a586510aba1e1434491a992ba257c49751a78cc6194c344458f8aea1f6c2c751a590d2214a8d1d1870fba1f328d0c3cb0b061604205519f854202540698462a33b255c43e519b8ca619545d85199a332176c2eb90d0a3333f042e98fc2a32f044c275432d876e0cb28cac8031145464e01683d6859f008c88982cf068946460c1817f08c1463e4b48872a31b241441ec95f1079462e3459189a26623328c3c75b0eb2171a8c2c63f0cf9460e0e480e0a3031d743ca517f82e61512485c90d121545f63ab817906d145ee1dd876722f319b43e651778afe0eec3b487cca2eb00fc1f451738dbe1e4a0dec6b902260b520ddc1bb03aa06f28b8c2ef01ee04a28b7c5d1043545b62f9805507f545ae03b891f90aa200e4ac88028fe322841ec410791461fc448f8106a2d31d7c3e651678fbe1e3a8b2c7ed11410f4e1e083d2a2c71ddc368516187820f6a8afc37303e1249e4a38926a2bb0bfc8adc7790da11fde3fb89410da145663898151068922f645e89571141455e45e895710a545562ec803707b5454e35b876905ad454607c8128a29f07e40e9858d108e25a4481514d878e1a7407c84e0a29704a48a4c859105324ac414514782821bd40b491458e56450e41a890d12a545061db813f0dee0cbc395888712d2252289fc75d0aa144f6399873f0f9944ee1e686470136118a3fdc5cd100620243f887fb127e248c36781078b46186a082c107020a07c289cc87d12ae24f2897c61b10bf44bc42f47998b0619ec25047978f2e1ec43cc5107842e0c3c88348679f5209cc7b947ff8ffe219a89bc8651167240445951358f5e1a2c4b3913392d224b2456c95711791fb63f688aca26322b4897c95712393dde31b86351eed21a64ab8868a24f247449e912691bb1fdc46e512d8bda0fe2895c61b22531fc448f51278c36168c36448818fee2202457c7f1115d447e016802b004e00a488f5125917e251c46d486190c2256443f512392b22182461c7fb118544863eb8726a23f38f488ec4fb1cc1446e4ab885ea23317bc30d511781ca4456484881b926a206a0a7c2010369052e0a5814f0045444e0a68149004544463ae81830aa1443e05b80e2a21b195c055848292b722444b4895aa2170c1c08482d4a21344241a9834f1461442658e834d1485441e08486af05a944160eb81df0371440e0bf818308c941c6881908308f641c2881c47508de41da880c5cd0e421b2287fc1d903c206e287ed09105fe3e8275fcebf1d8611e485a4ebf88f611dc75f50fb86620d7a031d0fb21fa018a74dce9b1cbe0bb476250fda1fa3ed416f9044a1f743ec17a82dd05e23e5287ec2e305f23e12031c06321f743ec17482ff1f0543ee7d382e52079018e7cb903305da41b202fc05f00c607c21eac3c107a943e687c90fb004e00ac71e50fba1f236f40188d9ea1f300a401780351b41) (ReplayFast.packedGroup 6 0x4ba60b4883511194b9e35b8550a5cb00ec04052e389264b864688908a5bf05f409681b4a5bb0ab48be519f82120b423c1c58d233e1e0a96dc4eb0a014b2e0fd92a8a36f1f548db51ad84a246b4965836aa5b31c0419652d788b64b560c58552a5a7006409b48319062068a968c7d303ee194c92ec0a722c5233e92e88cea59f20e446a52cda396038a59bc74d0e962cda422c84503514b2e449887492cb05c43a689650351487e329921ea59301242f79172a58f0ed444887fd06d204e41558344a58b05d41b452c3902622aa960c8bf0fe54afe30d92bda252228a942c3bb25094aee01d917900454ae68cf858ca56f180420452b5907a06a291ec26504c2191c91e52b391ca241a958d27309254abe88a926e91df23bc48252ad81720382955d25107b14aa633080b922c54a9e3289274a54b238c4818590a54704f409d82bb11021fd2933c17124cd4a860be817f0045499e1cb9266a53f04fc0b4529d83e20ce4150529b9036211a94cc92d0d114a5e92980e2a38f06048e3529583fe1642949c59123ea05aa948c8bd07b14a3e27f8488a4ff198c05b89031212463c40d8933235a49fc070528d8f661eec3ca528b8fc249da385c70b0f994a2621f92878cd2124a942c763070a4a0e35987cca50319a4148527f84ea1a2293ec61b24f744a442a52798d3e213a93bc75f0f2949d605b866322c549ce8e580e0a4e3241c45c8418a4df02dc070526d8ace49ae3ea858ca4d305c4933c74d06d549963ae922aa4c722ec484526184a20daa92fc91524bb2394287525b80e6038a92cc75d244b060c9125201a4021a2292bc59123ea05a292ac1310369494e4198818a4a32174455524f80e60394926d1150b21492e8c78814a493444c1a3524781861252922c65322c5490e2b39212a4831da42aa521383f2029c11c92131212072440d80e0a47f1c040a3850ea41f1984907523d831a154a4b2c785108b21144b2523b82f21d5c1b552398db61e3a91bc1790a8948d6229854ea4671f542b18657236d48c60a08168a45f145c916c017081148ae0c18552a453198424952278c0a1022912c4530aa5484e0fc9212a42b4854249521f8fa6487c11c51fd8e9a25ac3318251125a463c44891fd0521488e8c78290a443114c346c18d0ed2154a343c68d0f3e1a1a90fc905121224ac499921d8f0a1e94344521b84a20a4290cc90b0b21485e2c084e32221485621e8488a42708e48c681a8a423242c43c520f8172124a906c81b01c5482e3ed866124021a2a904c1710351481e0d4918d0b1948163ae8552a40719841f68494906320f44185201a3a216428ffc3ed083147f60e4836aa3f716348e8c90b126d45768ae80e2a397233440a51c18cd20a4a420c81b108146ee46e88a6a37346a43c251b78b1a469e3c2919f925624128c9c23923074454071517f9226240a88bc1ff0156445c2c6517980ae01640f851738ff2212a8b8d183035145be0e98916a2c70384344915d903e24e28a7c5d923d5450605c80e2a25b226c487512782261ae416b47f18bb21fc2771c3cd1dc50b3e1de82ce92e715d48a74971882647424b7c3cd233d25b62e6912692d71f4c8d3496986a245024b3c5d322c5257e2ed915c92bb11d48dd495988f646e24abc02d2381253e3ad9178928f0ee48e543db87820f6a4a0c3c1232524ee01b91b6926b15dc8bf490d878644b2480c20b22dd23ce01b9170913f1f748b942b784220ada148c3b905210966107825888a30f1422843f587860fd21fdc3c307f50cbe1db832e845708341154227841a089a114c20d04510896106822485270ee4149428d87720a32226c3c508990cae1db832a86cf0ed41b3428f87720a3a10dc20b04350afe10882be857b084415e42b984220ae21ebc3c107ad137e1e384de87ef0f0c1fb43f987860fe21fec3c307f9136e1e384da89bb0f1c26e45458aee1512249c57b092520e644f88388207227c081489b913e226a43dc89f10f521c644f8870906f227c41b481f913e207a0e9c90d03a5210e48688429197243446548d3921a234a44ec90d11e52076486881c906b243441a400d913a003242ec89d10b9204e44e8812901722744054885913a22123fcc9010ff123f648088fc9023240440848df9202237a499c9351265234649a88d0917724d445d4877926a21da437c93510dd1a9e4a786a691cb253c47248b9929e22e2495c95f12b923be4af88ee9193257c464489392be224a436c95f10d9244e4b489128ffb25a43fe48ed92d223b2471c96911c523364b488cc912325a4448488792d2221a494c92b128123ee49588fa911f24ac447417b928e05ea47cc94711f122fe4a388be901f251c407466b92b219aa427c957109d1fae4ab87ea91af255c46b47af92de1eba48dc9730f5d24664b587ae922f25c43d7491592da1eba489c9670f5d1a9e49d86a68cd724a433545af922e16ba488c9150b5d214648985ae909f24442d7484d923616ba425c9190b5d074e42781d2908f21340e9483990a2074a410c84b03a51ff642381d282f720e40bd41039042040a006c7fd00191fe63fc800c8feb1fd400647f38fe600323f7c7ef00191fae3f5800c86d30ed41b4436b876a0daa2a1c5770a8514262bc85088a1b15e428645118af21442285c5790a15143e2bc850e892315ec24844958af61252225c3c50895)) (q (ReplayFast.packedGroup 6 0x324e1dd83bd05b60bdc16986af1a652f764549160913b326c23b8c928887257c610889d1886110c5ee519f8d7a4e442804bdd985e00e406b82f70436216c404915b18c2092c5f9489d988600e44af844327222f746288c21187622741848c6aa28f17e4a08489d86062272184c3bb077a1abc18482d2913b086c34e80f9078e30bc10683b310a6216c42c88d7105624a426f84e122a2049c36786d10dea05043a5856102e607d43e8872b228e254c024889d03a61fac0468544a2b701240af8074a20f1a748ad495f8886310c1de83bb233e0b6c01c895f1b2f4e644a2495f877a0eec8cf830b27ba441ca098d9712be092c69d495f8d32257c1258d909b2f092c6cb5413877a0eec8cf82db27ba1a6488394130072086c42d88a922c21b3c6cc84771b1950563289162a8270ef41dd919f05b600e410d885b11520c1c9ee85b50b760f642068717185e087412694118d2a18baa07c04900f1110e1dd83bd188600e4221910727ba467c34c82db060e240442c892918d630eca05c7210d9d110e6108c4300720f0461785ef2722502c480885310b622a4a07915512ae0f64206840f11ae30bc1068c5117e6312407c869d00ba213c26f84e10a06110c20284971899503e01c890110b622a41e083bb077a31ac357895707b20b645f9840d281b004c00c9392a8174e441dd83bd05b60b4c3578500a813222440c54078a72113aa02c41327a94ffe06b939d877e0aa2617d3ff185e4e74a02826d04f63432a02cc2f273a4ffc619826f18c9500e03b91cd0c313026604802d004e310a604cc0900662fca9e1cc3327863132a00c5ed0c314ffe6148cdd27fe09d465553ffa73a30ba9fec05b27b14fee07c8126a7f3086c92883d6a7ef2c441a88b44a7eb16fc13453f38e7618ba9f8c0f701f232bc9c88ccaa7df14d434e87170d9d4fb617c821aa7d700b41ec919500ed4fa6459884aa7cf22841ec53e58fee22c29f1c02d1156228c405912900f20d44764539d87760ef41df8263273a09826a5cd4b0ba2173c65d4d4b9a96177466b48d191a2239a9f0c32127ba0c6a9efc1010fd54f761dd83bd27b7042416c53d9807610e404053d782824c7c8a1d14302c94f560258078a7a71c8457653d1806a057c9a753cf8b7e1bc293dd27b0c2d4f368949374a79700e4955d2ab04354f26025815f00f14f1e45483d8a56300b4209885b1152250423d846d25614f16265852d09914ac62f684130096214c42d88550fda2024894890d00f201dc30c81fb01721a0495853c387760efc9e0c647013609a29dfc8e9122d4e9e9d384dea77b00ac1768900a6cf4d9c4b353bba4f618629dcc637109d4ede00783e896434edc59052198b72118a446d21911194ede1a88b52a4fb174493e8900a76b00ac48053b38bb64ec6176821aa75f15ec06181d2a75b22bc3f7514981ee0bac8a453ab84da31ea9d4c5db1b2d4e9e46f885aa74b1f040f193a389da15429d0c60500ce08ea9cfc03505ee057c8a4539d8b72005c11d539b8eda1b429ccc85d04354e5e24b913a87eb17b41fa539580ba10229c6c19127191b2e42c89290d952b0e561835114514e4e0768080a7230eec1de811382261ae416c538f807a0fa29c6c76d075d4e2e5bd938986a22c6a9c3c3bf270b1a541545383925a1a2a9c0c12723c61b3a653c6af05a530be6178ca699ff0ef439e835e985f33fc13d8c2ea293049c8a48900a6ff104c2f6804b07f54df601a812726f7452410d53798f721f1c9bbc4f90e894dd620785ed1d914cc601c9330a6e7144c21593718bf210229b7c6a50202137a9b6d36904354dae49486cea6d31b3c9b3c92910b14d9634f86cea6c7445494a5361876a1d34489535f95be0e44592535d83fe27aa941c6b725054d6e3a68784a6b31b6c3748a8ea6af1bd4391528781864a1a9aad2b90efd4b8e0ff80b925c616429a9c20103714d4601585db05f24d3e03c934d923e086a9a5c049005a01e48ca83d4a69305043ec934783fa4d160b28833120e16429a1c18d0ed215423c1c7d50f05028e051816f03514d063888348a67f1f542ac858ca67b07fc956533b87ba140299cc1410dea143299bc889112925962b48964a66b2174426533385561af418f53318bba0f624b2c39712c94cbe889802305860d12996c6610d114cae0fc81730ab6481a994c351233704fc37b832e975b466c5ea865717594c9e3298788a64b05442914a278ab2289a991c74b236d4c860fe8168a63f1bd439350c388d62574861847b21c94c76088810d03e14c6e2b185650aae2aca98cc65514cd4c5e98b85630ace287298bca4f0aca289a98ac13303654c4e3ec925783fa495a59ac74d0e962cd2988c181074206ca987c3bb030207c2986c181070d11660c184590aa54a7e039929ea617495496f8022a61308b415052d9828e4b62983c25124754c160d88104a57f4afc1eb51c7874a471a91bc757246d4c0e0c091d2a603080c8e252ffa5ae063491e8386a3cb07848f28386a35b1d5c8d6529992264a628b8c1f7103a210c8b852fd817207dc936d26d25f7445407052a98fb607fc95452f9828e1c040e9888d06594a6e94d80e0a5ef07fc92680e2a52f07dc08e8073252e05aa973d2e7030e0b4297ac04904554bce0398168a5cf06f497382d2a5e3191413352ef823a07d40d352ed83f249b2975c74b0f09) (q (ReplayFast.packedGroup 6 0x1094631949d1b1e1734a538d6f1a9211bc8b088a32252305c6ae804b091215f42c193eb0c32035c33f84caa95b10e429a54ab8afa16042068534a95300cc27d8d48a94f16042c185ef0bda33e48f08d5ca94b1f6c90054a3a3a21a22a4ec4fd293a327aa50c5310999088629c8220a93f44a430a549d84f631d2a4dc6af02120c3c16b5499929a2452402c80500ed525e02a85f307f1525634e91e322a1524e46e87f4a9231fcc45f9428a8ab07f43ec858d24d3476c39548f5809e1faa478c69f105a17641e082ef11e603dc36886cf03ea05cca2a82bd057615842a18397027e23c447a8889113620e4994804d24d1523e2be85810ae615fc2c18bc51782051c99c80bd291b2394410548b8e2e14d2a44c05d2341112631a84710a7211223fbc7f7114d521e57d8a710ab62be2a42c433271d520e2df84eaa84f509c45554818afe160ca3fc09b0c8e119aa3ec6af05ad51ee2838505091e12348b740c1892a1e7c2c640bd817a03043f5547986da0eaa9bdd37b024151de2c0857f28b951d627e946ca8e70db41d4547188f245828f1d1e30da151be1d3931494cb0d141a382c514bf08d42e34a27944e299452c856714bd29962ad856114c94a060619280a8db1efc3db878ea8d71bb43c74d95a8ba140266cc42d28ad318e6ca8cd918c551a62c0857f0ab2159c5525467a36a048aa32c0f90d3a45ca402c80f1009518e3ed823928c347443454cd984f63362965c8ab10164b2c9ea545f9252248263ec69f01ee0f6445088ab114e46744168c7ca8bb0f3c8cb545b8606086a965c8a3225222ac40588a10fda17b4a18804b0c324b2c03b4c4b98964784618545780ba10121c3c769031a0e1aa2ac6a30e9a0af2a28c5630e4e476c2c6522780ce489aa20c3a323a5289e5108a27144545a63ef91689c43165407584cc87e74af430c4051807a00fc009801109a20f7c1f194550d3a0fcc7108dbd17fa2fec07c944105b636fc18082fb1baa374ca2882d105ae0cc46e680511bb6118c24b8499283e4a0c3a085930a690146106803d007e36f46ef819d01f21a7401283c7011211cc29c946111c2236c416800d11f2048c028856f0ada1dd492b54519bbe13441b693431b9e11946ed85390c7a13848929406a88300f401f8dbd01f21a741f18025002251446ed84650a6e1384470882d2881514601e803f1b7a0094a2d5441a2a24e660ce8dde9c430094a2a939907c600f4008827b1c4150de02a8228a73300f401f945687e700f401f83f301f24e621f9c03d007e0fcc9ccd4571b790fcea2a9441007a00941f982ef2732516c6ed539984f60094a2a83e3007a0044710d4371c650fce9cc94630bb60c0c01e945d28be5104318869d004a0f1c470884d09be38841f9821b10a61fac0448e289c430f7c00785b90a0610241819441007a009471094511c454e6601294630bb60c0c9cc5463807a5104318869d1bb6518446d88bf1bbe501e0448473280d518601e84e10a72377aa2fc20b1bc5517613a80250ba6441ca2085bf007a004c13d8ddb1b9e37446ea836d05ae0b6ca2dd4511bbd5106a20803d0c8e09eca2cc26d1be1510601e8647288136fe6df82ed05de36f26dfcdbf06063742a20d4411bc5515e13d8dc8a8ab00f4a29cde504f638eaa28c08901f2067423985390252208c45688d7089e513e2d484e0a89b1a843528368a89717e4203544985ae511e2df8266a88b0db48e1544391ae208aa20c2751b9d50fe46f8882a87b137c00383faa8770db413354398eba1532a1bc3030d3a03e40ce91511046235c27085370a7209b47148df1286b191c23253dda7ba0af29dec5ef009208a29d3c69d02024e9c9de543386da0b5aa14c0890c6a50a2a18c5ed0826012c1fc51078602441c0cd894310564542a17c5ef25e950b62f684130c3550ae89187eea85311d42265427905a049aa12c47b07ad507e3899324a60316cc2d88497080e46ee00b84629a3f0e949804d1b806200ac6d64ca19872316465084f718a132862ee803918ca328423b822123764582650cc650a7209bc9e1489d9852227461fd41f187d31f649482bd11e60e5c368489d988630a41848ca11a3e31f418e85dd00724e3442d882b115245843e083bb0f7222743c783ad032204a407b8d1b08ee347268fc5dd0072347a9c6c5dd0072086a68fcc2f1872308461d80f705d60c9410d8853233a0aec35284ef18a132866148c430bba00e41848c39184203dc1758ca118d64deca124ca18d3e0bac07b938c98fb328463e83031a3d509618983bb077a04a40c883ad0dbe0d7aa11c5db0d3e086c15d93dda33a214a430d3dd10a6086c2ce85990576218411353dda23646749ee538d806a176c9c6821aa84311b4632538d8776216c42c882b125204a49c686d099430bb41758ca08443040435284e0843f30bc10683bb077e088410f884d0fd618c40418268a83f09e4632541d857a2214426541b88ee0f6aa0cc7c10f721e3a026c20d0116013400654178a721382a09c7ff11554f7611385a30575467e37683ae86130c246144d338fd6208a649c7c10f721e4a221c15f0885257e88d8228888710548eb4309861217742eb8d4c86134e441dd83bd12be310c01c844318a2308407c8d3318d61abc18482d91876324c00980190436216c41588a9024e0f640af840d01022fca699c95f233d) (ReplayFast.packedGroup 6 0x44a445388fb17be16042b9857f19220f3c8cb8c7f01fa066437a8ec88333143447588e5107224540cc85870ad9014e3ba85cd006651c4453892911421fb41e28bdf0b0215cc2bf85390a7a32441e7919718fe084434f87530e321c744278639088e245c47487af0a121434207805307f11ebe2be85810b062eec2ad8aa08eeb16042c185ef0bda31e48f08c8a8ea71a7c36782ed18e916a66518c630b9a13b4648869d085e1d4c64585ed0b511d4e2c085830806179c2d4c00b0c6a327a26ac8af2861123627d8c17293a318c27887af0782173c019847909aa12346b48d750d3a45844508507109e082c66445078b02160c2f785ed19e647846aa448d88f200cc63185cf078213c42c085730b0602243ba8bef1b061d4c20a89570a0e228445588a30fda446c456880b102644a4227844d01b614f42468d5923c233dc2f78049285e08a49a5861b0c321bdc331813f0e3a14fa246c5ed009612342d4477588f200cca0388bd22c11d4e63185cf09e215f42c08c15127e45846ac88a3225210e429a871726e9135627884d51ad218d46c045a987f6186c03c87190e3a4efc99c4507882a173c02289d489ab16a460b949d0f5e11e40198c630b9e15cc8b088a111561fb446b88130eea2fb46ba8507181e105426a84e10012001c07d80ff0ea6199406d880513ab03649f54805a59e124a06dc4790066066406d80ae8ea715fc2c1943117062e3226ac41517da11e401985cf22c2228c89488a122361fb42d085810ae6160c3a9853b09aa50c46aa91e119e60124a1782292696186c9f586190dee198c09f871d01b2036c8b744d58ea610545f684790066173c8b088a111ae1fb42d583c10ae6201452984d5017a2752529c57d0b02294c5c88b83884a35524eac66517da15f42b98489170614c45d787190e3a301c48b48058cca1d4c23c80330b9e458445389290b52156436487190e3a244c48b8903180e070c2c84507a93a1dd46ba8bed182e1ebc23c803318c6173c8b088a71252228446b87ed0b5215f42c0806b100a1d4c49f8d55081e27543328a530a0a141c2448bdb0ab2341c3644c0791a6124a5edc57d0ae62e0c5258531175e1c8438e8167178320dc48d4a538b521684a1e49d5927e3554a4b8cf308721edc2be85810f8a14d41218744927f16042c18cd8900b01ac23c80330b9e458445388fb125222ac40988a111ae15f42bf858309b6138400480f1028a4bdc5e08a5303fa058c21c882f10662e344718907081e16443ce850e8eeb305ca4e87af08f200cc63185cf22c2228446b911b0b5216843db857d0b0207740f287c5011218f429c822109b6138400380f10eea34446908ce7100a307c01d84390a6a1d141838243026e340c0dc822b06da0c8c1684805914644a4455885d101611e401985cf082a2f6c4808619100a01e43eb835327ad1dd62d4949d182e1ebc23c803318c6173c8b088a111ae14e427080ff09b605140788007115a022422582210c7a228c89488a711f624a445588130c62168449f947b13aa1b243bd8bdb1806301c600877506da00441334bdb8b9e52c24eac5cf22c2229c47d88ab10ba202c38e87210e2e15f42c08535295612e44ea856b0d8a24024eac40d0ae615fc9a489d5017207fc2c8807912062f6c3fe54ab8afa15fc5d49349149151ee04492f78afa1604035803b1a0e1dd636486cf0eea0b6c09b8191015e15b4895c0b925ed24fe2d4949d182e1ebc23c803318c6173c8b088a111ae14e427080ff09b6051407888ad0112112c45388fb125222ac4098573127e00ec89586c90d9e1dd416d8137032202bc2b680b903fe16444818be10ff944ae2be85811a0f1c5ca56493fa93a305c3d784790066318c2e79161114644a42be8581127e2ff420a948b0b42186a49fd49d182e1ebc23c803318c6173c8b088a111ae228c89485a1081a186c631871d0e3216a45f08d0717f91ebe2788c630afa16046a28d531a8e173434e893f0e2e14d421c910b00161ebc65f400b8a720f14a0388c111862374425800b09c1442e2c085830bde17b45f4ccef23c2350a3d7c57317d218e463187190e3a18ec3d789330c6a1684018840d0d3a17346058d0711b244a434486189a0f18e42b9863b122e23a4485840d0a7211cc044857d0afe160c26d84e1000e051407f850f100a1644a3d8bc0900b066406d8805015d24fe6a984f11a8e1a7463185cd17d215cc88594ab1a2a32fc10594af0b4218f468394b5225624faa5ac6c90d9e1db43bd82db28f234daa57c5390d3a17341e294071182230c49488dd10961b2426d84e10bd217ac2f687710eea051492f54ab8d3a088446b893d0d9e0bb465f510b89e2351c63180890f6e1f1420694ab0e8a442c6a184131816090c677820d00aa52bc68a94a9006232faa57c03b03ba07940848307026e06e4a57835b05a152be1b694aea967446c11554af9a0e09b465f510b89e2351c04485810b064784201840519de16ec021805d041a302c01394a91a2a0d6c88554a9878a088408094929b1f15f46b7c5810a6914fe29f853d22dd35762c085831a0647846b24d4982120b5a60bcd6f293a318c6c794a909f6352423785cd22c2228c89494a71aba1c5c29894af182e52c620a861aa95f15f42c194af0cfe03b426654afa94e185a6aec57d0b0214d421c857d0b0252a427d85352956)))) (q (q (ReplayFast.packedGroup 6 0x501a2d2c3cf19ee045408c81dd03ca13e46818cf90b9a1a7461881b5033a16942438cf31a0218d400545a599f2340c3df87b71a021e3c23e8777153d0f3e1e784ed19dd0f3e478840d02860f0c2e787fb07b2229c49488ab105a22848ce85810afe0f3c8cb8ceb042213444578be30ae613bc67c8d0305de1a7c2d248f1828613b467785cf0ff6103c2768cef0b0215fc1e7919719d615f42778d0305de1a7ca4591ea915f16042bf80f901ee33dca2e8cea8ff700e4654477584da32a2121c0292791050e12181428b4b23cc8f591d70da20aec0ca819711e2159ca4741438b02160c0a142438c12090c5ef45a3874a1e4a283c5810b062fa2121c5070b462f542d2939f048608f45e0450781f203dc2838bd10d721dd2121ccf10796168c5ea802b0ba2086c42a912910b224a442d88a90afa16049cf8bc10ff6103429a87170e7a357412186ce8ff704642be858107b2186c6778717083e14d22d2c2f7178208f4680827b175d168e49f8bee8a774eec10d45078b0215fc07880f909d62f42121c5810afe1a7434f8bd1232e1dd20ccc03528b5046630485e70bde17b408c8bd52912066452982431782309427e8d5c8487522460341998bde17b408c8bd50ff633c40cc82f704862f0208cc5ed0bde18245ef85ed0bde141c6ae8bed2216105401687fb17d617ac2cc85a30ae60bbc1ec88a11156235c416880b0eea51dc5e8811901f2137c09184e102e6312a08cc5ef0bda141c6ae87fb05de1dd4a3b8bd117da442c20a802d0b320f6445088d70b460464270815b0bda17bc5f6910b0a0e35743fd81190b4a2fac0aa85730bd6168c20a802d0b320f6445088d705de1dd4a3b8bd109be143c47588390a76529a3bac5810b062f6a2d2c415005a16641ec88a10b4a169c02287eb01664faa283c5ed0bde2fb48858415005a2fac2f585990b4616942d385810ae6160c27e877509de0f64a538bd1114203e446b84df09c214e429d8507290233b40ad81550a1e23ac41c80450fd6022c4574ced8bde17b42778bd1294e168c27e877501f22fb48858415005a16641ec88a111ae138429d84df1156202c4168beb0bd615cc0918c4b80fa01e40fb8047008a52342874c258ff60be40cc4bed8c1233642f685ef17da13e46ae4bed8ff60c0c0cc47fb8bda17bc2f386090ff62fb48858c4b19e2090c5ea8c2519b313ec5294c258bda17bc6128d5d17da442c5f585eb0bd216642d185730052066410d885310b6216446b882b125233642768bd099b303e426f812709c21b3c36881410e3a1d2c92f4c4b8b02160c20f8402984b2fb427c910a97db312c01b85990ff617b42f78c251aba1cf466c83d9115621745f64cd98bda17bc20a80fd17a930966258037184a066264bc03707b222848ce80f705764ca48eb4beb8b02160c5f591e117c530962cc8c24989717b42f785990c12294c0cc84fd00723574612d2ab0b32168c306936c982f1b7c1d8482590062092606c035024d301e1218cf097ff249c32c4bdb9a2e478467547fb8bde17b45e08bdb28ee301c5ea87fb00522f4407c8bfe97a316042c18cf723c235623fdc7fb0c122e0a3fdc6090ff62f4452947fb8bde17b45e08d5d0e421edc3e286090e8a301c5ea857d0b0200a40af853517fe103400387fb00f1301e2f785ed178216642d187b70afa16043e2860917a21dd46038c0d1aba1d143908535081a10d48f5910a981b2f6ca3b85ed127e35645e88775180e03e42cc85a309f2442c606885310b6235c41588a909c204a48b0855f294d3036603859917db086c0cc4bdb97da1dd45ed8c07806a06625edcbdb03312ffe0af85ed0bde16642d18443024e442c41584f91286502c6ae4bdb97da1dd42f785ed178216642f385810b06086c42d8809180e478449f8bff02be2f6a603c5ef0bda2f045f687751a2e03dc603939f17a9301e2f785ed17df08fc6784bed8bde17b4304811517bf014c5d74bdb8b02160c20191a1081a010c03c4bd58b02160c60691e117fd2f4627e8609033217bc2f68bc10b32168c3db857d0b021f146ae87450e4214d427d840d221600e48f54bc18b02160c69491e119d92ebe2c0858318952e4688d8800971f012430d885f045106662c0858303312e362c0858328ad2e0e27e8a52916b202c45a4aa180924d3a529c05318492756367945f0c2d1ebe10785cb277118e631c8aba8b0f0404352941c80a71ebc2c38053290209d465648bda57a3b22457cd0923c233a2364c7770d911ebe2c38ce08ea71a74367458780a652042c3463b803a04da31ccbd10ab62f522d5c2a90b5308f4150458784f609b4687453d82020af2284d49f1145136620a8940891f10549f1448d86220ec20ccc5ef0bda050e65491e1198503f62be85812959036e3f584d9109d014e631858103ba07942b98583293a123464b8c8f17be06d465183c5011211cc2e685a9190e00cca3888a11156228c88d88ad1016204c894877500a6113c2d586390c7603f464591e1127e31e45fc8049082a036c3f58ec900f208ac0a187190e421c745e0816481fb328c64b8c870b9a00cca3888a1115a11cc04481dd03ca06d4029844f0c7618e42d5844b0eea1fb41e285810afe103c247814501fa0fec5c7804b08722fe207ec40f0b9a00cca3888a107e203f43f5414589a2140207ec1450eea173401994711146) (ReplayFast.packedGroup 6 0x542c7f34beba31a2faa6dfc04b26fe22d645a8076906b36fc41a550d823a0592a85c2ef06063e42a84d49f286d233e4678494aa0f0d5c19053bb8fae4eeaa82c13f24ad540605685652a01540e09f9052aa0307e4904c393241122363ec888c9063047441854ff8dea143a4a5c92b129522360fe888ca9fb1f6c2c854fb8fb61622783cd091e1d343e6878f06906307d44188164a9f3073424a488d911a4ca2a7bc3a70f2553d61cc8a88a9e710542098fb6a9e304740d5534da69a01d2a77c5ed24f953b601c9160858f0c7416383aea9d704140a954e98dee0d4439554e78dde1792a72c6ef29c70f842f25071a0e23adc755846d1d5d53863be87792121537e3b78912a9bb138c29a54db8be60ff2a6cc0f909bd535e48e911b286d53560a88346a9a7006404054d19dea3b3c2078ed8a99f00ac0188db8a99b3bd46dc84131db1532e71b90cd0822436a06ed11501b950de2f99436a993439c77a846f2199485648588d30b22070c90a54b5821e52d2a54cdc905d637f29eec743295121160b9884525d5372e34f93dc9b7f36fc6e582eb1bfd06b61b6831c835706ac0df81ac82d7138c9a1416782d607040b341a7838e069aa63c2ed1d4953164449052a987159c976918d035953063a28534a97f0db41d754bd94820d4c5bd47fb95121fec5b75433861a50ca7e5d0931c12105483b4f8985de3bf2783cfcb1e0e0bbc7c454bb807a0202a5ccfc11cda11bc7e951a180b2148a8cac7d924d145163298b549713194c32a8b889c7306341c44e27a32a01f24a9c6f7228a46824a4c5ef277a217c30c48359b7e37920bdce271c72103c70f411f8d8a1f4405c857b03f61c9c4a98949106a234c0e99361122605940b4849301ea023c3a5811d023e01b40bd87f2a96f019428c8408a96b0dbc16b54b183fa1bdc09f87d90b22241c4198889129a414c0b282ef0e4d52be4008076a9571f443628726a2df1bdc09f916ea9531cf42f254a78fb252860fe8590a91b3e64a468dd2a93f2194459916ca64f0044993549d80964faa8ffc3ed23fe143ca47c8e3116d52362088f9aa9171ed43e186e50c521d12931d2630b2152261b98266a8f713445ed5345823a4d12a38c3ed0a1d518e0b281c70345517e08482d4a75f041409b4951a75e2542a2dc413082a42faa27d1cd00ed50f629794a0a8474ef478c5417a63a13aa934d2690b21502e1168346a7c71bdc39553d1805a01dc9e4d19512814efe8ed8590a7771a1439593b9929a24c29d7c9330d094dd645484d8a6db4db47dc84751cc14db623d846d1cc94d3e2378ec29a6734cc0945327802e0202992c02d082a2e4602493bd172201da991c20103654bfe0a09256a5f30a1c9de52f780ba101a967c69f01ee0af295ec3f307ad4ac6a0983d6a55703dc5f147f187821fc22c3c3c70b0d4a9610894a88887173c22152938af24be2927c1fd25253b8e0fd924e8b8718fc77142cf8b860b3a94fc5cd281532861848ca08d93174c364528985da508a883c5d3220d497e2ea92b0a48715649915149806a45228fec2f727a147ae3e99326a34307ec94f51978ed24bfa8b4c39523f925be1df896e9a03043c6804cf183f233c25f7c55b17dd2ebe01a8bae9c4310e4710514b877645a2888c03328e1442e1dc93aea157030c9445099873e490a68dc5dd213134660a68d1899e71c4c6794cff8072346a18ac31519fd25661e0895892af0f044ab4cfb8afe44421e7c3cf19f5426601c83d689b3173c26c505f8bea17dc3e650538dee0cb27a8c58d25c212527a1c1830aa13ca617b82fb1bc93c9e03284049d93077c0eb81b49aeb18fc2334d698bfa101a6aac06103e1346611983469a2f02e42484d118bde08a2687cd0f05da0bac7a14d0f9e4e0c0c8294d099a12417c1818f289a130bb41758f509a0f42fc8608777217932866508c429a0307940f18cf9a5060b5a67bc583019207c21e5c213079618148c34cf389de4c92678c55b0b1933b6676847708da42aa676d09d08e24262675c6730b8d33a632987d30d11312e05c8661092930de3da87bd0f1d30c63af82c107460e140ef8340984b155c11c4c078cc2518a5f7c17317d52fb60fc81a697d707e40d44be98fb24c7a5f1c69f05752f7e2be857f17262a442b38b9697b71f640fe92a526712f5618182ef19612a962c0857f0aca156c5d14a978afa16042bf8a97154a155c5534bd181f2505a457c8d709bd1ab607c80f71a3115062c0857f0d5a13aa07ec4f901fa15046a846f18d5e1bc23bac0352296086a2a0c0fd09f232fc13d8c468a0b52041378c3681fb18245c180fd115e050c20785cf023200dc07c83d91156228c416885d22522ebc30d85050a811a861b6949a8a83048c1a981288a0b30b40ce8cd481fb03f43ba8c3d04f634c207ecc2d0286103c08c85cf0c12014c01783d9114644a430d86190fae1c5c455880b1142235c3f688af01f21af42b98be101fa2ff4025943127aa0fec9f5866102aa056c282931f017225244aa88391226150435084e0915f13bc1e78c55115e1824029802f0286103c2e783d9115621740178ccf175f0bdc10d48af847a34b23fdc7d926551dd611e83ce8b4b33540cf8cb8879f18241e7805318610f3e67c83cf19ee169467787fb0286103c2e783d9114222b446b88af186223c467994810eea33a2478c539289e)) (q (ReplayFast.packedGroup 6 0x38429bdc03526f553e646994f8ac1b184c39555478b7a551ab05c2a10551582656f839b168d4ee69dc868a8e5b1984396560783ee0e7c0538844ac0b190c22f56038dbe1d12b00c6df0f2d57fe3ae89eeab5b1f5cad655fd8dda1e5aafdc47108e60a0a095d281250e0496469887881fb03f463140038256000c09255f98bea4fcaafbc7db0faa2df2afaca872be72de42b08b6ca7734ee4391515b8052456a883c02f220d575e2ee95d6ab1b1f64ac6559983f65662abcc7d72af154d63869534aa070d44a81534f8e264d3a923c669248d535638994d488b31d9422c5303874a4c0a965c413259514fe2bb853e81b70f1c06d48058af62012a0ec211283951463e89450a53b0efc94e52a3827e4a8a8d0c05d234156eeadd94fc9ad312746b451f584f63dba80ec7d90b193dce0fe91f49ee33a2c80e4e8d9d1a09ec13a8f729d1b3a341378e609d173dc4745502f9fca40bc77a4f7184fa09cc13c8e589d173dc472f826f1d153dc613d8f70abe301746b455ef8bea19f2af6c55b167d229647c88a4a7f3177401c93f8abd306740948009015d53eeaf495e4a9471f6ca5194faa3f71f6c8fd8688abd70b041c155e99ede09d472e55e78ba2104c025916aabcb3e9475b826d202d3dc613a827d1ee136966d2827504f6373aaf1c5fd093a19f28fbc1fd23ed57866d7840f1b6d5776aee8ddea1bb105420890dcabbf14a420155dd9bca375c6d08dbd127637427afc04900963d7aaedc32106620c7aaecc5d121ed575e2ea85cf1fc957562e885d70bba43326fcc69d0d3e37e2ae9c69f0da1574634e86d097d707e45f54da59b4a09bc6d0502f84da40baa2ccdb928b2378aae7c04922d5573602485d722d700ac8b5821aab97024495255c99f82408c13590a09c4f25040168e26ab8f012c0248e7aab8b012c0249002ab8700dc8a755c18baa475aadfc5d523311bae37585e4ab7b29f41c98b24ab771f6ca3055b9886e0932adbd18f250156d69709286962b0d4458a551daa3a14d2ab6d09304f63e8a8a1c351228548063ed920095ef2bdcab655b39d8209ec7d8501d9d8640741368fb2ab630e4c59352018caa4802ad7c251250156b6a7e861328c123ae309868a91370dac44d88eaab5705cc2ad8becab5353ecad3d1d10d0d5696128828eab47104476b55a182660c82aadc6e10e8954c62f7927c94cb0d5ca9e8a6494bf0d5ca9e815129aa54c452f552b86ae556a9dfc16d2a5543163ec93bf17d1430e0618f5092bb18fc24c845e88d711ac861895d08fa11e4862411f86a61bd40a0811eab3f0154115559d826606ea8ffc0730c261bd40a091fe92b7256c93343918bfa19f21c7c38f07222a32acdc87711155466a8c92390cd956660fa89d696571d2c59555978ab22a12819cf2f20660bac7cb40dd81ba1632934c7d90dea49a2ac8d591146956564ef89f506a6274aa6dc05529b5564e4fa89d306a2278a7a8c7d51ea1518e0fa811d28c556461a98ade8a7b1a7c29e52398f7a1ed491c55278f7a1f0ca93558f881e5002ac6c7d116f1562e1c78b30a573159c95c5263a4c61062ac4c5bd0b8219f2ac3c55b169956162fe840aab0711bc79f55819ffe446ca17557f8ca246daabecf1105de3e4aabdc6af05a955e63ec8b74aaef0bb4795532f8ca22d4a57bc1f903fa286a57acd19265d2bce57b8af50ab22bcaabac5e12a6d069e3ed81a6a97b52f457555738bfa100aab4c5b12ad155c600d8017001e08cc8898068aadf2a342ad8b72859f3464167556d947e07d454354c383f2530aab5c7cb0f7a1f243da905f2a6e55a62d9867caacf15a42b08ba8aacb17549e8552981863d4286bd0d70822431a8afc7cb0f92553ca94915eaac7003c00880d4aac3043c1b782d0a9f31bd41f694f90a1d557e3208264aabb025c0f8555b858251040ef8344aab313449a154f78dda53daaabc215042e26cc71c899aaaab158c2c6535b84ea4d6a4adc95b26b5554e00b840695f3158c2ac8af8a37f1b143ec91beaaa3156c0b989728e534ee4394554f8c82098aaa6c3f127d5552e329865515fd55261f6859125c2491aaa3c01b080d55162dd85bf0cf9450e09f86f72285442e0b8910aaa871f5408e8567034d5316a628820aa8355041a449518fae1b1432889510e49161e1088586aa83077c1c4553f8dda30daa9ec213042e0d0aa9dd1db0e5154e63de87b50f25069e0fa858d120e2414419883d034e05928dfd1bf0b1954de2fa862e99d719dc67551f5a3ea058a9a7c1512a6e507a856d0ad269e42829acd359186d54d61ab9534aa6f1ae41a45535845a54d29a2c13f03fa0d349a25535858a0d0aa99c7b50f860d7436c8744aa630b141a248cf9f8e10447df472d8172233a394c72d0f3a1ca2a97c7d52a5d54b636287d92a5954be2b18588aa5b16248dfc907120a253449587270f4646fa5f5cbeb0b1554ae2688554aa53024c13255278aaa077c29155258186233e0a388ceaa47224c42455218e9a0d9a95cd2b926b553c605694f0919f0fb438088ceaa37546c29a551f81f21dd2a8ec4ed0a45546e271941eaa331ba461b5517815a0e6408e95158aca06aaa45c35d2915450e8a18726aa270db413155118fb20e6c32b86c50ac61e22a87c7d90b2147de8fb858aaa1705441a451dd9a12343c2098834a31b051c2864f07a3ba1632684cd091e0e) (q (ReplayFast.packedGroup 6 0xd1a9e4c02d279142b6055933c99db33b485652af8fae5bb2898c1ff2a1602ac9574e31a26250b2711ce1b1c46103c71854f1823a56aa816c3a520594f9625c8534a4ef17349f2890ca05b1f7c93b4f1f873253c278dcefd1e360bb478f500fa01e0bb481655498cd25522b77c6bd0a015bb63098952add7131426796e981921282b73c3ed248d5b960f287cc90fb176434f887d02015b8e3848342adc3446cacf48f583020e02046c08d11e95b7e00688c508a159f6160834306821eecb3e448f891e13629e4d3c900f1567e2f9959eadbb1eec3c856db8cc6480297dc1ff01c13cb60ff89a9a5f616321e6c66323f50f261e483cd091211ac4d44f239e463cb2b6cc1ff23f521064208beeadaf1f6c0b9811d1e0d5b567f182eb20b55b4e7f18f8f05c63e82b18d6311de55b4633094a4a5a302e433092d0ad9f206c99e56cd82661402b65c2c106355b264669228ad8f07fc07196c590362424b1156c383be075c0db56c1a18e386c85ec41321795afe99e924b25011e660698798ad7b0a9413256bba8fa449c087913ead7319448fd54b9835a0c829b6d36d29715adeb5b82ff1e595adeb5b8f1305d23bfab5bc2e706023e52b5ac1fd1481481e0b88565072602b490352638fb6184c9314f0783f2156c78356b388f611bc6b856b18ace07e48db56038fba580ab57c09908cd4c062439300ad5b122c22655f1a5c2491a7a0c6712be13c967928f40ad5751f41a456a9827e0d4499056a791ca4bcab52d2e1294d5a8e3d886baad431b942f253cf8b664f3ab4fc8cd248d575658d8a41069a2baa36ed5d52bae3f042e58fbe8dab1b5436e85c681970efc065809903e10fce1e985ef07e55a762dc8466ad3750fc15e56998d3e0af295ec5cf0bde4af2b4bce6b033a3c3a9e5c5dd27955a5605c920325c2588aa87c6550aca47ea060c0b9018149c693894fcaa1707fca8748d18dea050433080b90926234428642bb8d3e0b8c15d51f1a3e2000a99bc7132a1522f620a88bd09b13d067a08fc2a5bb0ab496e933725b15a4e00b801127255a468e6861a898f131c15384c4ad1f125c302568d8136191c132568b8b7616d43175301a602125c1f4800f002248642035689892e101ab43c82b000541163f694309e470bb417f83031e453cb679682eb05fa4112796cf3b05ca3cb2b42c0a701c1583637a960c908b158442256838dbe1e3a1c7ca6f071e29ea111d19d041a1a7c07b884f0fd6088c5f1470b8b021c2ab40c563236d59fe94182d8a82b1f4ca0a538182a21c4c116834889d31a7407c9380830f061c274854e81cb0dbc16c40df81be070c0724839876e04fc41c567d83be0e12966c0b9259a312ab3dc86d10e959e621284a0acef02b432b8284aceb173c20a93eaace7569c11c52238386488c496555d84c2024caae56718cc651863ed94612c4559be4d489a5004558e611f94d482030404b1c566d946e2c4c1a68ae0acd7189431485c69943328461454eba9d607c2b34c7bb0a453a56736826b1d294b0e96180aeaccf16f42db862eaccb09f472e4f419e4a413c1758f40ac2b17542e785d921ed2f6632a865717b150ae2dc85b30c5d408e10a96149d1b0b0c1a04d4d9d1a408c7e0826d1d9d32eea1582289887310c65d827b1a99598e2f78618acc3446c11255258cd25492b2fc3d323d24a7a15dc5ef064a186c48e911b233a08ac00382ba99ab083c04387ea98bb317466a4d8b8d2a133262ecc5d04f6362a6cbc5db1b2e5742b2ec69d09c1596e37186d70b8d369e6d38dbb05da3682903c1f9240d59662fc8402acaf28f41a88b16acab06343b4838492a70d444a9407d80fa171ab29c1e10aa949060c692408ec31d843b285c6aca3176488848df91be250ab27c3a1070d593617d929e992b13ec64a564b885a4b928abd15708a159261fa87ed0fe1591e18193b4ac8315ec2bb9640a887510c8a856458d3a15dc2bc84daac8715dc2ba87770ad50fd62bd857907e95906044844aac7f06742b6563d8aee15e407c84dcac77112c45688f6ac731a9415d444f8c6a113aa62c02700ed123e2f780491142123c88d92f4a56753f4959850ea773030c9dc40f381ea03cc07b94c4ac6f1b5436e8ceaac5f0ef438487cca86b026ca1a460580ce1812810c3a70f2d407e383874480bf017c11d4f25ac5e0c0c1768f249bd7407c81084131bd558d67778ed50826103c6da94bb1d9558ce73082ed1d3958c673482ed1d4153ce0ce9494919f58c4a7988ce8c0b181420356319bc2375c2078dd8a5e30dd4978562f9e0a0bbc7c346b5a5060b4a358c6b50d621f32355c3030ee91aa635586a90f9958b60fb839f014e06a2b15c75f071149760fb925cac5304b409891dea383030c8e0562791d61ea439556258e0a1c0c2e354ff8cc6251a979c14129fd189e0fd92f28c47188c31356238fb64a52313c627230d58863ee878eac3f38f41778e5a9f133e247b6407d803e119203dc51f00ca1022000c07d000201eab0ec4032ae6586e30087ccac1f030cb075619a0be18ba9afd35f168d585e34e800aac2b084c1505613a3860a82394c6130e5223aab08c061080921ce331829310e623aab07c6630d1221cc14948eb8fae23aaa7cc25102554ee63349287024a0a4a857c6610fae184c3458931126e2394a7c509b8c264ee24a5c94b0f01384684d90af082a) (ReplayFast.packedGroup 6 0x26b610b82151d0e3a5c1768e58934b25e4b9385c1094e5c824bece5d12fa3ae24bac97529f526461818f2092ff3db413a8f92856709d47f442af856650bc15782b122e50ace43291230ff20acc4284975912e25d410b826d12fb0bb474c4975842e08548068f6f05da406244bc9790b825c9c44b89750b82264c010801b003e00544e084a7226259ba4bac4b1136d225eb9385c10962129c4bc89b7002a264c010801b003e07fcb3780ab24de206c36f8909134a49ac4e148418dea0d4ca55479b827e050430f45c192f21e6c44b85c1136e262c0ff89931082029c937881b12124bb44e1899b0ebe555a48dc83d2c5921060ff83830716264c053884124dd1e6e48d88970b820e0c1c5899312ea25f44bf81f902e20944940887910ea242c44992610f36164248dc8970b82264c48d89cd132209440fb80a72502492c937491b912e26b44c982512d7e029c4c548978b8225e444b83830716264c4d689c3074a266c128812b250210f443a926511264c1c4d948979326225c4db85750faa26b4b9289990cd226c244bc9b703fe0e0c1c58993135a246c4cd889713664cfc92189031212463c40d928104ea4cf248dc91b2e02270248dc9930cd25c943ea857507721bdc48d887b2b5d5c061b0876d0706085c1d5813322ff0d74b9749b193260ee410b8213266e5c8c4d889c10dea45fca8545c193260a1cb8085c1003e118c4c982870b6e005415484bf07d211ac010801b003e0054b3757558306053a6aac0651aa9581e2b09606a2e302a48b857538dbe1f74b8557518ac6163aba7d2bb03695d3695081b4adff0604b7f574b9f6a0bbc7c253e781b64f9a9f4c0d10045464e0ff919287f34fa41fc574981f21382ba3c5bd0bf617e40348022ad732afc56f8ae315b25494572550f83f2543ab0dc7c30f6a1d12a4fc5632d7145760fd807322ba23aa30fd49f2b3d187630f85990c3917f62fe961aae8b0ff4ba1d137286d1b5612082a087930f2436a566b879259aab2dc3c92cb501f61e4807c8ec30f243b05629879258a2950c3c92541188e1e48622ac4b0f24b12524987924922b1bc3c92c6d29961e48a6494bf0f2452f551987925462ab8c3c92ae12bd61e48af499d70f24675535987924d62985c3c926152a3e1e48a8ea5770f2495d466d879219b28d1c3c92345461e1e49186a2270f24889414b8792052a011c3c90045171e1e485c6a6af184c9ab561fac3e39ba7fec47508f63ff2ba0c21704260d64b71573fa27e0eb2b9ec2751ed15cee137827b1ce15cde72b97371ed15ce672b973784ea3d52a0ec0f70d3e5072b9acfed04da3a0aa7dc21529f55cce01983d4ae6300cc734572f8dce0c72b72c1e32dc94ae60fc92b8a54f1f4c95356b787165adab06c7d72c195c2e3ae878eabf317449f655eb8bbe57e28afc29922bd0b3e2e282ce81cb043c07255e98ba22eba746c1491d19550e1d195eaa603107498051df87920a1c4c991dea2df0edc8b754b1805e57a295cc7d5257151460fe9450a547084495147f180721fc28afc64122bd0b3e38682ce873b0e74aa14dbf882636fa949c3b7252546b61a994b0934b270c2b189a491eb05e48d64383ae160e0c1c689972bfa23d28b1c0ab0caa458a93ac7db24e91106a5383510882241ab96c7e123015cae4e0972313310e0e10b821511ea0e0c4cd5729933605c44c5572793260a1c15448f591ea5c2a4e5c2a7139526f615389bcae1708547b848f59386085c10a839f2e1623d44c557258e8e1d2c3a69556ae47085c109835b2dc5408e276854c933f26dc0fe89849327267c4db89930546408ab90c0ab13495c7e78882e11f255c76304824cae2b1bb481050239326408c4cf82a5099a132cb8a8979135a5c6e33087db25c65c6621e9717885e1222b8ac993054a26f2b89c35706815c460dc81b502660eaab82d62b0751480e09981b4933f5c1425e89932e0a12ec4bc899f137a408c4d680b90cc226140fd80732282205440e88cd126e480c47589b10a5627024cfd705096a267ab87c2151b495c363de8794ae17270c1ca899aae13079c1505707885e11aab82c9930546264c29682a50992408e069867b20455c0e25382a8ae0312ec1545333a16e3ebc1769040a13f145c2044b9b8fa6194c3c04897831a427a402c217042a0e8c1c146758cea0a823c4c20303691e1e0c083ab037519963c4879b0f0d12561f688cd11c612543d4947088831bdc09f8833111225340b295030e4e045499942b982f21d5c1b5828310de225a0bac69f082217cc2ec802d0782012410682e3064a567c4328863224622cc40488a911022144a4b93d500ee0f5c5f182b90cca110405c816102b205d44024a2f8a26489a516ca2d0ca628ba39bc72f0e6e1f32549cb9b152615845c956ff874a06dab7ec5ef0ba2186a717c0371c5d519e38286069c5f519c1ec4df99bf237fc3528e2eadf707e40fb89f0a13f085c10a8769071103760fc85650152037270ac5670f09383670a8e0d0826427a70ac411081e3852b7cc5d907b149d60ff9274adef1f6c9a3506f882641ba703ceb5081e3ab2701ce03081e381a83ec411082a41f2b7ac489099121c6438890eaab71f8c3158744a8b31f74aad487d85c621f26d2cda528b1409620a9024ade71944a5156f1874208048e2489f8ebe0e8c44f56ed921224cc67455ab8e12))))) (q (q (q (ReplayFast.packedGroup 6 0x311c8ce8be3183e3674208815f2b81311e29f846910462284093915502be307a620c53f08d2300c690815f1ae52f8e34f92ab0bb245546b988a706a24daa43fc1ef17c21404a3b8d27190e354c68a82fb01ee1a7c620887f1816057c093882b1286259c6a8487f81ee07bc69382fb1566091467785f300aa0c945f1887f224608aa620cc87006a32fa5fccc41006e00b45fc4c41990e00a46054c0d981a03c4356830d05a92f8639d8bdf886e363a57ccaf917be32041788c8497bf0bdc17e8d2495f332d463a82f31971270e606800301f2270a55dcccf27f631d2559ccd9198633646a181ef1a5214fc23485dd00724584455885d175e26c464582f909fa3592552d6e111412a8e9d98cb48f93177417b89b08efb0d3458c474f8bba0b7c4d845a5807604da2b9cc1f0eee30720f7c23d03dd1416a418466879f14fc23483d3114e24a4455882d05de1a7c47986d103221db45524227833a311a0f7c50503de15f42c0873d0a6907be282873d0492089c0f783cf041a14141a581dd03ca06dc5298c63023214fc1ee840d0d7a12dc36e857315f210349e582fd1a7e09ec62045738f7e1edc3ca853f08d215f42c085730afe160c5f08cbf1972169467083c107a61df462a88a1156e2aac5518ab3157a2aec42787db17d21bd4330874f2931089e27e850483df092429f83dd0a0a07ac3e28313097212dc1af83230692089c15487c903de51cc15042278afe1604a2e8c6302320f3c29f84690f9207bc0c882a9050e0a84113948106da2194a4d83ab115223f4529876d1c6231a42b74af995f234da552c57d0afe2a4c5ef855b0ab22a5254bc57f0b022a5ca2e8aa519213a1e22780092cb933662c0858308565962664c5db05da574a656c69d0d3e3a1c6674c558c6a18dc6649481195914161248505079d2be613c8d50936353b4928938c8a0b318c4e081dd03ca14144d88c2d00a6067408a81b519ce14fc3df87b70afe13b42438af90f1e33843bb8ab2936326c4553cc6f04f636724d8c34b1362336429f83dd060600d410d8859125213b42be858127de31524d8cc63023214fc234857d0b0207740f2857300a606740188115060606d43ba821b000e03dc07a885310b6216488d882b102224a4688822b000652c41dc80b703f64a4c0798aa728d21b4a282cc6313823a642828d53188e014c0ce8115060614043ba94771361141674c8c63138214fc23485810afe53b4455885d271a14146378053022a36544e645058606014c2824e9999ce32fc6168053022a24ec2808e87a8ee32c2718c5cf006e458270acc0309b234526b9d155006e509a6a2c4370a6934e69c685dd24a253b2634cd470a723512247cc63091e03f2627d45d1a592f5605c8661248918ae2be85830c5a18ac26645058a7e12242828c68935b10bc280453f8afa26b429f8b4e95f3332429c8cce8a7f15fc4d6853f118d292e1da80c32a464982463d58714fd14fe4d6857f153a14fc4d68a4b118e2a7e5a98a3706a62b8229fc1dd03ca14fca378a9e918f1efc3db96828a7f26b457089ad0afe2a743df87b70f2a14fc46389ad0b021f142bf838b074a2d2c5a68b53164e1b7caad835b25ba2c4a29fc8c7135a15fc5a682a5135a2b2451b81fd077226b43ec8583054e2be437a8141169227a406186690a7e4b8a57cc58116952816502855913f9292e3df87b729ed050e0248142918f26b44638a4b153f26b42bf8a9d96aa15645a64a4b8afa2d3a463d475118d28760a09346918f07740f281b514962f543df8a9f0f6e1e3c4d688c7153e1af437686df15f22a7450e8c3583fa0d4c8624bd583ca07740da8a4b0afe26b454f8bd50ab630d43768af9023a292261ac1e503ba06d4a368a9e94972f540f281dd036a26b42be8a9b153e1efc3db878f0dda2be408e8a4a953f26b42be857f15322ec45d4856115352a665d58a9f0ab22a625eaca530afa160c21b84c49757156c2b38baa960b0ca457f4af9935a15f42bf9486954b360c1818cce952f27346518c7505da31fa4e6cbd51a420bac67349c3833e34e24d8c0f71a2926b62c1857f135a117c4d849c18b9a174467349b3a8ee34524d6c9ad136326c463484731ae526c623e8471189d26b62d9857f0b0611844d6801107d210bc4d6c9ad1aa211f462349ad88ee11e463448c7954a2a5a2a2c6df23b111fe0b9843f08fe231c46688ed09261e942a249a58aae163a4cdc7d3073e194c70a49998e0246324cbd57d060655da4c5ce53060639b2372cef904da40c236cc6e50db2171a4bcc1fb2652502407048059c624dfa274c2fb02be13a21edc5d908ee1ddc3fb83da8b8306343b48387070a5a340de924086532be457d855d160908264bc8209132e0e0c2e08805074e26b44c980b70772085c10982152e52262c4cd80a704a2269461a8e871ce2074c19481392e2626624d6c1f7131517062e089c2934b264c1288383071621e444c897585221e9493045c18b82008400d801f002a26c44bc9727096259bc1c1838b136e5c9444bc65703fe5a02157c0a724d90826104898506a60d34b954209ae4e26942e088970b6e085400a89b112ea091c124970f095a0fa436e8d4d078200b44d68993042e094c12a89b3041209bca634209842e08241098e571cb639ac02485ef055d26ce737826f1df125d644b89751d7126c6b9384a70b81) (ReplayFast.packedGroup 6 0x51dc26881e50f8a07bc3db874503ba318c29f8469152e0c744e08aed0e42339c27689b11aa503f60a181e514a607740af8c6309f213bc07e834d06a207ac49f8253197e351c2e880f9044e1dd2129c1e518c614fc23485cf1c6226c445193cd198507ae0f28c630a7e11a46058bfd0b9e26c207ec4f903ba079463180fd0286294c0af853f08d207ac71888a11156446c42e959f2bd2330c49f8bfc83d732fc60585d1175e24fc42996e11a85077629f846903ca294c63181ef03ba349c71888ab10ba00dc0f583cf1a6a51dc5518d1283d714fc23481e514a6318c0f781dd1a4e173c0f587c501fa08741a38cb513620b6c57c82eb1a261abc169836d1a6209bc68241dd83ca07bc29f87b70afa16043e283dd091d050e0ee84f903de10ec1f681e518c6077407e85412292344c08a85d10afe1604a2e8d2d01f24df457c87c503d608741a386af05b60b4c1b68d05078e00d40a18c05041614fc2348d2729da24fc45088ab1a52446c02a943704a600322a0c43b03de07940298c3c887707940ee8b8303de1f140f581e503ba03f410e834718c60fb42e88baf05ee4df442d80f11056150435689c30d5e30320eec1e518c60fb42e8853f08d2077421d8573022a0bdc8a48501136226ca2b9c43b07da079452980530ae60be4637457383ca318c1f6843b03ba1f140f787b70e8a174429f84690afa15fc4d88d530e422bb40998a2514ba156c531443b83de30f429f846903ca318c1f685d103de077469394ed115620b421d8052891f13e4a60443b83de16042bf819d005e048c2b980f9189e344a1f6c3ed03ca318c0f78cb5197e13e46738cad185a014c0ce964d05f65a1c4a143ed82860794631853f08d2173c1f6803717fa123c21d8b8d1986103c1e991e90b0510ee0f28c630b9e14fc234840d0875123e0f28b82887710ec1e943ed83ca318c2e781430a7e11a48b088a712520fb45fe8b8d1986103c2c180fd09fa123a2c1c1ef196a079463187b70afa1f142bf874519ce1c846568b9517321564880457383de03dc09382e105de34d2283c2ef23cd0fb620681e518c6173c29f846922c210ec08a83ed091f07bc65a814317fa079463185cf0a7e11a48b088a3225222ac41688a12236046430d8721127e339c66184ef2b3e0d3c55d443b83de32d420688a32252079463185cf0232294c30d87210c550fb60f78cb5114e24a40f28c6301fa339c3908cad1549050e29f857307ba050c65f802d0875050e0f283ed0a7e15cc1ee840d0286294c015843b091e01249a884fd1aa5123e28380fd00964d446a9443b83ca318c1f68573081a046429f8469091e255c45e934b11561c8421d43ed8a7e15cc1ee840d03ca318c0f784691a4e255c016934b11560fb45e0457383ca050c529857d048635ba21dcd5d07db202c9ea424383ca07bc3db87c509fa1d120a1c1e503de1edc3e2811507da10ec0a18d8f09de1d120a1c11507da10eca3b81e518c607bc29f840d07ba050c6938d130b9e03dc8eb82eb1969050e29f83dd081a04541f6843b28ee00a403581e518c611a40a18807101620a44558e1501ee0b840934143805201e41218142887707bc0f2853f08d20f3c696848f09f2351a1f6c11500d613441e781ef03ca03f410e824c879f07940f7853f0f6e15f42c087c50e8a4cec29a41e584960f3c27d81ef03ca0fb42c18c1c87db0fb41e784fb03ca15cc29f843b0f7e1b3c2438c8e8f7f092c6079481180209d45fa46cf83de14fc0af84871a5515ce0f2824b079e13ec27c81ef0ae6160c3bb8d3502be328a2c1cc9f02be34c20f2c3cf09f207763db87bf0f1e077427d857d03ca15fc0da8a2687db0f3c27d81ef049613b427c853f07ba33643df87b70b02160c6ac8c911a5a30540af86cf0f1e295452b83ed148d1b3e1e784ed09f2360c3bb8d8088770f3c27c87b70f7e1e3c27d853f07ba33640f785810afe160c29c8bc3172e2f241f68d291aca322c17d869d17a2237c4b343db915a235c47843cf84960f3c27e83db1aa607bc693843b05f232fa21dc3db18160f3c27e8d5309e2351c34e857d0b0232fc01585db0436216449486cf0e2e35121edc87f048a0f6c1e7887f0c5632b42be8581087614d438b8ab319522734552c6c919c127362f9820d195a17641e1893d109e3154670487f87b621fc5fe85d9156614fc234857d0b06012c20893d101ae10dc6c5487f87b60f3c315c4fd19cd0f6e1ed83cf09fa14fc23485dd13620be455343db879e13c427e81ef0a7e11a42be85811a5a34d434e85d907b6301421d8535196a1c5ca7688a712521b2469843db8a7e11a45598411079e13f40f78d350bb22504455880b005a2acc025807717be035c31543cf956607bc5f0850128ee21fc1e78bf9006e27345528d351a261a7c1ed8d30954b2fe401b9477048a14fc2348be31a42340c1928aa522c217746734be3a8ee14fc23485d917c626c46584be3a2aa22848ce80f717c52fe60f79477048a14fc2348c81194631fc63c85d9064a2a94a768c74879f21fc0f78be10a0251dc5598bf9079e32046518c7f0d3e0b8c1ed8c9e879f51dc0f78c03180a34d468984110bb210dc1e74c03a8ee300c17d82e11a41300ea3b853f08d215f42c0857f183e03c407b84eb1806348434c841102be17648aa91f1114e0644494939b144d307e29f84691882)) (q (ReplayFast.packedGroup 6 0x417e5188a3b1452549451c46038c061d14384823aa03b191480e504d8c921c32818c1130a0138e63b48e389d8f3b1c43f4d31802e34c2813c1f1204b0cdc2a0501d86ea098a80cc5630909403657486c516ed3ec65708a3716a607f48df4f7b968e2b7c3628b449eeb1d74b02846a80bf15fc02f4f73944e11aa790c53106bd3c1e38685409d8f1eec1b883449d5f3e9c7c182ef1e013a1e74395e1082a568a756c053080935467d28d511e650d66384835928b13a663ee887e8ff71fec5bd4e8f815a1fea743cec71d9a104c6d6447f8abe11fa3becae90efa28fa718c7630b8d1c2e385870f0b8d29c62b38a709c2b41341758f3e995332a45bf44c38b2a14d4261820699df2c646778b769c1f2d040398a3e9c1b2c445a2919b146937be0fe89d29bdb16542928d2c9bd71ac428048058b9a1c844024d9d81124b0a6c7c2671a8f16e46a34d8b9d6e3abc2388eb29b07560c7a24d819c92394c2368e4a9adf0d445894d658cae4c62203c5fd080d1c36388870d0b8d35761338d598b7e0b626aac6430a81354e7b994a09aa30bac81d41ad8c8e470c36c81ac9a8f16fc38a4d438e621ce42a04d3f9c3a579c85f4d379f323e8c2078f9a9a6b3c9441a84151a1134c600e81529a5b07c44d981530d9e140228dc51b0a6934ae2a083890f7e1c52694c51b0a811ede3db81b1035e31fa693c373075134961b981f09a43146c0a94d158746470a689c35f1a0b1cd43a085409a071adc3b54cf98c0a330a5facbf503e133be1a88a3e99cf0e7c5224ce19b523aac2088eac8a4301942904cd9a9aa14d2667d1e30251330ea65945b1c3a103c7124cbf9bd632fc8128dec997f103c2088dee997358943a249d9815a02ac4ec4cb5814e29f263cce0d18f2425a658c9e5072a27da15dc7210b9a0aea656c607230d32a658f83511489328e9658956993f1f743c84c918a52489a0dbc1e103b206da647c7bb0f621d1262ecc5d14f9321601680491909322e4eb839f13ed321eaf68a7c990b01dc9e8895f900216644af4c8185ee4df263fc15303e11aae07c86aa98f3429c20a8e0e98eb0c0c9e54c6fa0da0c0c7974c698942132a631d125044131761cf8b4698ab14642024c4f9f6210546ea4c4786063b12620c3031b2d30f602485ef280530b617d8fb4983f39ac3908e6e983b307473685cb1cd530762e885d71de9305e1008c15830206d2607d47d05a605245f14c0d8fba302e8c3878e980b1b9c60b4c0387623006a5f831c97fb1d842a6486181ee0c9443048af915e208a5fcc4f906392fd6085815297db4e2c5204be3ab560d1c2fb862e8333176c0cc4be18bae176c7a94bdf8eee365a5e4c69d26d1262e4c58ef897871efc16a4bc18756480c1d74b9d8a962e625c1cb83173a3b641369026973b09bc13d8e8e9733190c2334b958ec2154a134c37f04d12e363ae818e971303e40ce802f07b6208c09449118ba618d41e285390d3a24442d788bf11ba3a1a073c0e703e12e1672e8fa1033a3c0222dc45b0a9d2e0e7318fc904ea3dd257ccf7b1cd209d47f04a918ace156454841858312061401145218a424ada57ad5b525d92aee33195a49567080437c49739e465d2c781411b892a4e0a08bc45d0eca594c250404d8eae07e480e890311da24d41e281730a86241441e8891120e22241da87d917de2fb41b58369289a4bbc044811b022e4a8c9b7897311c201344429329020128be20f8a2e954f0db4893495b8a82014c6b448498bba53b23c2d1df05410af614a968c809f1764019869f078603dc8aa81e505de297445088a703ea453c0c9919d12524aac15e86d1027e1d343e8878512b624ac66a804f10912a86025841315412a96017819d22a12a8e2e691189543057c014807895330de40f84a978bb247ca531c2ef2555297647991b52df1295e0988ec894ab025c0f84a5397122e1432b8b9c948f0d5c57a4a2788c611843218550939b07c495089c080a7014c6aa45fd80a617f24e1c0532e9d1cde02987368d6b014c35a49c180a64eba065c053019526ce02994ea9363014c89e494f80a655724a1c0532cfd24fe0298cf89243014cb0c46b180a61ac2354c0530d51237e029961c80bf014c02f487f80a658ba3e6c05320bd1f16029914a8f7f014c94147b780a64c1237cc053261d1b3e029931c8d5b014c95d462b80a64a722ffc0532509160e02991788b03014c4a7457f80a617fa2bec053234515ce029917a820b014c082454180a61f320f8c05303e114fe02986b1282d141e1d386ed2b41134e0298d55080d123e98d8a9888775a3434643ed8d5e50ca1e7c4d30df21432129c5f3109d090e003937a844f05cc78341ef805649f20f5c02b154107962ec850683bb1a743d741438056503a08cc01d04cd03f600792d280a7317402984fd01f9014e07e824303ca318c29f84690afa16044e084fb09e214d420680530286046465f8ccf19ce1a74b2f41198286014c2be80fd0486160429a840d09e213ec0f28c631382046429f84691362354c6a387210d3a07720a1c05301fa13ec0f28c63138207bc29f8469196a26c4693405383ca03f408a805303de30f40a1857d01fa090c2c08535081a13ec0f28c631382046429f846906a6186c49188a907a632fc17c8d5283bb186c0f28c63138214fc2348923124222a449483d3253e354a07ec0fd079e) (q (ReplayFast.packedGroup 6 0x2d42366cf3d23ea59922cec6d30b3a1b32412c8250005462699691891895527632987d32c0d04be09a812ea933312c939c0b924e5522684a8fa506060bb4799945f2075521e14c955ea90713dc9a151d1a3a252022c7d5a70b1d52063298686a8ef198ca524c6f98de3e5a808c10b05ad3cf67548f9704f641aa78dcf1b1e7a0bac1819010875b4d0c1d65475929a5832a37c2771de951b6ad990b8a8d33b347df827b2199516e5be855916dd51365a38b410ab22cfaa19c2eb1fdd14ee2e885ef0a7532b661b8caca0933be4a638e6c9d174a7c8248fbc84e33a2c13850cb86ea0eaa824d0cb05da4122a13c25b075d29b6331866114d9505e199836f03e1413e87b827b1ded0ba617482ff05ca413a174cfc305d23e1a4b9d6b712e5503e3bb8fdea81319ecac25403842e4a8281bc7c3206d47be2d891ee9b0f0b5caa2893e8217042c6c3466f8cde181a7f8c7c70f721d127c4d36d05ee360279ecf891f01360e17583031fe136066c08d8308ea11ec79e4f8b9e123f541778f8a8f5f1a7c3d752518c7e117a087d57b0d5e043c085925105a54fee31f8464875b3d0c1d64d558fba1d1231fc63f1aa94e8e9d18464a7ef2e646ba887e82cf04740b353f58c7e190c6825149a2920e7c57753b180724ec29f7c47908ee534290cc49724324bda783c3bd1e0d4f361bc93b7a7ea0b6281cc32120720c72930c03324c14ec601880351c914ebe1d08206a0d350d4b2a93c097fb351c2a044e789ce2ff2832c5bb09d5418e8329069081e418a9cdcb7d072e2cba9c5c70d249114262e7850907b12abe2c28aaea70700ac9d8408d8786023252ec03714b92eae2b28baa8dab19ec36a53578fae4d5a982c39f2ced297e3898a5e88b71adc98241178ce6045a0c5c18b08b515fe10e857ea6f70f14b6f4cbb841a32ea079c3b701e503060ff80c09e6b0bf417f8f34a1230a9c104909081cb0c7407283208d270bfc1748f8e8d1f1a3c34996e4a6d72d542b38a7ea6d356343ea8b7ea6ab1f645bf500da01a2de2924d53d24914d465708b53069e2c4a9a6d65717a513962fb85f90a6a052c29184e52e8d361e08781f098b3316423b847918c931666c3847b18b14d2e3f187448e4b1f443628724a67f562c576533b8dd219b2818d031063d42463369090a63b07f451b51a78ac6469a714ce291b6211b46dc4e2988f611bc714531b96262b245a58b392a4a2d22546c5630aca2a328d3c7d5234e54ba98cc7d526a903ae1f5969e809b156c02640e781d6039a95cc413248d1c2e3858540a2e70e8c3af9172872f0e5c95c530f8fbe1e52983c31d07460b62982c37105a54bbe04c8460a5bb14d4278941ea5a70dc4182893e95670ec455983aaa2e71bb48b952cb849e56da961c4fb09f2576a95dd70507614ade1858340a55714d4389951c830b4a840c2457f985e15fa8c8cec902624a8a5cbcc1707552a568c8846a9527519cb2d4a9195262a4454a855b172d4a8e0ef809d22254a7e01992c32e654a768a48a6ea5270e4c537438185820e02650cca111394a161de9113004607c40878348a5072d1c5b08b1f16d6549456a505fa0be28d2936d27b12012fd60728bf498ff160c63f5261806e38f2387c70f0c0d3ec67d88b54831302749508189075d49461dd81f09fdb1b7cb10426b84d6378a7f5c02b26993d567f68f689be33d5413782791fd509ae1358df0a027404c7cb826f20d53dc6b9a8f689d2b0ebc1d882c107113a4e01c92bc9bd309bc13d8e929b9f37a46e782731ba937a613782791bd11bc618686f084e33dc474a827104ee3dfa0c2c185075d13a601484e884d709ac70b51a38296444c8d1524b87620ebc1828e389eab3d541398f5aa02f405c135906a9fdb3fb41358ffaa33719141314ff7a33629ec1ca8a8c9277012c0248ff6809f24ec0275015a0ee3aac13a9014a48b09d413d8caa9b5336a46e9827b1c11480e13b8eb6a3eb09e413d8ea8a3e709ec83b4f7d9cd609d47be51f184c234c44a7437fa2f60eec62a837f11be1cdc682901e98ab014c62a81f0a04f428470b8415217132fe7438cbf04ea330a63cce87198609f463c5025a04a0ef480e8373204d40961de8263129e191481251e7880610142d893b69d135794744827523e93a2672e826f1d11478e13182610b6640f2269d01d22f60eec2fe917b06e6134a8ebc8cf198609ec743438fa3360e3a8dfc1510e260b041a451a38bee1c528cdc39f07262cca8c6c069254145ee13182610b72554a8bccb47072a2c928b9c7df0f21452e9fb8a348d531aa43df831ea2930e641cd8a8ca27b1adc18d513984a20d9a896ca3716a64bcc5a54d6f946e2c866b78b20a24b025ca445119a25a45f26f5c6a91bd5440600e8260a12319242e3508b812e099a843d4b503e11cae3eb872a8bbb17642ee95bf1fd142162ef878b12413c966878f25106a52746878f25082220d2826c25d075d40f600883e8a0730b041d74aaf8c72159c2ac8aae8ecf1d8c3b3966a9c630eec2a085738ae638c24b3cf5321ea43c4874896720c104be0978022a06f1eec8264885910a40f484290912116259e07b82210d4a5a6a442d03701f21a7426f88e111ae221449e96992076259c81c5037a11240dc84380f70d3e259c89c9698a17f0c441af507fa0ee3824208907e9a4b34944a750a781fa4f6284bc5672b2d) (ReplayFast.packedGroup 6 0x2c260ff8dee960b4b6c5e14abd835e04da55bc0a715792ab61cf91b69537010476481b5239e5d32508d07905da40d2194c3292829283e2ba85790af62eea506cb6d0aba2d3a502ca9d0aae2dca194cb050652155c584448f9756123c54d8ab70aba2ab24ffca05141a28444ff4a05941e2812508c55d142129ce2b1856914e543f62a086070ec1283e2b18557141d4106b12934a9e6b43f479a82f505e23f8a542ca870aae2a1279bcf371f5e0bac8204a23a62e288aa91d2a32b554f3617895829eeb107caef4a9588d22a525eac4691ee924462388910962b2c545af4bb18fa62f525d5cbab17614e0e89d9522a433025c9e64429885248629a9c18326a52f4e3d88bd28cef176c9c144018cee100236ac0d30da92e7604c8b9c937b26f410449cb939608224e3c209054e271a272c5bd09c93ec654f8fb08313005c0c44d2b877634aa0d6c2150359303e3578c0e8237198408d422385de088ab1ac40d2c6946460f391909c1b452c7064f7388d23dca4eac5cd13a9292e2bd8a4a87f30f0c1fc55df8bf2577a842c78d21095ade21291f4a83b07f490052d385de50725e9c7bd25a52ad632e865f109d2ac65e98ab5157a1564558545f8602517c03142c5858a1c341a38a8f2e1127464e88590813b077c0f3809cad3f3cbc0d0819f1c895a6eaf38e1294f70e641c68a7aad33502c0f39308ab7310e4adc5687a6120aa2b41c22d0f095a0611e9017055118ee008863aacff05fc0dc5679a90e1502599c38d07362cca5ebc131025a008a5e9cbd70ace156c5e94f2f9e5e419c0ce8ea8acef0e6454355bf8212517cadf82d0acdf04642a047938fc21e4ab32c4250f3127460fe89d0acbf08b41545293a5262b72af0c29f055142de3c282a8a08b2f6c5a54f3b845a5352551c72115452d8e5b18a9c9e6b3ebc17c90b698df41144504c2d957e5784574430186023cec6378c2d1e0531be17a82f31e250c066378f351f4e0c0478055b58f6656d2b2ec427094143f687e90669e770bdc17882f91e75595e3e18784aacf0904a6a52d991124b625d8d5671761594e11e8348ac9b3cdc7d78303216d3d36b6a8f4c98d331a4267562fa96a06d2634c41d18d158b656a928716c158560d881af0b05534e2c987e8a19f004ca694fbfa19e58547e185cd1f7d58a6668819d18e1427684e8d391f5d58760448cbaac330cd41b88540a5b70eec1684ead885a14d4252945699ef33dc7564df7881e37da5e7c52525b52ec65d8855f179d4eee37a93ba80c3018406a5613904a01e2b06c13f2aa157b63d291fa9e7b1c049594bd79e7a2f5a818c1f90b213656818868d1b2911060fe8440abcb1f5c34440cb9a62032a1cbc397168d4dae9b58ddeabc351dc575536b9f8a36fc7ef439796820e5c53e4a8d951a4daaaedd6790995504ea09942eab83077c1b78348a7d30eec1c74a6d94da5292066c0cd27d1428e085894296c7155c5b18a1d147936566ca831e8e1f1eccb6e440188021c3a1cbc3971649027604e814aa07f3ea481f82ed214556fe35b930c86fb07c41be9010ab6f444c1a450cfac2a176c2e890cea82b0ca458553338306153a89bc75f0d690b961729332a0b71984a0a46a9aa8a1aa2349d1372b3d0b963498fe305ca416aadac7bb0f861f1c38551b39f5e3c0c0ce8e5ea1bb2afc569835314512e3600c8b8ca18346cc70e847d1b5905ee0bd90dd2182104c86741198c8a0dec08c8942ab6356c453f55a7ad1a154a30cc0490bde186294ed68d08d545268a4929cab4b27fc0538a9aab472de41cf8a86855f07fc157559789fa1e5a928c6570da11e468c38790a4830ebc1858e3894ab024c52a4bff97fe215a8ddc109127d27e671c968d248127664ec89f899cf339c50d44e98e4217342744b0f86a22c3a8c6ccc31d0e11f423d96c0a0fb0eec9a192509c07100c20285b923753806700907d1c0543fe0dc90ff2319564656f8a35069a2c42ac6c78b0e6d32d665a89e68a8b15143a2518380e607fc8c194a0a9c30a94b465091a9c242543bd908e8ed70dec3b54dcf8e0a4242135cdcf04d544f689e93daab1714a46f592daab0f11ec70d55858faa32a2ac1c2ff20f155f6ba19496aaef125c235556d814e557653c8a1b06a22a2a83ad591168941beb4684889c0341d48378e00a547079c951555783b258a40da555395d228fc1a98b76a0e741ccaa9847908f6423aaa9ceb708ee3acaa97c0ab015a275aa92cac904a22c9a908d2812422529aa91d30d070e5812a7dcebf1d76428423e909c9c63181c71849d183fe07e44e84f3d8ac22f32139cf3d04e6404aa7bc695049953b6522839514654c1e9838320a39f07840344619a39e1862a75c6db0dd2171a839d07720e611f475554d189760fa26e0ce0b06063702a65cf8705c63f0a6ffcdff05f20b8c6e84dff9bfe0b7c6f254c7a06a3e641769078a7b70c6c9ed83208bff47542ff91c28ed719143b554c1aada3ad28fac60523e952fe08582d4a01f09b480750918f761c0c84854ab861651ca7bccf791cce09d47ed53758cf61e640699612a4071c341a351f5a9aa100c7938601068d45169de932510ca02ac9ba50178cf6405a15bc0f7056d405e06982a09f0315042fe87149edf1c341a142b39cde0acc7c0427384e609e47b74a4d949a194c5274f3da02e3e92366c6cd1e7a480c7d246d3a28a)))) (q (q (ReplayFast.packedGroup 6 0x2004401911b10aa50bc5818adb1e363c9425984bd098203bc07482a70c72478c3f08c1707612b6e136973c958312cc25e84c1054e2b7cb6091d70b2618e6812955f2ad240f229ec2a70666013c3f08ab2809f0ccc0858d87059a421a026d0f901de0a8c07480d7009a0d7c38b804f203a34940ef853c879b2ba45158abf03fa0f3229ec1b5262d013eb608b831bd236942f6804b00ee37f4b48404da1f203bc151823d06ba0c14026853d009e12e406b85350a0641bc5db404f85b618e4257838b05b618e406b89c5009e0e8c33ec0d70a4e47c433e49c588d644ec33ecd4d170637a46d28f7f00aa59d2027c2a716aa2d448eb80d70ca62d3c56085752796013a31cd1d7054e035c59c8b430caa2c04560453da3ae12cc25e84c11f7e179416d85930a7a54fc8ec878f0c0e2f544e291868a7b475c15380d714a654cc5608b39218257149f5404d860a03bc074834b0a7a01320a5c14b091e10ee21d8e3882970a9c06b95330caa1b4a026c2db071643e415380d7085e14d4276850317b212a424383e3176e085480e8d250a9a04e40ef8ec90a36052c31c8b4314fa19f41d18b45146a2d0459f804d164919f65a38a910ca654ca31cc1f301ae43e45db901d0a9a0b6c1c582a70c720e8ca3587cf0cfa259e5bd8b7514822dbc544804d165d19f633e8b1d15162b4c5af8b7121fa2dda33ec6130cfa1ea4330919516b519f647595ad126e2cb45678b5b22162a1a31cc1f301ae43e45db901d0a9a0e2c15387e9178215041b0825f0cb619f42f38d65155e54cc4b38adb0ee218e2557c0d7155e4dac6dfd58304f63b542098db4955f0a9c5578b749acb43e46888ab12a664dac7a3864b0c9e09ec2c38ea09a23184cad695f52b052f6629a850305b60e2c87c82a701ae13145db901d2d1a34942a68ec92e020a9c06b848f2a664dac369865504f61fea5dbcb831bd236fc6d2453d8b2614f25d9cbd9176e194c5d94a4d854e35941538a4c8a7b0c1416d90f901ae3f149d396c1170637a46d280552bce37f461e807705662be440088072236467449484ed1a223de4ae891690eee14f47c953a781ae3dfa7e2c0ef01d240746928bfd8a4a34c4a438bfd04c93dfe5c18de91b4a579cb9b4b01a7962c02694c5931a5134fe7ef84131f892c1e7f08f111fa63dfc7ed8f930052572a580cfe51f92378c02596749583433469f8fc094eb2b0457e8b0114ea2c1c061847ea0b33f8487a90ed1c664e9c82c47fb8ff62dd23b5c7bf0ed61502ac0d7292b8a20049e895809bdf14c46f75729ab8a01dab93ce830bde3bd2b92c20d1221585e31a9616995b1e3c8ec8cacae43513c24448c78bde08aa0d3c8c7034e55ce53f8a37023a2b82a27d70b17321e3a0d3c2a714fe2d440d38a36a1d7513c30d50d585f234e282ac2431fd53d1e86a8e2b21d63f5c7a3905505d6579a845d08b054142a615380d714a631748548fb28bfb17f42045341880655cc30082689c5316eca5a934096e738a45b951db8bae577a79bcf371ff11cae8ed872aae27051c79e487d864a21f22a5c4990132152cb724269812e5b943228268ad37022422751998e420aca854ce172172579c85450b38be62442852c99720c23fa41758f528bbb17748cc40678426019c0114ff9a14a42ccb4d8fae9c2759347fc95331c2657347d755339c663f8486c95e721e5522ea99948b19d555466be827b199543f606183b72aa115562aa87bd21f95c3e13e8dd4ad570264231454b8a961192a5fcda51a9a10546f4544787620ea41bb878e9abb025c08583791ab94b66085837912852bfe04b8379288e4042291d5b50a452bee08594be94ef4a34b55879694e74b644834a7194e229cc53b4a7195fe29c457d569dad3a100a813d4fb16721b4c81354bfa97e55145825709a0361222b82d03907615c06b46953f0746128413185b9296d5b866d28d4d08222e0a9e9c2fb27a55b7eb468265290e16e4a5b84a0adbb4d4474455a9ab8a2c2a637cd4d1bd236945c18c6f12ad4a4e91382a1202e55ca3fbc5d90fed431e5a88b55218e568c54686d32b51431e32990b89d9b431c7668ef508ee3bba863d0c7219a11e487950c788fa11ec863450585465a320c2c46b197e2ce2034c06903090446088850494f735346f496751b49152653d92928a0b02642a48504adab4d0cb9f56c19bd236942098b82ad7f489c1264d5986da3564a895631a11a3814209907aa01f3c6c80795251316587c2398f8a931709b4137898aabbf37f47f285d31fcd37f62e885cd0b963fa2585cdfd1bc60bb471d4a7794ee15945855583ab063bba3b2d3432386099c3b2854cab073f7c13d90f2a01f58c48078af8a05f09f47354f7d84f636da6f4d02f1efa37a4817556f8cc6543aa6fc19d0ae150561d883a90ebe588290cc1f10216486298bd62107614b6e7d0908f04f63aca91fcb770c262d028e7c585118e159454250978d02537a66dccdb03f627c26a3c17f2206351c9fd50798f2e0ea43af878ea07f098c138503588f211dc736501bad1a09c27d8c26f1d2d38668ec87c49bdf3ec45a74cdb961228fa5e1c7d50b212eee84b956e975709bc80d404f9fd239b47e48f931e22336c0274b739c3a386423a8dac9607587c71f81991d090ba6174903e83e707cc0da8af695b72a245be96b116e92a7656d923f1605281654e85631409) (q (ReplayFast.packedGroup 6 0x14f427d8a7a834f013407480ef020a052c1af82a3047a0e2c1a5863b026e12341d48015007e505c2f2867d1a4e0994aaf968d0b7240945ca87e108d6069c5a7467d87521d7c8ec954082970134099814a860f44148e2894e829701340a583110f2d052e52580ef054608f40268357085e0c4418382db04e241a423584c1054e10945a8814b0cf9292e02683110f2e03bc15180e9009a0c441838aaf04e241a427d8af7054e11ac8638a4b16a12abe27d827120d212cc2358b3904e2475c62a809704ca16e429284029537391c6238e5e809b092402649678f524652401c5e107d11fee3ee9539226e327a1efd68d2a810e465bf839f15150dfe80e915f0a81054e032815286df19545be426983fa28aa027c5250e29013611e80e9054603bc026804f07be1fec1ae835b084a09c428a82a70e8209a4254837f0c820e42134c7410e6a0a9c262849d2cde341413489732336474c538836e8ff7109413887fb06be1aa429a47fb84e20a9c1ab831f243214840328d692cde1e5c3f443df809e013407782a3098212cc1ef87e50a521014029934104e10f7e25984c1009e013407782a301d208f4138917b079a164c1ef43cd86be0f34354871108050f7e1ab831f1aba48641bd8aae879b0d7c35486391e4e0d221b7c36f15d5013e026842507be013407782a301d2013c1ae835b054e0ddc3ee83cd0952127424b8ac11a0a116c3af900f15d62ba45708a2b16022afa1e6c7dd054e134c57d8da518aa0f340ef86f9288d0f363ee84d318aa5c2c1d4817f186e513c29484052d7214fc0218f1b1316587c13a8b0686ef0ec47648ab286df552c1e6404f87be013407782a301d208f41bb87fb06ae013c254849d092e0dbc31c880286df0e2c1538de90a6a145c28c8513266e07c4a1c82ab02162f4c1b785410f9e259c5ba8a4116de2cbc88c94a092cf292c91f81fd146a184c521404f809e34943548f26809f0fac1538de90a6a4cdc02787cf12ce2d745ba8a4115362b424b3d23f12ce2d7c5698a43153757c4a5049678c262b1c51a8b3b2d4a491a3fdc38b06be0e9c1d187fb0952125c4b397011a49259e57b838b054e37a429a85132872292c5bd8b7515123a3c5a847fb87d60a9c8bd8de90a6a140c2898501260250e44b38af7054e1fecabc861316822b1c59d8c870cc654a23fdcb5f15a62ddc58e8a4316e22a2c06183b90fb658321bbc3df009a03bc15180e906ee0d5c56d8ab286ef0a9c3f4838b06be0c141bb84a9093a1fec9888ac11bd214d428b8a9b0a821d1c5ba8b7d16a2195c8d34a9b9536184c59c8b41158e28d4580c1fd2db52b0680e8d250a4215023fdc2a70fd20e2c57b83af158237a49258535091e140c2898af914961fec13d90589497292c3098b3916825b6c5634ac1a03a34941b98aaf8a42256a525cb5315a65b6c5bb437786be0a9c3f4838b09a637a46fe8c5502da0ddc9889755155e2dd45be8a4115a22d7458d8b2f03fa2cd409f8a4a955f2a6c3098b47158e45a45924a9b96fe2b4c8b48b3086ef14d428b8da51bd20a9c1af82db0fd20fac06b8af7075e492c1bb96e5080e196c0218aaf15362dd45be8ad116ba516c8614a9b8c262a6a557ca9122d62be254dcb7f16be2ac456990c316ed17065cb83b087bf013407782a301d2035c26084bd0966551c1ef835d0fca14a4269840508063c9c67b88df1bd2003c00b80190b622acc1bb875d1bfa063c1f485c087bf12cc260804d01de0a8c074823d07be14f41af43df809a12cc2609547097a03bc15180e901ae0f7c988917b1bd2053c6fe89c50b83369402094bf152a3534950804327a10f7e25984bd0982164c62a84d31bd20f7c1d7878f138a52fc5ea85c1170d271629291e68b8317043098b388b830a9c5a843df8b260f7a29ec53d266e100c7938e2919ed0f7e1bb852511bd013607782a301d201341ef835d06b614bc13885150b8212e425782a70e822bec4e24515ad8614544a745c184e20a9c3a085c109522bec4b98a998a525ae22e0d68d054e035c26296e92a72553c2e085152292123cb268ff88a2b5b0c37c43df809a0e0c07782a301d208f41ef835f2ae2145413886a90a6a12e431c842f138a010495093228c730ccc31c49c581ae25cc3cb89c494eb33b457049c594e2452479b46a9a66e054431ccaff03e11456138968d096612f426085150aab475c2358b388a2b1e5c0dd827106be0f4427691e3268614544b98333153114568a482a715da51b4854861314de2bf40568a7487bf0134151823d06ae0c7c07780e907be09c490c8d5d0a2a10bc29382712d1a365228ad6c304e25a3418f82db070643e415385350a361454354879729ca1fa42aa966f0cb614d428190f901ae2a6c4e28ab10c712a6e62e8a911c25271657b82a701ae34445578b75177654ca354c50305b60a9c06b84c52dd254fca93848f0c733fe49b582792a650f7e18f80ef01d209c490c84b302160a9c2c986a905b20dec5fe404d81de0a8c074823d009a0d5c1ad95710c7227145808ac1042e0ccc19a81f12b820ea4a0183df15352c06401833303e252d49a78534938b2c0425784b901ae10bc4e28ae094f72e0c6d2804b14f52c0656f96c11a4a2b6e0a885349583035c6848dfd085e3c92401d3370a6918e619190f901de03a406b84b30a7a2b0468788351a12477402580771bfa) (ReplayFast.packedGroup 6 0x6ea54ad57106bd23d66f7823d1c8223d46f783a7074a04b42ca87e1152a1e2c39e835f077a42141de81b51d9207840be947d266e03b415188df1a4a32fa54ace411bde1f843c787c11a1d23d66f783a7074a0e2c0968595152a13240da848903c2078c0bf818317a6119c6ba93f506be4c2459f8b2513ce2d0c47a8ac6952b12f40968595036a2a5459c4def825a16546f781b5152a390425e8b389c8304b42ca81b5030605fc0f181e10fc213242448bd308ce35d4a2785b90b7e18fcac685252d0e1c5271cc2a91c530a6c1264def825a16540da852f03c607840ef8def0b2a38a41518d251d1138a60c1817f03c6077c6f783a7074a1f84264848908ce35d42dc85bf0c7e50ac68085252d3a1c54700823f068137be1d387e11bde132471481e103c605fc0c1848917a635d4a27958d2d0e46f2714c12d0f11384e3c785450eb61d64b354def874e04b42ca84bd0a5e2a7c54a81b49bdb44940da4da7911e45826c3ca8f05512f4e3f088a523020e948e148a5a86a1294a3f4315914a4582096c3150fc204cc09684fb09fa347c3cb81af238630dc3c787c1127e2f4c25e84bb094a513c00b80951bda582c12082090f1e179460591af05512f4e18a84fd09e233ec68f87e1186e1e3c3e0875b23b2470c27d852d2c0a4fec24584b10966125c9938bd3048231ba5e9c96f055104de0dc817f026d0c560998d87062a14bc1af83bd01da13f408243158a5e361c099959706be052c18a81510716361c27d846b06664c0c5e981e7041249943f0852d09fa4644264878f186e093c3a384a107d6226e5938b4d225a05e444d4bd3862a08246c381330fc20d7c09884fd0f2e1e3c95182a520390c560998d87062a1f84297812d09fa1e5c3c791d917a63656b29835e862b1f843e083150f1d361e2978133029613ec2ca87e12b2e0e940d7846b0a4a13f454f8c370f1e47643e091bb1d124bc480e8295052e005c1a18d2c9ad347d4a0f46cb8bb60be4365821a956b4bbc0da444781f200a42f687ed11ae2ad442794312e92111c05e84929acb4e54b5f4d27a6121c52688cb4f015a2a1a687c0ed009933de0ff910e999f4dd41544c9f83c2060484549e195e202ac4f04bfd84922ff2643c1bd26864b9a0eec3c703b9311e3cb92f12c4130b621f920e97fb0904a7b4bd9921207349064bd58d3e03dc66743598eb21d6cb358358976f02dc331915c973b1f4c328932c892b02e48a0849510290f261e49620972b4bec40d8b879212542a5b1c5ef12212cd67cc8b07a3e63aaa581d2f12cf12c06160826695f73904729826f1c79223e9d8926086ab223c1aa4adba63a2d3a560c4a915912af61538b74955f5acca108c4c94f74e6c5444a758dda5c2a3dac7b52e19292e9b896be9383445406f44278bf2109cb4446b58a820cd435a476385de4b3a0a9c51902a51b4e02b80d48cfb00a4b09405f8f3212840f081d903ce59a402f44c59c5601446da44418fb211020d2c1f7015206921b7c6d30cae0dba1efd1c309110f362378ffe85cb3fec8a290a080fb36d477784131da90136172804d04020a8c1e6404d80fa0b94026810506ba0a8c07480ef138200fcb8442e5849201f402682e5054603a410084b9035e12a406b84fb18aa1224b468a7a80fb09241ef820105460f341ef82010546041402682a7035e19f43b187dd2c42476461b875b0eb21d74297823d0bca14c42628a4b08d601f424b94668ec70134082835d07be19f43a087350a5e0eac0d7820105460a9c2f2823d0a621314525846b27ea126424b8d0522ee519c3b1807c94972ce4525901d297d292e59c895b23ad155603b91cd28590f7e026810506ba0b9429882a709f61e5c8a4902685cb04141ae941484d31eccb514215854e30b40d3c26915d10416151823d020a01340d3813306be04b409884a9040212f415384b901d213ec2448215070606e43cb9353238a4414b5787e91b0e43fc2dc93370805085655e8adb03e1069e08284b9009a041411e82a3034e0d7c07e84bd054e12a407480ef138200fc10a87970fd24b740a58c55173a101a10ac48d0752505c244875f23b20f7a0d3c31104e25a340a5c4fb091104161248104826f0e0c5eb410582960d7c10a81a7009a08f407482a301de041409b82710c720c1cb46863b04ca09843229655070a077c1a4928d2292123c1728a748a7b198c3944137807e04dc1e6c30704e1097e3228264842b052c1af81a70f2e081426084b3009a0a9c06b823d01d213ec1388639079a475cb048adf14a60ba458595a92cea42e20d3c14b009a035c11e80e9054603bc1af81050646069c0c88131035e07c40a6815106660cdc29e8215203a5a34942922b0106155433e846b04be4c0c57082630b7e13ac29a840d084a2b045258aaf1d152b067df904916164a7c013958121992abe525929f04f6375c7af8fb91f0e3eec01392a49497369cae395652c663b4212fc555054614f4b46804d034e08f407480ef035e07c40a5835f02a20cdc0a68131042a4a1433e846b203a48ac1c5811506960a9c1d587e915c22d545a9825f0a8255e436295e302f62ce46f78b63169d19f627d804c8aab08f4077814b01d2013429e82a32d1a12cc26083cd09f6155229ec04d029608f407482a301de069c1af81af03e2054406b853d09f614d42128a7a8a7b0d7c06b84b30982))) (q (ReplayFast.packedGroup 6 0xeec1de83bf001209ec1368d2f1a1a4f041308aaf003a35643a78d1c801330246218c2f0f720ecc0ed83bf194231ac61d830918ca2fcc61c82f9123e5734137832502ea214c2068c3327864a2462488ad08da18d400496ad09a518de18594b48c671c84a16436b90ce5722197c4cb07ba13320cdc19b1e72394c0d08f4a8447067471941e5878e03e469940bd8bb231f2045c5d30d3e00a43fb8a972b861dcc3b788a10116228a048c3c501224b22042c03707821a7c07b847b175625646b98fb90ee61dbc45088a703ea064c8ce892914c61d8c9b2813f24ce1bdc44a8899112622240e98919065e02143198222811729740f281f5233a1d8c0b88a630d3e03dc1088037078202f41b58637109e022c8f385e922dd022e022808b0fd502f637b83b7027e03dc10880370782225444c8893111225340e98919192e53a405e85e90d0218cc145866a833f105495e419ba3e6067c0cd8ef0a3e73b0c0ce90b4a3d300bc8f451f18912129ca3f51e9805200dc6d651e790722554a7451e18912128ca3f51d383fa56ec3d494548fef1fdcb7c43f38b9e0fca2aac413009615523bdc77b1e9547362c285349757174c36891e912b1094e1e182528a2b01240168415187a19549e841b7836e1452433c86704f22eaa8dcd19b04e146d68388b7302be36021c3c24f070d46be0fe95ba9e3733a432987d32371262e78d898b0566587c13a8996a34f3684b878de29d334a04b3d828286b30d6474c5191a2ea0c828c0d289000e08aa8afc35b08b63412760d1870f29161e735858709f63942326c2bd1bd1161e87193011dae0f0c2eb90e30c9a09e46f48ec123865a341b0836d052a3a8c74082eb0be64b4c2c38ef709e63ba2871d0e308ea11c477750e39dc211f487151438d22133a824c3030ba61a748a688d7127a4942526c46914993d1e1e390489c17078470546418c823d1a89bc5cf2b1d23d606988f4938b107c4e244e78b76139a1bec7c106f904663d88118a25f097c91e51198fc25c2a211c03d08452ff61258bfc911f0f444474cdb9612336a0c4c01103110b1610b82c4a2170b6ca444c0f8bbe303a87fd19b2b4d43f692083b089cf16d4273437d8d6e0df208cc7bd02311a4e3499496926b076492a80cc89270e3491d41a5817205cc21f81a51076233447684930f4a24d2863ca5504c9430e5ec9312973f1f5c3e98b9ea17307d40fb89d2820b04141264f31ad3e3cbc759819b1e6142a6ada96250a69424617893f8a11700f421a80809ea72d143ec8b409e2707fc926812c917b0d5c18e4683809200b42ea84d9082a17bc45092bd27a24f2445e911b0d0607ec8a1942e9cab3d4c72a827b1e25421e16f8d1ea0db012c9d6937ea0d35a5c7ef506783c207640da5061a44e405cb089292a0b34324719841121b1113e29c844ea09308449ef503da3c20d0a813c14d06814096929816483bb0774450500f886e13227fcd09120da419c3bb906a9f8b44bca1747518ea20ad49624fb9806e04a48da916096672ccc577839515b93e662458c6e9f2b0a541264f879bd23dfe5c1840f1a993d1e14c95ee9c17077c0f18d249be7382c1768df29e6f03e49d64e779e6e09ec13c8e769e6f3fec13b8e829e4b04cc18e4ed586160d0a755ce8b04b60b043e187bd2a8134c66988a549d4f0874a6a4aad8ace2ab2745c01d0022096c3c24e41a54640dc1a34001abd2057c0004def8bbe4fca48fc5db00564fb2000c91f000135d62f785d10056012430d89230552202406b8076988300a462048d1a85a5004a18937f11a24f52211c05d0846020268fcf951a3e3a9a6a3c4252d1d347e13d90609a031c246aa4bd3833a000a55acadd246e2b9a53bd5db099d1e4607684ce8eaf0e0c3ee86250c521e421f3d53b294d04b607092fb19b5019e29783e70fc2019c3c7823d20421654096875902fa47641af8ec906910f9e2ca812d1a3e019c81087e10f1e1d640be83e723364764764834507cb46f474440678b2a04b403382a709760f941f38d1f0dda29dc54f81b51d92078c4a7875706be3a2253bc067096212ec096859509de33ec55a84f908d51d5e03384b1097604b42ca84ef19f62ad437482a7041254643768d1f0fc240dc2a0878b230e5b0c11a8a7687cf0a9403343e58412004c00c974c82fb58bc0dd4067825a16543f083e5096612940dd81b503c2078c0bf818302fa1d5c27c8c3723b21e3c9fd92f109420aa480b806707ce0f2a3abc52f025a16540da818303c607841f284b3094a1f843ab846b17a6257429296871a8d1d5e2928756913727a45648b5316a22edc51b4757825a16540da818303c607840dd83a70716347c76483e5096612943f08d010b7216fc339875b20225b9438a8d7506825a04127864709420fac5938b4d0eae226a6bac12d0b2a06d40f083e5095612cc91384a117a65a1a680c12d0b2a06d40f081bb07ca12cc25284ab1bde440c15488f5a5261e621f2c8f51aea0e943f08e8b0f1e1d6c6f787c123b230dc720842f025a16540da8ec91a020f9426480ed009a0d14744852f23790f967458c3711ea1f846ba812d0b2a06d40f0878f0eb637bc25e820905520a84747822f18160f949504e8f84620a82745c4f911e9390609683a7037523d629688f49bdf04b42ca8dec974715e42bb8ba29aeb04b40dd422f845e0aa247ac12d11ea) (q (ReplayFast.packedGroup 6 0x3be413c8ec48203002486340f385e20b741798efe812321740cc4051abd2216449482f70e421ddc2ce403f8e423952004c03f00120eec0ed81e309f213ec028832101222f02028c00909f613e4028803f024e0eec04883ab166635046418d2327a634ea048c00909f25062028c03f024e4de4004403f82ea014401f8d9904f631aa01fc051024e00fc6c8812704f6318201fc24700a200fc0d08bf2807f014401f80910fee326c13d8c2081231f1c00483032c8e21644948753012209ec2768d7c8123024400440bb93ea0d744ef409189da314201fc051005630bc02487c7007e024408a83031fd64ffc1c7827b06060c249be4091807e0244028802b0176184c52040bb80a2002427d8c2104f60e3a01fc71d0122184c38b841300a200ac61787c7007e0d2c0808009077a01cc1af82db0436214c88d942f277a04fc05d934701e605dc15389f104a205bc2d994d082ef040400483bb077e2dd44f984bd0966478c4e28b8282df00241dd83bf04c613ec63d40f387762cbc15389e4817730bc015821b10a6446c9de942f233a217438e80490bde056c079869f01ee1d8c0f68c2f041a213c3f5821f0cce095c3aa817701762f948b740f382b630bc015821b10a6446ca17813f277a216449487190e3a01242f7820d0766540c445888910ee07b412a828903d21eb414580f310421fac0b78774851330bc10683b3109e199c14881d1122a1d243684255985e083414481e904aa213a0f6c9bf054e25ea0f4c3b30d361a7448a8bf127222f9a048c051005630bc02487c703d2024410d41e9877a0b6c18182ed05fe07a438b835e83d330bc02485ef00560d2c08083bb077e3f1430d8d75124619fc4048c3d129201e40fd813f02ca20bc4438891065a1e8c89c8b24812345ac42a80d72252598c33f939c80a3091c6148ce3024e335c2e68c2f0bde002410681e90f8207b43dc8bfb004e33743c78cd108fa1ddc028867f16aa121c66283c50c6a02244888ccb272232bc34f92c90cd64fc49ce88671565014623e83bb077e014466293c12489014631a83c5024e335c2e68c2f0bde08344888777199619649c8892524f232ba01fc09119ba02440288009007e00f4012838e8f8f049c2e893a8871f19fc0938009185e08346328d911836326c6cc8dfd0092066442988552252598c2098d61260235c41e280890fd603dc07c8d1d272235f2048c8070122040400483bb077e30a413a91e31955024600883bb077e09ec1378261186501460289419001200fc0f1878900220eec1df8261075e09c2028c01107760efc1c7819100a209841dd83a904e101461ae838f001200fc01e8025002204040f483bb0f8e0efca8e84ed260209843e5962900a24eac0938c2f041a06746c28d8d1aee35ac68585d10d3a03e431e80908f97002401f803d004a049c617820d17e631ac6308c21189a30cc62885cd061218f434e8090871f0e3c1ae8009007e004c00883bb0f961ee40ed81e3077a0efc5828261036a4aec138480787c600221c7c009007e0d2c0ed81e307c64e940da8a8b020229f45438a1b1512473c30991d2824f0924093817589f20022093d38703c61fdc0a781270f820eec3dc878f075e05d41c78d3c824f049c3fb8c20824f092c5f9938701ae30bc0148309049230ec8ad815f100e20a409382f718510146004805118211fde27d8008861303dc07c8c39272231420eec15f17a506ce1e280892921067e58a8a38820310bc0044077a172566450d4009801201dc630807700121fda03bc101048e067c03b8bfb034309ec60d419f820201dc1238bf28203040461d8101196609ec6974101988600240cf82db061200cc617821d049a17bc1dd83bd077e316443e8cdd0202338c7f887211ade0aec206840f198203b40d08ead219e4c9c18e8c710a264edc8aa8ccb03ba32aa080cc4305b60c240198c2f18b2173c0d983bd062e0c346388caf064a1b9c6b781011982103c958959e82033ab4281851319960404352943f29b121f6621819f05b6316469c4309985e17bc6218309194230a401c890110a631ac61c911b064a460215dc5cf257d067e00483bd237a3fc40d983bb0dbe0eaa03bcc43005a06cc0048c2f077a01dc1848ca1185222746308c6b1872105417682bb2a6230ec38b90be80ef00246a58c2f0092310c016806b036608741de87f7082a067c06b846d00ee1c5c40588ab049a0d7c16d8311062645ac6388a9719c5067e62180091a961fdc9ce8c2f082a00b433f819f015630f2433c31118e11fde66b827b1b211d3e21c90ce8d0303b4126446d809200b42e785ef082a43aa0d9c1b30cd611b466e466b84fa0e3e13d8cb6836730fc61441a1881e330402e93d882eb0eec0ed81e303660c841c7400982ea19ac1248cb30d02002465b81db03c60ef40dc8cd1034255720bac66b001232dc0ed81e302ea1cec0dc8c9327d105d633582490012310c34080330e7605d416d871719c64f842ec869923da4582340cc290cd7002461783bd0cd63284635830918720bb41248c3b06360c9456c412181ee0482335c00904f611b613b8d3c82eb11e466840099886092c9c3824917fa035c0048c2917f632cc617804907760ef41df8cdd08f64914ab2826104c610342088017003a50ac6608d590e2e1cec9b98caf19c621f4aa84009a70e035c124824b1886) (ReplayFast.packedGroup 6 0x15d45d48b2308fa14a45e68a591ab625a4458c8b111ba09ecb228ccc92d30d440e281cf0f4215e4621896926524dfc9744c11982230fa626cc09187e11d42bd9429118223ecb218c4984f6334a621c57b0af2536a61dc0890af615dc61d4c3f987e353c27d8c9d005e36240ce8c42987711ccb1d8c3a988713ec64e8c0909da337c6bf830328865912088c513092e101450781110b2a014a61fcc09187e35fcb2288dd114e59446c44c3f9b1230242bb85752ca211e445388fb0ada06742788c9c986711f4b2143f587ea10bc60ccd4f182309ec65e43f5983210942068c0900660fd46198d6287eb00cc23d8c111142229c3f688fb07ea590c6ad4c19884a00cc20684370872357c6c98c19182245941fb4c3d80764e4a61dc5770aea11ccb1f41078bb25be4083914e987312a45af4c33881e5922617d16507e930266048d9a98531da49154c0998123392610c8f70ad9306e0198c118baa50921fbc57b0af2012c20883f6981309ec636437d8f760df41a2405fa83e017a5fdc07305e2494c0b14bf58af22d2c2ba8525169d2cae3a68b2a961b19143334afdaa962bf432b8b0c97e70a9caea95bb0ef92fc6390927b2bf12f9e6c788de97cb014c202416980e607ec48389091066206c0b481cd05e12f4e0fd80a702e20e4c06f815f03452eae029944a92cb1f4c4b24b158ca647ea223c1fd02821bd43eb94fd2566495c48389030096253446681410dea07f49598bdb0fae4c7c9348a1d24ae1a743078029088e52ba45ad431009622d2581ce771cad2bfe1b686b4955f16543df4607a51a181c7604a6584120aa454785aa853b0a741544a558fc21e52067c4f9019d113e0258f14819f0f8425e82090fc2113c25d84b5094a1e5c3c78c0b055208c465680cf139b149420249c3aada564a4adcafb04ea09ec77e4867a7323682413cf4f1e1e09ec72840cf802e4bc4067444f89761f8425a83e1097a082422786251815113e227896707c21f842be95370ebe129441381d703ce219c27d82490639209e1f0862f0bf61f842be875d0ebe54dc25e882723862e64008801d216d24fe33c82a8904f0f842278967097a11a412582490f2e18bc2fd85e70fc215f43af968b05b6019c2c2876d0b2a13ec49f9307063a03c408988271b4a3a248a595932aba2fb405380730c9e2bec9be89cc889f259c1f087e10f1e47643ad8a6512ce12d41f084bb094a121c3cb87e10f1e476461b84bd0412302c4e181d709f65c2c0f381510a7e17e42fd824b0bce1d6c19182db00ce1614234876d06ae0f8c9c583431c82020ca898287089e209a4a7cfd7033a3c2a413d0f9104e39b47758d971df1209e4a790ed1c5a42247a4819d03ba15c447c8826929f253c6cb8f111fa62e247f0494f9caa43a45c490f4889f43e4227894f04f636f46ed8ddd1712377a4a7cda31b6236d46d997251b75113e3b6844f0c9e256cae3894f07862734105821b10a6446c3f5959f1c7e03e473f49cd936639947338e692e4a39ba4adc27b13663d7c114886510c6202447e8929139a256c053915b1caa574478549cd8ae23c347f194951fad113e3b689cd13663d7c11488651186113c4f980a71511113e7328e67089e39a24e6c5d7043609ec4298857129e446c493959f0cb218d473e495b92b62e1410d827b10a6571ca598e7493871d6c1f084bd041229940a88f270c0e0f8c11b901d2545264675789911caa0bac68f499185da26424adc5d712b526ce7b48e571eca3dac7b08f630ba6585a4d8cda1273236f2111cdc9044636e24b3c7e10f1e1d7c3cb8067075119e633c8e8e92b7174c7d3495385520d5cb4c494f9da6398c6cb8eda92870d74a2c493f922a4bc2396cae315be2bac56c872d15c90026004915e820b00240824921801234c248cc0092c2924560048a5491bf0024581489d801234a2183c009060d06de00481b686ff00241bf47fb80121fea35ac0090d6917f600485fc8c73002431c48998012505a354c0090d51017e004805e912b002496c489380123572445c00915fd1dae004876a910f0024b0c487d801259ba433c0092145215600491ba90430024ac5411980120462403c0091f011fde00490108f9b00249fd410b8012042a31fc0090c7d039e00480e68e17002438547cb801234923e3c00917e91f060048c7e8f7f002462a47b9801242123dbc0091bd51d560048d2c8ea700243db47378012344a203c009080d1c760048d428e33002468246cf8012256a358c009139914fe004853e80a7002402946ad8012270a34dc0090e6d19ae00489b28ccf00244d8461b8012253a2c1c00912851606004893e8afb0024490457380121ac22a0c00911bd0fee00487cc87cf00243df43bf80121b3a1dec0090d590eee0048582876700242c0438f801215f21a7c0090a8107c600481f0861343249fc8fe085ff0be472a42f183f6496a16ec15f03c50ac63dd8572851756b4309896685132d4c4f489531625095e0048d0e84ab2a345a7421fa35a2c4a0f6c61307cd07a624b8e0283c73c0c79c827b1c8d076e2f98055007208342ea83c11a363a4c15d93f91142192c13787ed2236213c48683fb286e567c940834f0562051cacd90528343535c89b404d801201320bbc6e72b4105d67238e5f05ee3aa20b7c4a92e05049e093816f1f6a09ec85d416f84ee09f47f441279cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c27c8489021e52d43c6878b042e166421c824b048e101c277913f053e3a247c390748b3303540be84fd0afb13e402044c396ce2dec5208c3515d503562be830d029251cc08786af296a1e343c5866d10fe0c54389833d0676035480b82a92b7212c429a40d58b3253dc2618439264e07c41dd82a501a919b634882a92cbe19ec2ccd5b9099115f60a4830d075251cc08786af296a1e3419988870d225a0426595e10b2a07c20decbfd0af9043e27c86df0d5e0c3416a8013194e00741b681bd296a15fc0be810f1ee60d7cb6e457f81de03a408542cb8a2e201a087c2170d5e1ba4675830d194e0db427c878d0f160524165810f05a7165410342cb8dbe122c24f849b08d61924a7583fb26a231bc1238e8882fb1ba43c6878b0d5e085c347817d10fe2a3c2cc417d842e1abc3c5878d09f21224347817d0afe0c34a5a84ef05a644fc165866d2bd6170c266801d012a4c9c2ca947d11320932165c30d02920ea427c84890f1a1a3c10b878b062a1c4c357830d296a13bc89f817d28fe0b4c2bf82cb0f0a0aa425d85348d1f13e424486af061a1e2c65382d5190e0db400e85c30d360d7c1f2457f89f21224357830d296a1e343c584a30afe329c16a8c8706da00742e184670d3616e42938d2a8aff13e421c843709121abc18694b50f1a1e2c27782d3227e15fc16b801d0b861ad4126457f89f21abc18694b509de44fc24482d3096a10e421b878d0292081c1268887113202542e1432f87d2033c19742d38f1a1e2c10b857f067618fca75429f8f1a1e2c43f963727ed05f667584551e0d052634183a50292470c35783a705ae0074169912729365aeca5a878d0f1605f40ec85c3062a1ad419d82a105520a7c51394f7096e433a14fc683074a526c35783a702fa0764b5d82d7003a05242e191c305a60c5419d82a105521c4c36f8067095a14d20a4c6830d5e0e9c1d282d705a6006400e878d0f16052419a86b511be0a7c34786e914c91a3e357821726750a7e14f868f2bc11c4614b826082931a0c35783a7074a0b5c1698149003a1e343c586df042e1c4424485e30f425c5c19d9037219e0984152857d04991c4634183a529361abc1d3817d03b20b5c10b82d30292007436f80670dd21e843e18713206e1c4413082a50f4e18bcb2e93c48f4f007413094ad1f291e863578217062a0d1c336829c8d1f19c406a468389fa06ea249cb2509262cfa2d1c0b71e25166e15382090cd9166633682a88af70a1c4c98a8e81170a64aa74005800a022a042c005010915e600290968aef001494c4575800a44d223bc005107111be0029360884f001494d43fd800a4b1a1fbc005108d074e00281d287eb00143fe43d5800a245a1b4c00512250c563c6878b069d0bce3ee8e12858f1d7c2d1427f886e109c96e424580b24b920e8c2c70761073e5028a0c828f00140a383b7120e240c47287fd277e26620e5d6fb196a2d1c4f392ed055e24140e492b4838b2d0453e8567168d044628b81e881c7177c2fc873b2821001623b83f5006615dc2ba88b108f20014071819d0ada23dc47d88d7114e58f44ac83d5081a11bc6b181111afd038e3d0846f0d1e0fd418a86bd1912125c212968f140e31dc64e8bf70d0632642929658800b11dc1fa84790d1e1eac0028c99193a256412288a0800b11dc1fa847900661eb43d3857b0aee072c0e281cf03a215e42ba819d0ada23dc47f88fb10d21fb44168813114e0fdc6218959109244441ea859b0b320ff40028007015e04a409180e31032205440b8833231e2244436862705260b84179836904b209fa503c4390f4211bc24b89fb8a4a515a122c7ed07ee310c5fb824518ed1eae1fa85cf08ee00cc2078c2f07ad11be23b846f0f56590445688a10d1e0fd442489fb18e51eae237868f07ea11dc2bb85751ada32340ce856d11f6229c4248cc68f43281c1fa83d1091215dc5058a070aea114c2538bcb09462e4c2348a09062a1af43d687ab0f4214a484d8bcc940f281c5fa4a0b8aea15ec5ad446f87ea11dc23784791ad928262bb85790aea283c5d284531789281e1fa847708f611e46c449fb99a630ec663496983061e221fac3f5183211da458c47719a609ec6c4468f89fa0c5223bc31508ee13f46114477862a11dc45088d72c7a13bc629447787ea311401b8c5b2836319a1fac4f9062b0fd418a847709da314a23bc3f508ee308c6048577229a238442e8199185511de27d831587ea31141fa8315007230aa18acc090bb20fd46338c5b08ee0c54b214091812223821fac3f5181230fc01985d308f6458445388fb140d0fd660884ed189a30fc60483f51ace591446d88f9186635b21facc11187e0fd460485770af215d42439301116225a44fd868f174a11f46bc8cd320923252347c4c7022e1a3cb2288db11f2281e6198c488d1f14a46ab8c4319ea084c5038d7b0bc217ecada87610c5e1a3c2a84a078af615e42f6937f07fa304c02180ed211527ee292911907ea121c61f8c090af615dc0e281cf03a215e44fd8ba1177e2e2c23e8651177a35e466982a72092281c5fd8a5093f7121c9808579022e12c42598a59155227ec505865114112aa62bc8aa9174e1ddc6244aa981522aac3288aa894b3121c881820309f606d24b4c4870af615dc2bc857512d22e8c5e28bb9096219545e34969890e4c04292941f0aee) (ReplayFast.packedGroup 6 0x52142d985b51072441c13d8fa1170a3e8c7ac8f970eee29fc10685ef292a244416d89911f3a52d49809327274611943c48c8f2a36116a41cc27b1f3d2096300908909f2201e38e87fda11e101c7d2471d8e3a3e9a3fbc0f911e11c7675c827b21291ac61bd82668c5f103c95e46019c8a3ccc13d8f008b771a546f7458986da26422a2c033005a00e46d045078a0e0bfc6e045079ba63ca46de44c3885637ba205cf3114fd0df68ac840b0c0240f21a2cb0f14650cbea6e933284ff1f549aa4105991e3fb203fc07f0dbe1f741a58067204215148ec8609020a0a9c13f8993133e54f4aea866317e509fe03f86df06960bca082c20905e501fe1a5807f0a0e09fc1d281050f86476406a832f045a0d040f38ec909fe0f7c984432f8a0e01fc08280670e260df49f282a8820b0d2c283807f04fe019c082834502a20cbc1bec4b70a690cbe1a5850700fe5c541be810504fe0d140a8801d002234641d282a92cbe0d0c06a82d70b6a16ec61b969923860f7cb8b832f0812333a1bec1050696141c03f827f068a054403393e4868b05fc00e80111a3254f41d29715068a502c06a82d70d6e459c1548201018a1ac40a741058696141c03f971504fe0e941be84c305460984082823f048212a425c96b72d8241d2082c201074a0d1c924834303ce12e4764803b01aa1fdcb45810489870d2c283807f06fa0aa4b2f940b14ae49221becd1904fe1a541be834724923b2401d824c86fb1a54a9e823506fa077c0eb930a86fb1f7ca9e834501aa538c605407f80ce01fc13f83a5074e554c54f959506fa0a9486e80ab19b649bc40a918f016e168c898879f24362cc21bec27f0716019c1a5807f074e554c28383a5153e5654055837d2cbe0aa48ec940b0686075c0f387f724725a648e18c6908d50df61548f3b2cbe019c66d86bd02920d0c1a087c303ce4c2412784c30caa53f4438828284ff1a0c3cb407fae2a01fc100850706962a7c15190dd06fa09fc8ac857d0b12084c10e823f04824a840da806709e214d427d8cfb084a11ac21e9435277231ba2c4c34b0a0e08041a1834123b2077c27e81b48afb08cc813437d826e4a3468c427f8546019c1d280d5224e476467d8d19280608040da8d4909f616fc235826308be125c076827f1f3101fe10082a70a0e0d2c033800f002a04c40a78137182e5d5476481e1074e554c54f837d054601fc3e590dd0afa52d406a91270b7616fc2da878f135a480c3e790750c5e08746f485890aae2dc43098b6e8b13162457c890305fe463c56e8abb15d515f61a2857d23b119ce68c8137840204dc0dd45078696141c8de464195862b4a2eec17104a225d224ac14103f601cc24a41f583ea0d4ca8644e7854a2b22262c60901da380224ccce9073646a48f54161862a432c38e415d87d61e620acc48709410536586966a823703bc2fa82a70cb61f0c30495eb0492053432087fd048212f440382a32b1255acab4918502360b6c0ac8e8917e60d1c72081df24aa50520acc14b0601046e153814d0ffa12f440382a32ad6057408d8b4302b22d74575953f2bee55242948b6682b3046c0a687fd097a2af208dc2a7029a190412487fd097a201c151815d1d1203b46d2956b0cb61824add8b5b168228fc57480c302b254fc5bc87d3023614a45b2415d854e05343fe84bd100e0a8c32d860915a256ec567414d896612a40a6865b0c1220e20a6c847054e19cc2548241093a03b42598499049257ac07480ef01ae139c4cf8af7029a06442ee9575100613b4b3592391d9237b455982db02c205747444161a1f229342628fe11fb63c447e98b891cd905760fe816102ba2eb46e444c581ae293441284c51c7637242038e2c904b57147f58075104a2f822eec5dd26da41c45b98d81236a0bfc82a4847895212cc24c84fb0c12196c2358838900f09040a68af704920a9caf580e901de12a461b8849108e13ec1518806908f1f0c4348ec9108e07c2424c2a710925a2a434cec9068d2126254824104920a9caf580e9054618a4aa2880709f63b240a78be3108f0394559414d95ee092415395eb01de0904ad08af7133e1f0c0d3830100c659fca4395bf068e05345eb44e788d2139c263867b093209c4aaf8011100611aa273c4c709320a9caf587bd0cb618241c584e7186e11ac811884689cf26f41538b750716131c24c86732bd61ef423595752cd626f4b108b7d06de490c2738b6e908f56ec5bc91ab16d920e61538adb169e56ec5a847fd85461ff2403c7fd0bea0a9c8c284888ffb0a9cab5852f098d1eb6348834e8f57398472482eb1d391e9e6dc8da104f236aa3d0c3a12b391e361c5959c8d9f015c25046b58bae06643bb8bfe8d1f0d3c3b087cc8cdb0c14553462b89f243d2203c035080d16667368e531df243e42038eea8ac33f4c7a284078332216c415885311ae0c0c6cb914d0ac2454219ed149261a2cca17fc2f705fd0c2636a91c30f310a7e82c8308830b37c47aa410f9fda14d206ac0d5021e1abc18694b50f1a1e2c10b80ed0afe03bc074947d07da07c444c833d09fa13bc18a913f030a12e4217895d00824a8a0c2c151054e57ac36781852c0614d20c2c4b3097a41f427c818482fb405c0b740d58d5e03540be801307da13e42448149021e0c34a5a82d3053e126c24c862b02dd0a7e18686af01aa05f400983ed0022)) (q (ReplayFast.packedGroup 6 0x133c08d84c70bc20fa400a8011001e0ddc20496e90e7e1ccc34743778a52004a012cb970375004e12484310bc20fa4009801122ea5044a15968b2a6e17e41bb80252dd6119429a84e314be13e418e934305b1009627683d5096610c412485e1282217ec07480ef0546035c1bb85f90bce5a2ca15852507d20044132846309f246448ba831d271e009400787c7064636947448b83083e012c0af80751002446c97a88251365136e44d8b38883f256c57d8f1104da3c721bbc4f908621784a0885f92a6e50ac1f4801122ea107c4b3837688971f8483c437788621784a1583d507d200448ba82a301d209941bb8270883f133cb7582a308ca5a34baa841f076209c220fc797075213b49a143d5a70a178421883e90022133c26494110bf217dca9b942b06121e64232859322ed0f1e23285470eca25ba199d36703310c7e333941084433acc7588eb9080e39720eed1d9075d06ce7f484711fa9026604c908882170d3c1b8858081cf0c8418f810b06660b6204cc8071e65024685a877b03c5014620f84fb09da014427c809101323bac8788fdb1e920c0c0738e2d0332216c41588110366108c06b94b0836711cc98090e081cf3f6c2ed8eeb1e92067418181990eea216c07b882b1022415c0ee800321124c04870847314fe52c40dd80d700e60c144f04099812213b4028841f09f213ec04c9227122643e42cc80e71e22378c7f48f690d3a0834024822101f20f1c044949317a1039e20f84fb00a213e40488099122613b440192270b3243e447881b311ee37f42ce848b2602137c04485390896230447d80e714fe15bc2b693330eda2812073c191033a039c78c80490bde1a741e380890a72002c952844b0c7a3cac4628f1d0092082c3ff800d285e4ef413b80f106460a1c6ac8f38836713ec02884f908e64c0426f409989f60244276805109f202642cc84f9083e0144276809109f6200c2818099036643e429283d52602137c04484730a72136c72a80e701f2067499983db170229244068073015d136e29c847301121a7426d88db117e112c24584c689bf158487443d59b9238ec18180f90d3a22bc55241b3a1f2577c7368fe51e22378c7f4819d01f21a7426f88e111b2236c4168813225222fc47c8aa50246056c0d98221a6023f4a0d9c08908e614e4a0380af089615bc2b685a100e61b14b6886148133107c28c8503100613ec048805109f24e3c01e805d084616dc4ac80e7013239b4788819d005e29fc23993010ac1039e77c8e55033a29fc239930121d10266203869d1e9e394c01881b310a6235c26f84db01e214e401185610132039a0d9c0312bf2091c799409189da014420f84f91de23f8487a90ed0d3a13ec7a580f90366140c04884de836703e41e38fe10062082c9138913200e38cc024819910a6235c66a87eb229a40ac0448537286a4392028c05101f703b4211406f81361d94a1a405180a2257420f84fb21f2200c27684f92602167424583d5044203ec72a80f9033a29fc99984e1011214e41ed89c9170209ec40681b31bca01bc05744e184f63f5207dc3eb0ba603ec13d87770d3a174c1e38ddb1e123f4427480f9033a3e74a4a82db1f161384281852909be0d7c87d88e106463d843ff942e89c3174c9138f61041a17bc02484e110c616bc3fa93bd0c623ddc041828704c913863bb892911f61b24a6f8717239908861f58c1d0442399407d8e6e8443138472a8ee51b763bdc07c8449273e23144608eb90ffe217446e93b504de088417e8a9b1d2e347c11e836d1d0a4be48f144e1983a0fac07d840712e903ee3bb869d0c6a14e422488c1115a24a446e88fb124a1b2427084db0ad615bc32c86f501f607e495943d5878e43e41f58571183a36d47778e4f1de6315c7348edf2c8e310407c83030d3a082c31a885310ba1dcc3b7937d109a235c0aa85e90bd6137c28788e907a915c61e3827b2bbe3f7c7868ddf1fc63f3c07c869d0c6a0224a1488c111ba137c28192271eca0834964405189da0144773827b1fad014627c841f09da13ec40188ff12ba01442b8930104f63f322b8c41f09f213b427d895d100623fc02880890c6a37f487c827b1fba253c3bb859d0916113446288c1115a204c47d8925015e15c406b8585099e19fc32c459d883e271426340519cce3bb47268db326021ddc02883032c8e3b74758827910b218d475e89290d6a33242ce86131d3e0c14578495d89da25744cf847108fa4c0476e499f9dce11d498090de92bb13e427d895d08e211f44ba899f080e4c04732499fa6023b924bad3011c95257627c84fb12ba11d413d93011f9d25766da8e4f1de639a432b8c4092b30804ba64917809a0932489d38f0b624e5247fcfd904f63ba2401c41f0bc217e44019411001e14a49b848f7a1ee101c7a748f19c5a372471d84071c6522c6320955d17da55bc67748a785f2421a44cd60f159d21c615482410ce921a66778bed2416067a1a2c3451661212681b83428ef31de43bb877b9f66101c858477983c61de43bd48478ece199a41cc1e12aad2096b9d8f708ffb1ff472e84ed0c021ff47598eb1080e13e438e47fd89da18044128469290a178c38e87fd1f4a11f47d047fd84f61ff4844482589f2209411f824b0e3a211c243883904f63e847d18f591f3a08345b14847904a1c742e98601005e10cc076823f0496) (q (ReplayFast.packedGroup 6 0x2d4c51b8b4924222b22080c1cf0d2a040454f82db1ade12c4028867f13960a9c25f8b39067e37a45c196c10bda00f411f9327290a4e4c52385c90b66178c27d84ed13d2010c3dd8463083e459c81c8191075a029404f83c904da09eca8f902887933de44d9820d03c90eb61d68e6f1cce307c2f443adaa3e00d45f88eec867f04040e784bf0d2235bc54f83ad0fce0a9433f89cb203a478c1a7836d067e16cc8ba8bf8867f1c342f1823b89f652e2080c3ad0fce1a5415282a71d12407425f8691069e0f2420d82650022005c99383e9049a16c42f1823b067e040410186b688373a241d68695054a12fc8f18373203a1f9c348834f09620a9c2dc85b3290a0fa48ba824d001e558c3c4823b067e0b4c0f843c99d1212fc15383c92d7a16cca428da9167227a41e7c073146d0f2634a82a51d120eb425f91e307460e841538011002e4c9c1f4824d0b62178c11d84fb20710eb615281cf0d9a09c454f8d6f075a12fc8f143adad960b0427f8318839f10bc0e742c39b4a3a240af841e839f004c29784f909f6014438b83d1191e0eb4035938f0b6216d42db83c909da14a4283856b05b60c841c58b39058603945aa8b1315b62d2c51b85510faa073c1db813f0e022f0c5a689071206490c3a588b911ca1e0c20b841b079e17b42bc89d48ad70eb427c852f09f61ff4b36870926961e42283c52f169d0b0e18e803d2c361c24161934b01da03321d6c4f90a5e13ec02883ad169e323cb10856b16720e2c56d8b551786240c44896c1063a0aac12794b92a422c9a1d6cb3900a213e429784ed2c360eb415396eb00de5b021d6c4fb09f201442978c8f2c4215ac570850709da0eb433782ff169e281469f466f81321c74b18877713fe01cc527456b86020c840dd856b15e229fc5388d3f1b7e066a310c4f9009915363d391a704f609dc70b45478ca225922a2c2fb05f23c4222aca3713d22d2c59c81fb016e05045fd44359de209b481542378b6216e411b8f6e86530b8c72d42f58e0a188433742698072016c27d81758a8a33fc6eb80271cc100e6125805b04d203b4853843925ca2464b00824727fa0914ad584fd09f610d402e84f10a5e08242f2961b191e115c7a1832919721f3c22a854700721534019817505ea39ba2a3cff90a8e2d1a2a6cfc305ea3ea201cc03900620be476845479a6e418c01c93cc88ab2bcc366877d13be28ac0528ee2865316fc22a945f065109a60768209048e016c21c92e527fa0174125948b08ae519c27d96a1086a151c134864308aa1a6cb10852f0266123a134c24b00b610e407692e50412522c27d96a100ba4ff4a3382470db241042e38cb9199e0b2427882688a8f082422e84530db2410426787e5197110d621a8ecb00623ef221ac0392e61016e447868521f213e4347852f0d92586c367872d01da13e4b0d87250ffa0f8464784ed0a9a14a42978435021e422ca1e9327219e016402d955b054a56ac3818dcf04c252e43be82d520be5ae4941834d0a8e156458b472589521c92396c88f0d0a43e421a8051098e5ba4392c45721151b3e294852f111e1a1487c843509f21a3c3648c8f021e1b3c9c785b30b6a03b4845932700b2016c9d195ab01ca440c35846cf911e121c34246c9849643e235bd07907611ac68a483b10121033610484cd019a133a347c24721f11a169d88e61005e3c12338c5ed057517768c788910bb918f6384924887830f0401787f30fea1fac4078829114202bc09180732e65175620a802d0baa219488d88a9123a0f5c32a9662800b0bbc002462d90022284a6280ab07ad05a60b492948c2b191435845eb8dbe0bca2d0c6510fa61b142f589510d0a1e8c2d045eb8d8a1ea43d2894b0e4916868d487808123091c048443388fa29fa048c091086a13e427d80ed047e10cc294908b00b20c8418095ab13be1cb415296b8886713ec27c824b06420c042d08aec812310cc2f5938f0bc61e5c2d98271024e03b412384fb09da0244993830106425af457e45eb807a17ac2438457095202022f5c67b0ce203b415445e98d3a27522d7c1e323660bdc79745a1824e1b34390946c8b3b2f240cc41759d763aa472f859d21aa3b142d084fd02e9168669c8eba8b3b3afc75d459983c640cc17b82e11f09160ea36857f8ae251bc7f2457184f240ba22bc05d0d9d056626684cf08ae1282066c0cd02b110ae2fc842a8adb1c840834047a826255a022c045008e109a2b5c1bb1b8629fa16bc01d1d160b5a2b0c62d1a010f262d983c88a8f0d2c45396d2885710aca5b44e19be6374a26fc1af036207c2218d1bd06be41ca1eac5b90b6650421c1c1fd0fb2164448388e525e620cc37a9231082646521b8c9df15d62afcb388ae883170dc49c283710412062c34a84fb08620e0c0dd83ab0302211c0da867b040613321c1c37103160ec4138824104121d0c14c8667108e053432282670d6e5b8c29482d312410dc61518431031613ec08d86670e760094a0a8383108e46e20c5c73b0e861a5427d84310bc20c8418e821703160dc416486670236361a1bbd1b107f5062e3a1873b09f60c74190873f0e661a54009848707c613b41bb83d511be062c3b543d584821d0c39d831d042e1cfca9185830afe50f436a816e86ef10c434a82410026046c045817d2879004e34a8012802b199c0de4013802614bc00986250862) (ReplayFast.packedGroup 6 0x45dc81f4887863217d42fb876b04e10dde21b873b078e0a9c2dd85f50bbe0a8c07683d50bf617dc27c85090de20c541898317068613bc1bb83af13f2221c0de901d111641cc23588b10966117a445c2c3146d221e15394d286ef0a9c1d0975529a60dda1e3c695201e10dc39d85bb0bbe17d41ea85fb01c6133c2c981bd110e4e141848e8b078d221e21b80e30f324e12414c7d70d15204e26f87968f0f1594796475983fe52845ec8d528dfb158c88b45498faa158c4d4450f86be0eac4439336857717bc15d44498762080c3c3442180ba17f21e4c5490ebe45220ecc5e10842451a05dd3750999020e3ad87592cd6323a004c0830dbe00248ec8d55047a0d6c104879703621bf2041c6df041218a43128c0c80131b7c3ee82c723b2072c3cb8209186e0bcc15496210eb608f464f81b503b216ac1e491c300ce091c1ad902100121c5c267815909120fac1e88083106a2b7c05d84170a5222dc45d88e312122a74b118aea81071b7cb108c370fba0b1c0e5879704120bcc154875b047a327c0da81d90b56470c03384cf091213b4266848b204200242878adf214a020c72a8d1f1e9a0bac7ea84491fb9143e03386df041230dc8ec81cb05e658843ee82c705521d6c11e8c9f036a07642d583c902b20fac66d835b0a52143c03989e313da27cc4f8813f1e79143e51f8a3114825c4c51d41cb8dbe1a5434891670f2e04148108247054a00241ad901d0396082434a86df020a08f41ad850f0dfb1b7c3cb81af020a1f7427d852925be4f746568be5093e054e0a981f08a1f1b7c3cb81b10d2a459c082824720421a44152800906b640740e5c98b15be52fcb608051094e2a6204dc6fd0be6143a049c093013612820e2cc5d038a2d040e58a7c8f0f1e1c0da4811902237dc6fd481188221054828480f87be1322157d4b92cd9031e2b382ae818b08040f080c5018e4c2a35dc7030d75201e33087db25c503f607e92e48a7358e46b743db81f214e41ed8c20900718ac400c2b304f63ec22d2d0cf25ca24642d240818102115c26647fbad1a557c22b462b9fd2092c3fa87fb09da43c477c84fb0c5639540ce951f05fe20023fdd0d10ff610e407692e510051fee77c87fb1caa201c868862b033a091c84a82ff09da43c4a8f824b0fe9201e3fd88039caa43d477c84790f9220023fdc05700b243d427d90d11df211e43fd8d389003091c84a47fb824e0b6c3d347f58bae57621c0cff7070245223f9d1b716c25b445be47c7854e067c67796d117d91ec61538a411512047457547a789be03f23d1c2a7116235ba224cc6308911e462b491708ef3242ca8547718492559a2dbc6ed0f2515e64c8857905f216da37fce5502be38ea363c46f1259151e0fb80a90a8d15c637f8cba8a131cec2dd91ef0bee17d418a43898712467c95d41c191d2207428681cd03820382226c3a91c320ec2174d0c105d10f4e10690b2871f4e041af42e99b6a561c719417d82fa4474b0f417d86060bb472184fb1d39020e1ae835b1e421af456f817d09f6020c1e982a50d223fb43cb8009203a262a12bc5ed0bde4002041c17d0a5e1af4123804d06ba0d6c79084cf090e0f8423484cd091613ec2768adf041208f439a87410e861c5c1549681050e19ec38c887d1a1225cc41a899716864bc4865864b0ca6020c605896d0bce446c45693bd089a3c5c6c189b282fb0d741ad8f2102fa095c35e8247009a08241ae835b1e421cd43a187170cfe0f4c152869107664f741c787c502ea179c1318de90a1235320bec35d06b63c8435e817d07a61a4400487fa82fb1af4123804d047a14bc1ae835b1e421cd43a084cd099e0aa40be867b10f9095e29786bd048e013426784cd047a1d041ae82a902fa19ec38c825720f24c0c1ef425786ba2b7c35e825721960ba21e9c25706ba58245a38adf0e6a1d041ae835b0d7a1a4438c83d31a9a432c43e82e887a71c641ae86bd09da13ec1e987770ef200244cb43d3886a432cb26425786ba14bc3a0852915be2d1c363873506b61c5c12b867f0ee2195c1e988a3225218743a1835d0d221c646f490cb0ae11dc6153834b2c122d1c3c887470f59095e1ae960906962d1c1ad86bd1686095c32987910f4a1dc4a518b408f23336c51a8b11167a2d04b5887d51786287452e8a728f0727042c5477b914e0ca415982e312fd10d657c843504de09ec7484773892e122229bc5372d351dbe3bb94f28e5b0c4418985008ae315c4ad9456186b61582088c42502210ac63d882b08c6717343194253841a094a367c1e10d9d1a164478684846f16f411b471181261c42378c0d50de1130e2fc84c283ab075470546c983c21b22347c1e10d1d0c7e21b831e8e4b3014a0a471d83ce5b7a0c4c01f03111c361e1906c8e030f446d341a58abe069236cc8a71421152e31f854a8d9f075444a41f983f22ab2364c1d511251a3e0ea888a8cdf0b041a045898b120c022f4cb050676042a2dbc2e305f63bfa2c3d50b222a33da2bcce551a3e0b844c8432992fa229c1948e6e8ad702ac05689da8a0f3bd42c38ecc855f0abc97681c91236241220dd1cb26790f2614c82670eb60d3a1d6c5632afd0cfe3ea9554839f0e7c0fc85670ca62c543d296b082030e64909405f82021a540e782a500a213ec27686910d2e10bc2638535283e35bc74487fd2d1a017c126426d969e)))) (q (q (ReplayFast.packedGroup 6 0x3c0ea814f203a12f4b10810f0a0613b46b484c128e60ea48de857906c2221430044c1863a52e48808d58897b30042e044b39242237a1a2c0e30099088613d8f9a83372af43298b78813b194c5a34069813a01a4110834b013212a425c800f0a6a13b46b4800f054e067c5f68cef15ee5b4204ec06904420d2c04c8487095212e400782a700fe052c29a84ed182e35a4151864117da33bc1a287c722d207f45224069813a01a4110834b09f2041204ec4fb013212a404e81bb182e5d541c582a30336099419c81fd08bf28a4522916914650ce6a3b96d11595099615396b516fa490c5b7419b8376053c0ea8c1704420d2c00780ed054e062c1618a6083172de456791691659027604c84a9013a003c57b82a705462a1c5368a88813b003c57b82210132121c25480ed054e088c0cd838b075e1a3404e8bbb0fe63d2c3d2815f294a290204ec0ed0446088400795f3147e057c7a54069801e01a46a280e304420d2c04e818b05e61d5c01085c52e461c9427d9306813b088403f818a80d301a411087710a5246f2034c52901de03a4110834b01da026425c84a90482535415183e30c12121c153966703b219040cf8bed0d0e24b48c792812b5e093c1a28271013a0e8c03481f0844313e404c848708d203b406b804d1c12420c75b802709f602248478601033a02bc40688ad11ae13b43fb9088840b22645ad4099885e0264064c0ed0c41026600784c70192122c00980ed01ae014427c84fb21f2026429a961b0942093415e81e9ad822e0c6d288b51bd1026615184fb00a2004c00780ed03d214a427680990f4646f48a5959d029e0754b60409981da13ec87c84f900a2003c263848b0026035c04c86010442081423e819d14fe3a240a7818123c50816846907b2c6222d470241e980a2003c0a885292555003e2928265040a0ce426084bd01da003c8c681e908d5003e29784bd098213ec27c859308be003c13282050672134c15180ed054e5b048f194b9182e1adca5e84c30caa066a22fc4c1040a134c25986050d01003e13284d3098212cc25e845f03d2100c20285b1001e0fa4838445f867203b426982051c0213ec19c80ed09a6081470082652c6213e42768601044211f404c42658a5e12f41538b51097a09946b7833909a60a8c25982a715922d245a980c3110e3a9c4394265897a081419c84d3054e2d445a986132981081626982a3098212cc25e852f07aa117c8fa9133002e09941028d6f1d110816260852f07aa12f4259820508be2eacb55801308d5117e25e8013067212cc076845f08d644ecb70445f897a004c19c84d301da117ca468ce104f641fa22fc52f097a0ce42598d6f0ee2222a19cc4bd09820ce459c437fa2763a2219cc4c1146a0ce423584c10a5e0dfc07684bd09660f5407184d32276117c88c8e89058609c483a813321f90dfe19c86dd01da05d429784c109a612cc25e80d708d641cc89d914b20ea0b0c13891f505b60c5c2aa43398f7e03b425e84c109f643e402884f90b26004c29784d30546081406b824d0eb241d416d92c3063a0cec19c837f1bd237f42aa475989f6180427c82a70eb11efe25e84c109f613e429784d3054e452c300875989da0264110847514a611f43ac908089a7130426980ed009a12f427c84b3167211ac89d82e90492035c36e852516762cf4449954d1a99134e29280ed009a130427c859304920a8c10284b3297e1efc26991d68f7f03b4260804d049213e4a5f8593054608142598c7901d24d043df4895a1c65322449d13b03d22e0a447cde91b4a353499288259ee22094b9c488b854e2d4c443cb51169642bc5a445559bd236945c195e723321552414ce8906e6470a3acc7e1223212cc25e96050f1d1c7e1538a37169e5bdc5a8471b80e61d62388c5e128211aee35d91d485a30424a55836d03621c4431c82d086eb0dec1ba831a8aeb1c6c38f87210ae9021617780848fd3483c97082388e770a9c5be468b8d2e1fa233ac35d0bd5147e543811d15d101ee03d851f20c917ee73a8ff508f63fca2fac3c52c39177eb8f8fa48b7b09ec6a885bb85ee0b7c7954523853221f2284c6470ce913961a68a78898729bc50d8353151501a60ef81e100d1126e26f806517ad102e3ae92d683e71f6c331868b244656ea0deca45039e286a0acc92f12562e6a071c4370d2a0564071840b094a16ec2fd85df0e7654dc27784f90b2606f40f98e8b26862e642444431833e2ec465441f383e605642ca840b0b7617ec34a85df0e7654dc27c80e307be0a840f086ed178209c20f9c2490bbe1cec0ac8593037a1a54b4584f901c647e428480670ebe0f241ef90130b761cec2fd83d50d2a07cc10485df069646f46078f6e878f198441441c38cc20f1c0e195ba82b3092c34a81f301c613e424484cd0986126c2ef873b2a6e05642dd84fd00821392205c69503e60aa21e3c661231648a21bbc0b91e2507ce21b80e3054e130c2ef873b09520a8cb3383d50492182425e8d4519e613bc27c84fd0a4612240ef968d03e621a474440e384920ddc21b83c7054e1cec2dd82a30bf617dc27c85f523de038c259928b0a4a303c1a184312635038e39d843701c616ec2de83d506ee17d427784fd09f2177c6a28cf30a4646f48829073081517d61bb95fd078e0a9c21b873b06ee16ec2fa82a307aa17dca6984fd110e) (q (ReplayFast.packedGroup 6 0xeb204cc1ab01322dfa0d5c00f16f102661538a4516fa07f40f68099168d063e2b194510f52528a05fc02d07b102f617380bc806701a483891c31d11006e034907280030004153801b1686006c136402185462b1a00dc0bf0356006c12780010042003c57b80330546063ca7e828b12062b4c8c796db250230e45a9418f801e03b41538acf0cc62ddc51f95790c2614f447586bd126224b4026894d231e53a414785351d4e2c62019c00f054e2dd40d5800f054e2dec520957929420a8c481918f001e0a9c0d58b7b2af20084544801b049e00cc568928116ba12a45a8920704662cba05fc1ab00360084034800f054e02fc55e826523862dec5978a892af2481c2448b50817f0a8c136801b04ca470c0d5824f000200840078af704c60f540c794fd017e240c191918f0c821e8c94084a9033d063e0078069159e198c5bb923f11d622544968b4f231e12a49408b5a817f09b413281ab0036093c010800f15ee0b6c05f818f158902fea7e8903231e198c0f995ad05220a3c05f88c706aa218a136c01b04ca470c12780010042003c57b8033168256f415194fd04c2240c5928097112248ec9028b3e84cb00cc119c3a32bf9063e0078af729fa242449987db15a629ac30983c7240e063a0f4cb252b5e2cea075c4a916b9006e019801b03d20a8c0008021001e03b41198e890f4612a40754233809a0c4c13840eb801e2bdc03480ed054e33bc5f6955d0c82067c434914b0fb640c43048cbf01d6240a0f4c2a3000200cca9f802100d2003c07683572a8609940f484a923ea08cc65f95bd1ea62b1c5a08a7d20622c9459d8903018617720f4c0332a7e07a4132d72306b107a6000800f098e122c019953f00d203b406b82330dd60d5c0ba824d03d25a3c91383cb0c92297a119c7710a69000621b8000842f01a423541b78caa163a000c2a30356000425784b92276093c034800f08d609b2000c1b7047a06ac15184b9095e00cc010800f042e1e8c11995430002549413640018972003c01081ab0f4612bc206806901da035c6d28d4d1bd2000481a847a800309c416d80012bce107c5c1830b06f9085e0db8205847a3a220dbc03301da1bb448b41ab803600ca051d32f16fd026615384af09722d841b796d0806706dc00782a716ea003c01081b72b46026457b8033091612a45438b791a222d3c3e988450ad206f43448f1b126e24bc3a48843119621b449580a30356120c142866522ae06620dec66303370a8c5674033801e00840db809905b600cc20684b9150e2de45ad8d11169e1f4c33085690d1224dc49788cb10da066a019c00f004206dc04c8af7150e2de45a08b5b147e1f4c3308689126e24e446982a300662b3c10280c3250e5b9c10e843d16ca46fc58c847702e61a345b6411b8236211a0dbc099004206dc15395f7001e2bdc0de8a8d0b1a47ec48287a50cc624ac0fc899b054629aa0fcc2a315a906f60078af7095206f40e796d116c106f6b688a80836f0a9cafb80990042003c57b82db037a103439d81b7294229ec4828a89107a21b4464892b073e159c0fc92eb04ca1d2410b84a916ba0a8c5688af5063f10f43464217873e2d4426380ad01461214982848b0906455c9c641bd854e008416d8a8916fa2d0c9768567097224145a8886d119202b40cdc48527964c1204cc0210546066c0de82a72bee1cec0db94a115120dbc04c890312120e7c254918f12662d7410b8af5250210f413a932b0d1a2dba0dec2a7033657dc151802100d203b418f8653037a0dbc04c94a10952198c4818b61235e463c4669281248e182412783eb197d0c7e1538653168e12e41b7419b801e066a0dbc2a71481008601080ed2b3a0c4c0264033801e0a9c0db4021804201fc019831f054e29143298a40863f56741d08033004201fc034800f054e007c2548489087a0a8c18f81b703fa164404c89031212463c4668933042e58b218fd5f7036d085e4b58b2f12d656bc5ae4033804201fc100800f054e022c01982a3036d084e294945c836f062c5ba40338f1a008403f803303fa0a8c15381b715aa51dc5be41b7804201fc100808b006607f415182a7248606dc5b781832e2106de0fe94a50f4a198433183ad031f2b045654033806605fc010807f0402063c1d09314831f0a9c151845f148100ce100808b031e0a8c0198261205628a41288a32831f003c51f408b87424712019c02100fe0a9c0198a670ab2296c09997548067008403f8a29148a45a4b788a3280433a24151802104020c1c1d0901d04c616e42d9808b063d00860c8806901da035c151968d20e2008483b90931d6e3f2c84180330b9e36741eb402180d20a8c010906f003d008610083a7026606da00fc2a706dd006e00d801f2a7e084c00d87190d01007e3dd8942803754fc37087430cce1ccc3af801b074e19cc89e401b8dc21d0ca9f86670eba1d7c07780e90106007c00d8021042e5d040c7831d0a5219aa109c2130dc203b402682f288f73f84734847b1f7912f611e933685bb0454074800f09be04e438f406989f601a2064c2a7033e2d745af828b1675026656a865315a101a627c80c900d20264243800f01da0b7425e8e89058610d44008777148a01fc51f8a1b0ab613b4a1c8a3c85bb032403480ed054e1b3418081bb06421e5c2a68a2d22920b7225ec2a30192026424384a90972) (ReplayFast.packedGroup 6 0x8048e491c32dc252fc13881af1755008600f82a714821954234801b00d2008403f907308d6035c51e94350aae10d2010ca1b0aca02b4778401f803e00040198a6f054e2bac0108ae12a1e198c012402180420d2c1538001003e2bac3ed81fd003601a425c84a909122b7c571843d0cc2070cad6860915da046e36f81048043007c0008033054e2bac0fe801b00422b8425c8adf051603be57680e98e4a5802019c2a70002007c57581fd003601a403f803315c241cc06b846b15ce50d421e8557134a471c4778ab481af03b467d975509ee0132019c01b0002007c03484a9239212245718add087a53e4012c2a3157d0086153800115d6003c32a82a30429007e06b801b003e1b7c074807f0402008401281fd00d258843ae803329fa241c4198501022a204c09c816481d71e541e481e281af007c00d87dd0002028636f9078804307f4153802116de0284a7a8a8929e2156c064c83d120a162a050c01b003e03a410082a700422dbc012806900661b7c074807f03fa01a415385010a6204544098b430a5204e45b3816523ee4d1c41785570f3a238c5a8947101d500ce36f8c370fba14fc1df815110262082010c01f2ea6006a00fc02500360004034800f01da0a9c00f94bd137e26ec5bd9579294e241c482883311ca20f40108b6f006653d454487b103ea059ca318a1d027604f401380a1015a2d9c0068b5109c6149c47084a902d635a45a184dd07520d147084033854e080467d818301d213440f8933902a22d9a010c2a7003e2deca5389031122463c0079579000252f4012806900422d9c61a8a1d17b61af408a81448043006c00782a716f655e401080e904020004a5e806901da054406486f9095212bc5978b5116860e3491d8033049e0d14a5f40c9854e2d748e48b2f2b5e0a8c568402180020a9ca7a8a890f62089a00fc02503fa006c000800f29fa241441e801f081a00841a5807f06a6062c26184a9073253c48fa811a8043007c06481fd29fa240c448890710661f6c012801b00020a2c927932125fe059c08a81cd038e2da454587130402485cb7f81bb16e22cc41c5923b22fa0d9412882ab07fa0e3c569401f804a0c8c00080d701de12e42548b4520ea26844ce8b3b004207f4a7e8903119a463c00f40ef83fa53f4482883d120623348c780250646006c00080d7031603bc257813716a6269c4d18b4905462b2400fd1c1003e491a09bc655026d03be59c96db004103260fe94fd120a20f400d800101de12a40c5828b16a65b6c064418b80fe2a7ca8b84c281df10340fe94fd120a20f4012801b0002003c077834b00fe0d4c8fa84c3073253c408dd51b16e103be0fe94fd120623341458b5f0cc256ec209924701930a8c569402583fa006c0008069054e00941af910902361f6ca7e89071112062c07784b90952032433096d12b76193c0de91ad268a54145a28a8b035613148e49015054645ea0decb1d05162c420d5c0d7082a1454706418ba9fa2424499806901da035c32a96db1c1241dc343932520e217ec15e8e8882372dec8d68b1a81df087c5a94025803603b401286df0099009600d9753004a0004153807f069a1394aea8b1707325b5a012c01b0dbe14a40778e891242311a00fc4470c3d006e00d800100d2003c07682a7003e0d2c01281ab169e1df4aa98b75136e12e425491f50ca62d041518cc30236062a0d5c00f054e06ac2548adb06de2d44a3b82a3159106ae15395f7004a003c0d58adb06de2d44b688b4883570d2c00082a7097206acaea8a4116865ad45ae94a10546240c568918f018619a4aa482931d4e2d9a0d5c0690ca607b40fe813785460ce2012c34b000201a400780ed054e2d545778b7916fa291425c84a9069a57dc5a38b6105462c7ca50866115aa47d448191af231e1824940824f197d007e03480250912000400f83b10546406a012c001003e45241d8800f00360a9c1b782552169007e0008025035604dc00d80ed003e0b7483584fd009906ae25c8069001e12240d581f3037a2d020f9c0690912141474441bd80d203b41a282a32d1a52fa0d5c001004a04540348489095203bc07482a72bee06ac0de8a4103db28e43308ce9242a24da0dec2a72bee00049a3813915661be48e1827083570004012811500d2122421e82a72bee12a45be8a4516c25284b7b8903039a5b2209bc0ef00020e2c8e28b32813345240c08b328037000400d8aef00360a8c000800f034e0a9c5748aeb157e158c3318b148037006c04c800f054e2de45be8a45283a0a9c5be866303f1026600782a703da2dd40de81ab054e003c0f68b750fa60004aa9877d0e12026468c839b0cae46ac3448b6d126e210c09b8a870ad23c7a09bc001026e0eac9a184f1004907b60d5839b0cae0a9c2b181fd24660cfc92187a50e9a241458a892b16de2cbc332934305f613c47a541ab801e0a9c52081ab0cc60a8c51441ab947e158cb79401b8036026604c871700d203b406b804d01c60a8c11e929d104a35346f4846d1b49063e12d88de813311a4153836f069603b4000804d0d7a02640c7834508d201a400782a701ae2ba45ba8b7707361f4c2d08613168212bc5ad86610d1224dc10b88d3087a44ec11e9287111d063e00082a7035607b4575818f145507b60d58563073654b20d5c56300020a9c5768a4316f60e6c0fe84990f4a))) (q (ReplayFast.packedGroup 6 0xeec690405f854e12fc34a9327008612ec02f81ab01ce323c6b780e5085211aa073c4bf0fce017c0d584bb0d221a5402180d701cd06ae25884bb227606ac02f82a50086062c235966c8357017c3f382a7097e0a94993874f0b2a08241de869103561b3c0ea83070636429a0d5c2a7097e1a54972805d0976017c02180e78a5e039609c8d6f1efe3b3202fc2a7097e0a94993874f0b2a082402f803b25ca09149fe83bd059e409c31b827106f2186a02fc7e7054e12fc1529327008612ec258805f227611ac348825f04c221fca5c8a9e80bf0a9c25f804309620a9499386d3047e12c425f91f50d2a17942ca84bb0fce0a9c1048cad0d22017c23089692e0a09c202fc7e7054e08242f28cad08d640dc42487451c620d1c1f38a9f01ce077c5e040438b2a12fc25d84b1054e13ec34a948500be13e43fe85c90b6616d429794bb264e08fc02183bb08c65af407283230cfe37a4412841f086a17bc463911b10a62474af486170e4206ca072c0e52379066e07286b08317130419041858d9a4074744417f86fe41c459c41518fc64dda0a7c01120e902ee05492ac813b03640da816d03a5025e00089e680af0ee406195af10ee0fda020c001002204e4154401180ae452c1168287013a0d2c5a08011012e02ec02087c31da900468a5822d06960044143809d1682264c160967d0afa04bc02040bb850e02741a5914b00ae0f540088b41045a099c04b93090082079c95b4011a29608b41a5805705463cec1438139002e3aac00893710175015e8a5822d069609341a5914b00ae05441168287013a05fc5a080412cfa099c0a7417f85464c9a0a8c22d1d1a0a8c12682450076502c33791df0f864c24993826680af452c1a5822d0546015c126824506820c2c18781270b061c845a24057850e02745a0804100ae1d6c2db414f8696452c0a7804100ae1bb4a83414f845a3a34151824d25ca00ecb2b8d18812f0a1c00883d504ce09c202bd14b045a0d2c020828700223cec51a813916862e7c5a3834b229659f40a8865303c6057c02b8b3b0cf6405c9ba8267238616e470b84570811015e3308b45167a2c94af286f50d8d01061a5914b045a0a1c00882a30082025c1268423297600f468c857d00ae1f0c160830d26124dd413385b307d2033c81c8969168e04e45a186530c562d1459d8b25165619841da8574812f08b4143899307aa17847b78b010589010614380111326010414389930696452ca9a809705820c340a7817f2d32539c2bd417f8f864c240f0878903b9053e8e1846b09122ce204bc22d06860d0445e87c303be079c37786ed0f124c248268f6e80830d2c8a583d50496038c18e82c104ce08b4746809728161f0c0209682812f010488940118696452c83a953505463cec1168017264e00443e187bd281215eca0583430b92077c126829901c6178404b830b2a7e1e2474a4097a2960c8c1a5818506d61e4c135802d02a224ec11293c710c900468a5822d06960a8c75580111d1a5a0c79d914b0696053c04b9327002e04e4525824d0126038c0bf8789207105fe26480cf101d053e993801702720d2c525809309f6203a04ecac720ea452c1a58f3b045a04e41518b09029e01fc0b3817f16860274b688b3a82ff16145848f5326ea0fac2c88b45120e28d4b538b3c82cf0e84b3e4151871659f48bc414fa2960a8c1a5822d02720544b3e83a3029d05462c28f531612164453e89051212279c51a8b25107a206c5e9414f94fa2d0c0e78b46828b0a945634139854e452c19182a5158e051459c89e7146a07ec09c84b1167619a405b86950cfe02ac9378815231e23344a38291248e01542f9822b049e446c48e8c1d280237a20a2c4bb027314d48a5834b1e762b1c1538b45028a04e42928b40828b0a9c4f38b4522960d2c79d8ac709622d042539131167104f62538b388273279ca6a821d167647043bc8878826f02ac2a440f3967649cc85540ed9c46435c20a90bc81d302dc05c8ad681af10b41a78517084103162e8926c80d31664079860105fa0b9c7c1404d8bb61672019c5db0fe900965a08b11168a110451a4021abda4c6200fc2130a01006e28f8a3e801f152cb55400180360004034800f054e007c5ba89b70042009425c84a9006618ec244804d018a17acaa940c596b619845a080c51d12311ca3f91c316ee05ac8578b64809b0a9c007801f16ea00942548b5b0cc2006c25c80ed06960134062cb410d7a1b7c3948b7680670a9c007801f16ea00942548b5b0cc212e45a08a3f0002008428f8ae92cee03b40f187252aa62ddc30087290d7a0132012c00f003e28fc00080210a3e0a9c5ba8b4f1a2219547298021001e007c68882a716ea2d3c32a800115d20a8c00d96771d860ea43af8a8700d203b42358ef11fda5a342af95531d122db4a41804c80430a9c007801f16ea006c034807f00422d3c32a907308d6035ca1a8b6d086a353413891c708f20e2c59682b904a2066a010c01b001e007c03484a9239212245ad8b2d087a53e40cd401f804a0a9c00f8a41004228dc2548a390cc212e451a898500360004034800f006601fcbaa81bb239203145198489029e10f4a3f817f105253e42e185a914510096153801f1482008451b84a91472198425c8a3500360004034800f09120094019caf72b5a03a45214025895212e400d806901da) (q (ReplayFast.packedGroup 6 0x149451a811f1679043e087801f01a23dec56f9609168e2d1415389e702722d040ff90c5167a54b40b5944c821f03445a3801f054e279c9af810f16822c943a68f7b054a2b1c1d588971672129c1538b3b038a53e40dd843d251e049a087c0d1168e2c943a6935f003e3dec5a287d109620a9459d8ac72b5e21d425d892b1672195c3c040d1803e2d1415389e7054a2b1c0688b411ea644c4a8585a31672240c65a84a7231e40b40f440d1854e279c51a81fb054a12c406884bb167103461538067196a2cec4f38ac701e64ab459f88152e5a44648c780d52b5e10ec592401f8fc614bc06882a7028a007c1ae810f03960282087c2a719b6279c5a08b47167202dc09b40d18a5e043a00fc01f0a5e034200fc52f0d2a1b5c371859b0cfe271c087801f049a131c245818b0369034634a82a70fc6043c00f824d098e09a42459143054a1c5c80f8603244e0344250968d1b4a31bc3268b8309f637f4161897083171a6c27c818b0c8a31ba0dac6e72cb608d4ac884f920e62ce2087c1bd0d2a129c0a282a5054e279c59d8b41168e19a43ea81c314fa074ca268459021e07541ad8c8703690756971843d2456122499984f3191d043e51a8183054a0d7408787a1026643fc16141d3854e279c0ff81450d2a129c59d8669016e2d1c93589031212463c40d82932282087403581d306ba09320e9c2a713ce07fc2538b3b168e49ac0a28903119a4a1c21e918f250202dc3ea8f2d038629f4b048275248646dc59f87472455070e15389e7018e2d1a0dec67f138e0a9c0e585eb0dbe58041ae8c37089906d621d83ab207d052698183a502921e5a0d9c001099d027608a8155013906ae0c087888337038c126419384f209dc767418b8a6232420c2c13f0df60da4351832c8083010483a417f88ea14da057ce5f09f606147d984871f5618d404483c51f5e10bc23480911baa009c0f181bb236613b40bf8fad101a208c07c9407015e048c462807300da263c006418589f63ecc7d781bb236610ca0bfc635115a501c2768fac82df1a34897919b25a9055e04480f92582501a0a8c3232cc1045e21c8038821f14c401c410b9f223a8c13d905c81cf394413d8f4e81cb1c8440140c589f23e1a02fc291205a039201cc2a700be4b9402e8039054a010c03580c504e23a2496e80e6818b0a9c02f92e5054a4c9c021968d0ff6052c263405f80720a9c152823f008601ac02f80c519b2039e66d91bd0c82564c67780b719ee205440d918f1212161c2c8879f2b0a0a441d180e584a22cc2062ce89018a0a94b4680e50ffa41c42448ae081cb0a9c152968d264e09840218039047e14d4a6a805f03160e8c1d084f9225e122424792da818b0a9c11f8039008603149938e890c020b6c15296bd04c25a342c493cf09f240b424490732ae5031616d8cd92379017e01c82a7047e433c02180c500be0b6c1808cd92af5017e15380390d9a01ac0219327219e08fc062805f06420a9413882612d1a52b427c84ef268611ac8f8853880bf0a94576805f0a6a535413982d50b7e5af202fc2a700bd031601c82a7054a010c035831900d22bb4366805fa1ba554c2c3959480730a9c34a801f08d21f8c38b82a5264e00e47a0842300ba592c06b825f02de4bdc2f386850dba19fc6a68de90c2e2f744914039854e08fc17a8695003e0a9486785290d2205bc02f803902a213e427d848707c21c0c6e7818b05aa15e4b5c405f8fc60a9c104887f2dc6323c37386e30562160201cc2a50d2a007c234823f0cfe41bc6a688251bd22e0c20783f2803f010c15384c72286007ca4281510b6616d42f185290f761c2427d84ed021e52ec993845708ca4e8c7a1819a803f010c3f184c7054e00e436e82a5047e4c9c8a187170cfe017c00f80c527b203946a688251bd217bc30b892311521c02072c26104be1a6c43f82ae818b19fc3fd805d1a9a2e0c412862f1bd1007e02f80430fc6131c1538039054a08fc86793270e2e082433f806b003e4b943fd805d1d9a13f427885e5191e41043c78117018a169413840c585b604cc247847b04ae031200fc7e3054e450c263820901ca5a843738745191e0c8418e90410e123564324845d003d03963f182a72286039c397869b04be0394ad596e32c06077c0eb947d0216454c8e283810f9a33b2072c2a70fc6450c073869b04be1cbc66d84c704121df40728f89092e18fc54940e5854e277c072881b12120cfc577831504e1039e66d82090e8a17943848705160a1df42bc89df01ca206c484833f18162bba072c0ab01bd017e83982a70fc60a9499380432286131c74486cd04c2097c3fd871d06da3b1c34d93d90af2062c5704043808612fc25d84b1054e1d3c34a805f01ca41cc0bf89fb01ce13f402f40e79a6e1b347448b0707da34e42de8e0681cb017c15384bf0d2a4c9c02184bb09621f9c11f80e708d644ec2318461085213bc2d9863f0c86154439781df01ca0d04378827081cf12ec15384bf00be0a9434a8595096214bc51b8b391ade14e456489e923ea0ee405b81fb09fa0bc440a845502ae0fd40b683bb01ce06d453f40e7832a064cb1a405f896212fc073805f054e0a9402184bb00d605fc8398a37047e535456489e9016e07ec1788819106648c45a540e780be12c415387e7097e0a9499386d30e9e16543488185069e1b3474481d50f96) (ReplayFast.packedGroup 6 0x2b8c1ff8ae50a7203ba20dc41b189514e637a92b3039a11b228fc3eb15d22bac13481a70a3e133c576926300e628aa28fc51f14dd14de84c8aee8a3f2bbc5758ae9213209a228acae90a0a44ac13445058fb21f5457684db15dd13de15284e4899713941348a6f00ee02e457184a715c2159426544e594de28ac57584e50fb6529c9768cf115da2bbcba98ae689cb242440d826909c3029c06f44dd945609a457780a721321f5497e8aeb1dc62b8c2568ade89b71164267c40d099d134e2988459099f1f7436f84cd801241e2231c2730366121c3cc42b9814e118a082c6df0fba1e3c15c810488bb0e7422e44cb81521e0a264c62b0dfd076e18a82f2806f103c0ed4005806e0012262ce0f03f9130e62780ae817707dc05d400f8c7e003a086c5d92ba102f63ea86fc806f00dc05e407b821a01ea260cf7503b112f63158e3a88af017422b44b9882623421dec585077912be016862c82c31cc40b040858ba60212204c69508110b2e165834e85df0bbc5ea42c5858a0d921c9c3930bb912a62ed86aa86670c0c199449b9bfe138224cc30515fd123e2128aae88f7057c64043cb83c20f2a1f9d0a50cb2249488d88ad277a03a4a1483f32c3e3a1435a8e3e88f31a5c3d643318c720cc4150446dad8a4bea231c1730ab62faa216c1b1040d0d5616981f0807f00fc72841d3846629fc1aa80a70fb2089c0e94233885a29fc0538232869b09a4104834d044902be0578fa882df5a340b7403f807e1802230cf6d04ea396a1f9cea11c9e0bac73441498f6a0fca000c0010291117e00096f488bb000449f41cb8396126a22cc1cb0ce90dde000837680c3000403044578002592a22ac0012975020e0e5808280130004004444d8002169207ec00101f9020600080808867072c2f5442d800215aa214c001275d033600080cc86e300041b844238002136a210c1cb10711026000887087fb00049c242d380020b4a0a6c1cb02990916000824487ef00044e1429d80020a721f9c1cb0c0d0fa60e58cac87b300044a942f383960bca144c001051101de000807687af00049e243cb839624d21e4c1cb21510efe000965e877b000478943b983961d9a1cec0011c7104b6000812c871b072cadb4383800229da117c001045d0e060008cce86ff00042d5437d8396302a1bdc00119b50de60008b0886d7072c5eb4369800227fa1b3c00113a10d960e58f6e825f072c0974359800227621aac0012b490d160008cb486730004a97430f83963c1a183c1cb0e150bd60e591a285cf000464542dd800232c216ac1cb0d590b3e0e587608573072c31142b380025662158c0012b290abe00095928557072c67542a983964d62153c00126b90a8e0e583bc8527072c8c3428f8396444a139c0010999081e000820684db00044bd426b800225da134c00113bd008e0e5802284cb00044f2425f8396171a12bc00113b9095600089ea846b00044f942338002280a115c001142d089600089e2843f00044eb42178002284a10ac0011429084e0008a00841300044e94201800227b20fec00113e107e600089f483e7000426441ed8002132a0f4c00113d1077600089f683ab00044f741d3800227f20e5c001041107168a483c90f290136181804c838735442dd85de837b290c5af849516d106d6a6a95ab0a69062e18181e282f32d1c329813c82ab0a1c0a2c001055104f600f8b4282734254176903a82470acc40086e4821f091c01c405f9022412c82384131be9015e02b82a713e1015e153834b06b6007c66d8357021e017c4fa838313da015c152812280af043c1ad82a706960d5c00f8cdb00be27d4a5389051256277c4fb839d2a22275c4f484a700ad048e15389dd06b627d4a538905107a240c448871306ae277c10487df0246275c1cc94f12bfe54641a741238fbe1c4c153835713be40b411e869113ca4cdc1a78251071a0aac3a3836680bf01cc0b480f30f3e4da457682a515a6443c05b8815252e463c02f8a8a821f0a9c1ad89d31486542c4818909231e206c08784a7146e44c41528a28821f0a9c4e98a39267a029c50d8057054a40b451495af1465015e1ad8535098e12f4389835706b643ec3488057003a1a5c1a7850f0b020dec138405786b60d5c87d871300ae0a9434b834f0a1e097c138405786b60d5c87d84bb003e0644389846906461db415287df205a0d3c42a82470b02466c07890f9054e336c34a8435104a107c6f48da50092231c432882b11fa048c2b7807302aa27744f589e502f2015a07fc3b9231e238c8e0861f2b3e1e6c99c886507ea03fc3fc40f3a186529a074ce7d1ec209ec80240d18ba2172c7d9401f81a2007c53e82a713ce03a459c80a9168e15a432b8ef081d3034400f82a70976071200fc0d1054e279c08f8b4701d22d0400f82a5158e02dc09b813c803f0a9c06889e7167602e40748b41023e043c00f8b45168e1f44079944d167e49ac7968903120a224449587a1164a45e49ad923a81e703a4263810f01e62c941d082a5232d03ce59d80e91682007c5a28a35294e240c8c795af028903a606882a713ce047c0878b47096212ec1528b3b01d22ce456380ab0cae03840798815167e463c09c8e992b5e093cb278b2482730e2c8bc93831851047e0fd8a34821f034408782a5158e0ee42588b3b0cd22b7c00f8b45168e0a9c4f389a1133a))))) (q (q (q (ReplayFast.packedGroup 6 0x841b7807f01e607a451b807100da2d3c5a887db02aa03740ff89a700fe04dc04f80d901de1f74b0086df058e014c2b08591164e00bc5898907121e0ab409f847711120cac196934701ea15c2077c1e9026e027c03f8a3700e201b45a78b510fb607fc4d189a716a6529c22289070c16183c4a681a716962f6c5f48a1d28ca03bc32596d0834f149c06e413780fe07a451b807100da2d3c5a887db01ba07fc05d8b5308da0ddc22281cd01664d1c29380ef946e2d3c06e8b53294e241c472840d1346269c8968b4b121a3cdc5ed402183da122c5a781e901ba29fc0638b55014e28dc5a887db03fe0d9c2368907120a07240e68833107a02ec5a981f5004203bc8e786ed2bfa0e2c0d18115135a1344271904481df2d3c0f48a7f018e2d54909838b2b6211043768b130e1e54aa06ec1b303d22ce41e780dd054a2b245a781e91672136c5aa87d503fe4d8c88740dd83d22d3c59c8b532a16242440d8a3705e202dc56482a5036502f60f48b4f03fe2f0c2698b54817714c40d94053874e029c53f402f817a2bbc0178a6f01ba2ba405d855b15ce014c077802104d202e42368aea817702ec06e813700a62bac574802104d25c643f4413795d209a40178a6f03ee014c57580210cc202e456f837115de159c7a88c070826464a06ec0bb0042014c575866104d202e405e8aef096a28ac56f84db22ba2bb205ec02f14de09a40298aeb25a2008205dc269005e29bc0fb80210916014c5758ae1017602a405e8507099e2bba05ec02f14de09a457080a90042014c57580b915d21f6c3c3402f817a14bc574802f15de09a451581fb0042014c57586612dda53f205ecaed017a28ac01080530a3e2baa05ec05315d60084330802f15de28ac57496ed294d00be1348a2b03f600840298aeb00ce2ba41b887db100e5b441bb843d08ea5c5c570402195c6037401784ab005e128c515802f081a1c5c01084d315dd008657082690156014c5758655034e2ba43b69751017a158ca4f8021120a01c490f81b70cbe21b493e838b16660e1c140402f8a5e09a456f8a2b00e6014c57584db15de1f4c4ca8ae9252a1c6c77196c702d2241c08a84e5005e02d405b80b3069623940c88abf03ca14a45728ec913322b6411695aa81bb2b8c0298aeb04d22bb43eb80dd069604dc56f861306a219ec0698a2b237a01cc79d930915ca0d941f584a107f24ce4268841912124a5457484a500dd10660298aeb04d2206c49980df2902029c577807f14dd0fe6134807300a62bac47388e3103624cc48180df29024a540538aef15d2019c5374365a5e6523c20c435195da014c5758269157e2edc515413795c60d4409b42cd84be0b341b2435195da03745718a2b06a246f4206834b294e241c48188e5231e132c5728bdb25e613441f5869307f219ec06984a30f321376037930887f3014c57583f904d1132e0298aeb04d2535479d821d07f353fc55f40dd81ba1034576805315d626541348a2b03f6132c57494a701e61114483890900da183c30588e51266149c5728bdb218a4bcc34e927707f2197467444cb95c612ac06e4445a8c253f43d4872a826f12ac57440dd95da014c575826915be28ac03dc6130fae01ec49c89552c4d01ee40f883705e20734313405380a6037457184ad00f5037613480dd026e2bba06ec4d300a603745748a2b15da529c481918f088a2bbc81682a515ba56bc55f444584d204de05c844515c2014c5748269145607ec09b4445894e2b8c26584b715bd03760298ae9145609a42228aed0fb2137456f80730996037457184a715c113760298ae9088a2bb45378a2b04d212b425b8ae3294e2b8448480a92d9d111626984448997014c515826900e61452222c05315d21374537407b89962b7a029c269145612fc56f84b115c612542928ae480432b84575844515ce2bbc2ae865100422ccc85a402181762b845738aeb15de13dc55f80d304d2527453780ab088a15743a586510fa626540c08271049e096ca1a879900a616140ff89a50a9247ec05e9673004206cc4818905039202d4059865d0cbe447c2e6840d11da21b4464854301b60a043f8848480a72b9c2ae874b04d22ba41018a2b03e212ac029807b15be01cc06f8817119224ac242877f07a21af41b5850089ef09a405592a703f628aa222cae715de157432887d304d20e2c97591ab12c6258432e8663103a232c43789330d0e0eac055910d050a0a0c1b080df088a00ac48091a504b102ee570826915d62b9c5718c2d119a24b405d8b9d15dd02ee1348ae715d62b845718c2d119a240c6128ae911aa207c03380bb14dd133e05c905a89972ba42828269145601cc94a851512122b8c40d84a715c20bc42828269145601cc06e9295120e20cc0e6862700fe02f457740dd84d229bc26580dc86e32b7c5748269099e2bb40d38aeb0c260a2c1b88a2b00fe01cc27b45078eba141c7f68aec8a0f2bac38b80ef0eba295488c853715c6129457084ab15be1ee430985068a6f28ac28fc52515ca09a48ff852d15bd03be13480ef00ce029c53740ef95d25d4c57680ef14de485c67d8a2b28f62b92077d75315da069c5748aeb04d202a40778ae10a3e2b8c251845315be1e6430983708a3f09a433095ad2e362b7a20dc43d100d03be57581910a3e2b7c0c88ae904d214dc1f58a6f034e2ba413480a70836) (ReplayFast.packedGroup 6 0x2b3c05b84ad003e129c0078061021e023c26d8b77015601d412786910d2e40b43e28af70de649bc40c8815129a463c1468291043a1e7ca7b834b22e61c9c35e907881331a54256801f021e129c03a82a50962129c256801f001e0184087808f2d1a0264235816f23c640b48e7409983fe12b400f82a500c202ac2c58909103649bc06f80731451023e0558ad516f202dc0ff92fb103624242c58a0502de3694046c073148901ee0c98e6080eb52fc02896c080c3129c029400f894e014c00784a700a2000c256801f00c2104c32b810f054a1a54b6094cd2d1a01ea007c4ad003e195c08784a7054a1a5c34a8cc3001e11aa030c657095a043c03080ab1b710186256810f0eda129c25882a500c20da40b78da480c3195c256810f1c66000c256801f0826195c86c84ad003e000c20a84a700a24322021c7df01920e2c90481a917de09940b681d50ebe5c2c2778550807312dc25f84ad07620ea43af82a522ce035421d8043086a12dc01c80528087014c8e781fd00362d6c5b681a5150900e625b84ad22765c1a01ace7305d638fa019c38b06be452404c8b33067a080c1c291e50c7100aea298dba804f091c021400b9bfa3a240918da517061c844b8400380c212dc03084a70016000c34a8e6a8017002c015803929ed002e302823f006619fc09e800300c211a434a8fc71bc2233c1e1804b004e121c7e88fdf0c6a00d42768fd9280e22b400589251e1e196427e87771fcd002e0ab85a70b5a002a01acfdf0b3e13ec2768f0f02ae3f62019c0030d2a3f92001c0ef0056018400184b70071000e030808d00ea064401a8695000600ac84980dd087a13e4276814b006643bc7a782ff2a3d023601a82a5011e466c046408f8ebe023627c916680eb00d434a802b0b060ec41d784f9047500d601582a529ee1a54001909300c211a406c84a7096e33e2001c06108d219fc06e863501ce1a54015827928da09ec2eb83c5041603bc62f8eb5054a03d47288035175e214c42d8857233a20ac40489270cb21db40018c0307620ebc1868361021603dc15b8323064a0c9c740823f274236dc76b815f0096023409087eb00ea07dc04784268007175c34a827b00563ad407a8e51175e216c41580e70322045c0018db681eb018406e843d0295039e34a802b01ea0be416f82f704f251b413d80ef01ce3bdc3508ea281eb09ec75a40dd8d2a037407a90e681bb03d434a827b1dc100c607b8136805705540308695034e00ac0e084bb094e12dc13d90f301de160c11e8247054a1a5c34890091c6e03741a780490932042c018863107c20f22018c089078a00c4105822d006643dc9d9869f10a6217442682531e8e179c86d90ef0a3a100a116c3c509fe3d3c279815721dd07060d3802b0d2a03bc13d94e121cd00ae34a802b01ea3b82015c1a70d2a091c6db802b1dde3bd40aa80ef0b060a9434b869101ba126408581c109fe13d477b8ee905da2f7a0e0c06108d21a5433f81a71dea18d477781551ca21ad427c8ef6834f1a5473581c10d2a069a0e0c15500c211a434a867f1fca3f7c25b84a7090e3f4431a822d0382577c7f387770cb22494456940709da3f62116c04b00923f1c3028f6683831a540e0823d1ecd070634a806102aa13fc7878fe5090e3f4431a83c51fbe009c106815709e63f620d3c2471bc10556030848901eb0a9407a41378cee0bb46e54111ac02452207fcf7d1bc1018602982a50d2a018487180f5ad1a03ba030c0f500a5003e24b8111098e0184007848e81eb1a54766869509f213ec7a786951fca43dc879840709da43ba077c6951bd103762c1901d1bd1036634886970d2a43347f2909127f251b416d82df05ee37a4073901d20ba042423c833b1609000e0af8002812b01dc1fb82af08622fb2030c09500c102f604d8b3481770c0c300409b9b5213ec3fe407ba1a611cc86c406f883a3b62029c02103d202ec0338a7f146e014c473881b01362ce403984e080a7008429680bb00a62d2c51b806f16a64ce4268807b227e44b41f580bd16a207a459c8423092a4abc5a48b1301a619ec3cc9435261101ee0298b4b146e01bc5a9933909a244b41f580bd16a200840f481e10a5a2ce421181f300f619ec3cc84dd1add02f651b8053169600840f484b11692125425f8b388177008405d84b11692014c5a581e9146e12542968b38817701bc5a98b550fa2014c5a581e916a202ec53f8a3701362ce421190af0c2601cc03d8b4905120d941a58a9f045a0fac0b3937481772d445aa8053169601bc5a986f503d2064404d8b390c260dbc1cf80a7293a52047618b4d126e0ebcaac81c0813714b40104087925a33a2037c52f0041014e292802183d2037401084ad169202e45a7840d03fe268c4d38053120e240c484894d1036450499e8027146e01b4217806f16a6139c3ec88cd231e19fc94091c1248e021c07f91ad29d214ec13a92bd1f8101be29880dc80a707a45a7950b017a2d4a010c02101762d4a010ca37034e2d2c0a08b4f03d203745a887db03fe1644484881b12062334483888911ca20cc0aa840d0e2e4bcc0108b1316422234b549053143a012404d957d00e203dc99e85f5241d00860aa8ac9045a00840f48b4f146e069c5a58bdb09a22d443ed81ff0b22241c47292f307d6055456496d116921e640379016804328dc0f48b4f03fe)) (q (ReplayFast.packedGroup 6 0x6fc0e381c916a614945b4806716fe1d3408d87d3148607e4055839522c614b407087a9168a206440b807310662394436892b0a1a058c142804d1735021e21e808684c7290c2528b5f04c607e425a84951689098e2928b68831b07e408d8769031a098c2528b5f0aa602e421e920f11aa207c1398067151607dcb4242738236098c2528b5f03f206343b48553087a483c466892d0cc233a45bf426384c6046c0fc8b5300ce2a2c0548655031a481489f972d22323bc406a84f301c658ac767913b272e12ac9f78b4484c72d4c08d80a304c6046c5bf87d303f22a2c1c8856904d31e4449b89632439098e3b482031e8613c460a4087a41e233404341118af20b6c2c4944881b30364053811084c33a2417b841e84af3f247db8c1b1cc506f609f82a9027e094c03f8421037a3a22129c001238509462bc802e832f1b5409f41959e9e3f9487b84a921dd009e2e9802680f30694677955d24260aba022c9411156202c08e8197032a389c022807884771dcc06040958b0a0302001c003012908d6001845c845f000c231422d8006117a040c0030101033600180cc8457000ca5e422580062eca10ec0030539085e00183d8842b000c1eb421380060efa0f9c003073907b6001838283ab000c11741c180060e020dec00306fd06ce001968a8353000ca6941a780060dba0d2c00317d905be0018be282af000cabc4155800655d20a3c003271105160018e20827f000c0a24137800609ca095c00316b9049600182348243000c544411b80062dea08bc00316e904460018216821f000c10a41058006084a07ac003137503be00189be81d3000c4e740e78006290206ec00316cd03660018ab88193000c0f940c3800607b2060c003036502de0018bb4815b2adc11540a18006149c200852504e5026614783408127371c6ef8e2b009a38d2047c91511bd01f617f85451fd101be389876b266d01867fe83cd2009015e1c5811080870cd43b54039837a07e2013c19d0eee0bba00fc37303e1003e94583a320f1000e15286970006009c25b84bb003e003c01c825703fa0dec10480430696015c112813f00de529c5e1806103f2077422c80a080df241c4818833119a4ae49904061a94e2f0c0fc800903b9010e01384b7097600e40fe820906f60a9412b800f021e1a54a7b821d238221e448594a7178607e408d81dc8073003c01384b7021e12ec1528039159e0dec2628061221d00e600780b9004e12dc087801f054a000c0ff804300722f0ca85929500de09fc522849500e62dac6d2854d0e0e407423c406f8172136c521807305e201866d292cb1029010e51491830fb21f5456984db15a900e64818909119a206c923841319ed003e01384b7003e12ec00782a504aa2b2c5ad80b700722d843ea9183147100e60078027096e007c25d8b5b054a2b2c12a80b700722a0415384db00fe28e45af807301e500e612a80c7014e2d845ca84db16bd009e00782a50d221a5c34a80530086095456580ab016e01845b08039097e009c0338b3b150201d40fb968d24de20541c98b290f8a1d7c037807d0a2e1502037c55f0d1a2d6201cc043001e01845b082a51596095405b805301562d6c15392fb102a206c8c78909007240b4594825105221e7c2c8403980a6003c021825501560a9456580b716b64bec40b883d098e01845b08a810aca54047968b290fb22d7cb00889f0071018600782a500862b2c12a80b700a602ac0308b5b054e1522030c00f008612fc59d802700a6195c12a80ab147201cc6dc404380a60a940018061102a205c46688c90086095c05580b900de2b3c25f801f011e2b3421f8491081e11fc2408a6b0cae019c56a408f854a010c0378acf097e007c013869502de01d2037c2a50086095c02980ab00c2206c484881710da20f440a88cd001e1614263808f0182345c21e847100de11aa047c695054a095c05581ff0172152456a8c1d081a000c33f9401123a248c88d8809286e023c127968d01262c0c074838b2bf6162a049c2a504ae024cb00950b15a5024e11e82a52d1a095c0558093074e362c08290dc81270a9412b81ff14d615942c5408f84ae02ac1388825071608fc11e8da51d122a8403f951514d5010e0308815119a463c029800f0cd2030c1489247250e093c21e808f098e024c0fe83790085024e007808f098e014c055840d00061a5433f8c1d2802248c454842f26da4cc46a6408f8d2a12fc0138075003d018602982a500061a5433f8061012602ac05c92ad01be07ec60e8a29011e104c09e84bf147d023e03580030d2a19fc923808f11aa093c43d80751706470409e8619083a05d2047c669011e491a049c1fd097e007c01382a504ae014c34a8075049e04ac21f816f03a9023e092829080c3014c0078585098e42b41bd804384120a9412b8043294e240c8c788cd2b5e42ac9438265063e0752021c2a504ae030c20680030cfe187448e87ed223607e40218903231e2334ad791c12156491c943826503aa45b4acf843d0ed2051a021c33f09a60772007c061001e12b400f84a70d2a12c41528691021e01d404781fd03ba024c816875f15ee087c056856500864c3a049c4ad04c609842dc83b3002e427c049408f8d2a129c256801f021e0a94258800f00c201d4055808f0132478c13182611d0e16e491783b281330a9434a84b10132) (q (ReplayFast.packedGroup 6 0x19c15e8075090e353421a8205069608fc16190f91b4a107c23482410f9237a4a5f86dd2792001c2218e2f033a309c0224067847e03840178075057a0904102848708d2351c6a68de91b4a1364455880b02ea2e0c03383532809038603a82bd048237a41028271090e0b6c18b81230e4208fc06dcde91a9a52fc0ba810681ab0b0c0004075847e08f403a82bd000213f41614075857a09c40918205069603541208de90e4204fc0ea8213047e38a403a8da501b60b6c18580e117060f0c2f68633100a07bc48e85030fda1d4ca18848b01d60d641198533018503ae7368e590f5e396a070c2bd01b6090411f820500ea37a416d81230e42048c9808175020e353206dc2bd047e36941208205069604fc714821303aa08740918de901aa09c4017877b0212558406d80e1170646f43f2842d02a503860178271100a140c3a983b10fba442206dc205069609c401785e90ef50356120823f057a37a4091841f040a0bec1a590f905860354028800a81ab43e415e864d024601d42b68d4c819f04dc22980c08003000451b40cb84fe089ca61934c816b1f4c329918881170c04190802e801b57f4017400181ce082400680010caa286c51f8011001e2912008c7d30ad20e7c1344001801a02d40088001147e080c52280cb146a184ca408931129a149451d93570d8a022c01740cb801a14b451f4011801a00440078a3e802328cc0068a3f016a11a4a768a450caa082405580110426032c10a813f0e2e405c255824f00820a0c309886d125e5202065c011041202ac32a94ed01960d5c1d58ec2802302d409f94ed148a195410480ab019e004451a86132902149451d9475126100463eb8717041246f400886132902260c4c38a31126224dc496892f0dee253440e846f10da1c8c06f865f0cba0a1436186bf266a247a067c655016a0ed4522874d019e12ac51c40cf8fae198406a85768197195410480ab1d6d02d60068a3f0a5e290a006c2090156003204ad59d005d003609f858508d2030c234800d0a4e0252006ca3b041211a404a800d11c6240cb11400d84121954006840d016a158c065843d037a033c2988a692c46241448488c901d61202067c20903fe14e42988a688197034c33d858508d207b205ac655255207fc3ed8239036e445c79696d9120a073405980b5223e1ea432f865d10da232406584850906173c067843d02ba1442006c65501b60824055820901c2159484c921307320032070c4690b0a03040618a2101c2288c3ae8fed144a04042178ece820311a42c2820901860f4423584971db22e1c075c7db103624cc06f8687223e183c65140e1841249d450c8981081a122c0ff87db047206dc88b96d91e5a241c48287a90cbe19740e680b3016a447c47288c9090a120c2e7843d019e1e641f583ff0a22287a06dc655041202ac2ab8ef081ab1bdc51840c7887208fc29a824729a900363ed81ff04725b64b3980ab222e241c4818905121e49fc3d487a50cc2197c32e8f2d112223b443688c90392073405980b5223e120c24283c5082a173c06580cf0a8611449bd88c51186031c42582b50ea2003435340cfa7ce4a4422840cb8416083c140400d8b9e10541e280cb10ba031c9da8281041e0d8c00680cf08a2230445689291142043454b8102819f150c06d893d0219032e462894508a204342a140c790d6217412c93b5050102a60c181bb0a9e13d424440a388d20302033c1752dc22e0c6f486711a99003e296800f0dd21f8403380e3014604fc154852509de031c83080a914aa0524118829281531b6c36f878b01aa0c541c481e10151031e00786ed019e019c06383a92686229424440c7819e4a2c1ef40a3801e1b6c37480c90556028c18a84ef0a4a13e403386df0dda0ea409f934301a6014c23588a5015319e469340a3801e019c37684fd09f21f840e280eb29f655ca007c00f0a5a032429285950fc21e3c3ad8c3723b25c2c3cb8067027e41e4051943525e212cc3cc80172d260d5c52540a391ea085c0658464801f1f8406784a5001e0074b90400f819e028c063879701c2019c05480cf0fc2003c2f283e907be0df411f8234818f090406340e180ce0c4422540c780ce033c3f08c370896003c09a83df0f0a0ff2054c4b5094a02a400b89cc8153129425a87e100ce0b4c292854117ca10143af8b8c81471f8488c8c370a0215cc5e7408781c22dfc0fc80a916ee021c0638a8a810f046c0548087004207e40708b7f16ee158c05180ab1de1021e0c1811b01522ddc3ed81f9010e2d7c2299225246a061c3de84d109c60f2c2508b6907d64a5448388e50a1605045214087830602a45bb81f90236021c2a784e316d25a54b8b8b44810f046c33080e116fe021c0fc40e181522ddc0fc811b01c20404545925924ca106c5af410181c2046c0548b770fb607e452180a71dc62d14251837716bd03860548b7703f2046c01080e1005e058c54585650201058e0de926481c302a401080a916ee07e408d86ed204257f4545838b0aca484a054c1f902360634598826316a605c4545854716fe1f8453a81711516063499f802f166207e41318b53015207dc07083b50a4a2da45218141023a068c41f883b10660fd405c8b5f09562d14039816282e306340b880670306080c1d581b882e3060c099878881c3046c131818d166205c454580670146) (ReplayFast.packedGroup 6 0xa64026800b048e001c0078207018202b48e181c101f61222056c00f2d2650341b9836d054607c4022851b0629026604c80a3801e04da04cc13f012a0134b49800b0496091c00383b1075e0dcc1b6825d0146026411b82cd007a539a051c13f052e091c0358003017a0f44a068137028a08b4452816b0f810256026800b0496091c09f8019000e405c6f48e89026e003c1d883af00fa2e0c2078d4d08aa0164337800281231224060400b809a092c123806b027e0064003800b007600f404883a507420254051901706da016ca6a84492959028e0d58136812b0134005803b007a02441d0802f074a5a4ca068247027e025497b807d23de04447444095874200bc1d28007202e0db40e1877304490246b49824b048e04fc02b80911d120a6497891c301ae12242c980c0812304fc003807f00fa405c24b82670b723594a6a877308d635ba03ec3eb23ea069465482af016a067a02bc13f000e070409b80c912d21224833850908cd002e02696930716092c123806b0032001c9c9805d1232015c02280990d7a0314978805b074e0e840e091c3245601f40d28ca9033e1984005407d817a0f44116405b805e46f405e83d11c0e16f469b4057a7260134123805700b60e841b683e480b70174a068019000e0b640e081130d66468401c4057a7260164026813f281a477c02e82470032001ca6a83470f860a841b681c10071013602d8057005e57f41c8809129f6018469c8fb3009a397a02dc09500af091c366805722120b6c13880c704061a0c0dc868f00c5015e16d824700ae016c5454061815e3aec13d90a080b703f42d7405787322a2a026c0d90ca602b2011c203075d00665a2852f000e2d1400c800902f2008c1248247009a378c7b48fe501521cf4aef404d968a0064004802306ba091c124813f050e582406783ab005e05e410c804d0d7a0bb402b8da528f22c2a02bc00700ae51e408580a91fdd0136123813f000e013402b829902c243dc054900a80af001c6f480a91049013625e8da50e721cc40c74023968a0064004813f050e05e40c880070046038c125805700fa0114045802f0742016c0308da91fea180484a8049009a0664844885302a2044a030c01903222d1400481790046038c125805700fa016c09f8287000e018425e900b099201240f5895f0285018600c8191168a00240bc802301c6092c02b807d00b618240308dc918ea013470e84ed1c5901862ed813f050e001c48f88532236018478c815f048647f2030c13d0092573c11485f128c22d0202dc07d000e378c7b48fa51e2201240af867c80af002402b813302f23e943128629000e5824ac88fb32dc605bc1d5947903ce1024166405781c600245a38179026600bcb04805700b63fe417c90ba80b700bca3c8e8905f2048a02bc8a70271008e5a28019000e09340118133168a0064003824d004605dc02b8019168a0024003824d00460e8416d813f02f2016c051927d29de2404a9885e72e4e216c4129003035a22a407d80611a363ffa051d40d05b637a414c91c3014600f407d80cc8147433444a93f880af00645a28009000e093401181791fca3c447d280071ed204fc14380570dce18aa02bcaa3123a248c88d88a9286e2a5c7e480fb1f81008e09f800902f2001c01796090046070c02b947900e9015e7d9906b05ee078a011c007048a56ac22695910d9900665a280190dbe2d1c011813c8033015c123824b01462d14b0d801900b610cc09f800702f202ec16d832103a2300c6f488250f0a0aeca98803d1f81006609f961b191e028c0038457187a00ec12284f128ce006410395ab0f0a0eec27d8b390d92179435d8488817700bc07e807d80fa3e9405d9094815304fc14385ef171d015e5a28007015209341ae813f00ae0a1c39280cf800e5804a36854d02f23ecc7fd96fd10be4ef2054c60901c609241798179019e317485a8a9101520e5a067c13d168e1f4c0bc8007075e0ec416d80a9152229f47f08e33200e43d402485db22d659ccb038b928153033c3464075a02e04da034c0cf0151008e0348a7c80172cdc03a400781d6008c00585330426081400380d52e0e35ba06ac023096a002e06a8205048237a4390823f0d7a08f401181010586107c87c82fb0016036c30280e11a99040611f8241047a07cc10981d504e20814011800f02020b6c1d887530a564422080c2710046003c003823f048208f40f9818903aa04bc01740d5847a035407584fd024503560758101047e001c24480d4820313e4075812281c312940284023804603ac10282411bd204d40918721047e3694083841f09d208f402290f9027e0a6c109810d0202001c00e8189260e1db434c86b90d963de2011c0eb020e043416d8241047e04d41028de902461c8406d8d4d1b4a107c2748dfd03aa03840a48f7908f603c41f18022829303ac083810d05b608f4120823f026a08146f481230e42036c6a690f9058628bc00540db82460f4406d413581c2001c27c8488821b041c08080eb01c2001c017813f043a08f41098231040a107c17082fb021a048c357845b0c9212242f1825e821b098423081c280f701ec75d410781c2001c0a540e181c2030c24f8007093a07b2081c4fd0bc9040613880eb852a04fa070c00701861e6409f407582b233a2034c1cf1681019e18c8069005d011618e8250800f)))) (q (q (ReplayFast.packedGroup 6 0xb6c019803f0c26039c039859505ce471416e403f801e567462e4033807a4ef488d8853276a02bc8a28e5e8043003c143802123862ccc068803d277a2194454803307a210542358940806700bc03080af09f213ec0c581268043002438b835f064600bc0078299052e001c12e803300420cc41a481df0372452401f403380121c5c1af8323005e003c3dd8335006600fe01e804700c202bc27c84fb1e4500f60038e771eb50086007835703ae165c6ca91770085007e2ea93bc8017007c005824700121c5c00386cd0b06010430981a52cfa08aa00fc00b2d26091c00391c304ce16e42df802100ce022c27c940d05b253549ca801e8043001c27d8457003f12249ba80c880175a4c005801f007a470c13385bf048e002438b940d018e0b640108045123230f2010c4f908d61224010403d803e002cb4992f1048e01ac14c80090e2e0e841b683a5005e1a2c063844d01ae070c02d8178803f002cb498203281a007c0c082d4803f002ca0682032d264bc414c91c3003e0a8c3c4401f801e0eac16d8191035e164c2c2824700d6002400380d703820324116846909f213b404d801f007e307c60e951f1dda1c84774401f80d6007c25e8e5504f63f8c7ee83db1fa9007e0038721032a09ec7b38fc71fa23f7c1e98fd88017091c14c800b005e0ec4a3980fd0752003c2bc825d062a1ba41e4400bad26091c14b80090e2e001c00587b3003e449413383a306da503434583430b2e14943e0401f8532191c12e83af001e024401e808080175a4c978829901ae002c323825d0f32028c1d7400b80165a4c9788299052e002438b9125060e0c3c29a940d0b2a1f02005d693048e16cc133836d29ce1bbc27d804480130024297800a8033392479f827b1e090056a6386d929950026004824b00b2092400586290c4a038c09f80191b4a1cfc3998299002a076c0c790cb01063c941d740098032002c003800906ba1164126940d2d2601e400f805d07da0db460182670b7216fc16c94d50e1234646b2845500ad007e09f8297000e002c1ae824d08b2006412284df085a007c1d7405d801645fc004c13f0032002c003805d00c60934b49807905324bc4004869b0089002600c800b28f20024a39406380c604fa02ec0590032002c003844d1b4a09343a08735085a0d6c29484b280b304fc003806b00ba0164126806380c6002c00c813f0532021c8658718810f002c00c813f053205843ee84cc80b3002c124843300ba04fc00c800b07560ee4043829900b10176035800b000e0d74126805d010f065c09b405d80160d74003806b049a04fc14c819b0c4a18a402e801906da199c041c0830c8a0b3c681405d800e01ac005835d03360934022805d077213ec8e1809080bb002c1ae800700d604fc14c866704990166333800a8077049432981dc8073001c12640198016021c13882472d26521c01c803b003214bc060403980ce022c30a869a8033021cb4980070016091c00c863d0072008c27e8066807309c4a4381190d921a6c045810905a60a8a00cc087048e002c0039693272618f402e80590d06002c0038271010e091c09f82990496519c14b80390d9a580400c808b0bca008c08a86c9091207c48e185ff23aa05142ca92210f9e0b24017877d069a3cd438d8a3d0ab2291201cc4f90071021e00596010032001c138854d010e023c126835d005e0e6c04681dc811f00640058271010e130c1388007027e09341ae835b0e7a1d0439a802f024e148c1768e9b04f6410a043c0e304921cfc09f802305320f9c0a6407b832601ec13e8fc080f304fc031c00700e9015683096c0807313ec04540238636018c017400b8032023c011800b0a99008e0118019013200e2011c09300460e2c005813f050e0064003848b0cf6034c80b937509420db40438503266e015405d84a5090e114c05e83a107462ac403c8e05049203b205ec38f237a36a205dc0c1001e089202ac0071c4a379c02a85f32e89021e09f8023010e001c80b867b01a6128445285348127023c00c40238032008c047c1f900e6290a032c13f06220b441c7404d81fe38da011c04d07d6006401183d100ca149420b88bb1212046c0fc962316ed019600584ed0a6a003c27c84fb0056112487c8093060a37e40328de31b4236f40138dd080cb23c413d83331b3d008e09f80bb052e0134124800b003202f429a800f0046077c0eb8065296e023c18983570ea9023e01783b1075647bca3c8d3504b6072a011c535001e04fc05d82970532013401192f1011e1ecc2fe80c50f4e1122062c31106ae1edc16540bd827e02ec14b8299009a144c28c85170a4a02f418a872d0a02365426f9472817b04fc14c80070d161cb42874023801e096c0118914811f003c0d48595011d02ee09f80b5a0c202b600390170133149409b404d827e002c003824d07aa005c2fc81d90c1200640268e89052e4494a5b81f10b2a025611d8136802f001ca6a90611496005ca1d857c809b0fac0d282af148601cc0fd92cd033e125c5b98d6f094a49c4677400b827e0a1c0038247009a002cb49809505320a5c04c80ad07620ebc16d836d04ba02d405d805d01f630f434284a50466089475b8e831d4a39b44308e5281771294250808708c902d60268095001602b41d78373027e0a5cb4982070d1607c428d88de815b026409f8095052e) (q (ReplayFast.packedGroup 6 0xc8408a80090e2e06cc9ed82af0a6a33bc012807302d657f4aae83f719ce032a010c00b000609c414c824901c6002438b81b3000e00ac010967d009e005a010c00b0492038c001832109f60084138402b801609240718003064213ec13882990046002438b85f7002e00761608020802f003c01181a910f9000e004871700160f541248007002e1b547448027003a178426081550e220b1415085f703ce5474007906700050076005824b003a004a013c00b0496004c27d801d816a5b8200bc0090e2e002c1ea9125052e005c00e842b09be0d5200ec0090e2e002c1ea9125052e005c27d830b01c606cc1258249003a00841ba8027288210a43458030804f0a6414b85950b2607c40c783fb113a1c52010c00b23860c24116401daae24b74278812f001e5b34a13401780121c5c00583d5224a0a6414b80e30366092c124804529725114133801d05b2005c250822d045e003c2ca8bc08017008401c800b00560134013402b807e00ba013c051000e008401c800b008e004c00480430c2600ac02a8489288a01046d68e1d1c3e371470d8df523d2009a02ac007008e004c00486130182032400780e700aa104c039810f020a55dc68340559c3a387c70d82e90eee02da028c013008600ac01c800b082a0ba402980390016004c021841500560ba40038021008e0b6c24494451a725772026c3111f29010e0158007004200e4005803f005e011c7df8043060a0c44a34810b104e03dc7668d3920d23ee2023c313033500fe16d803f05b600ac01c800b05320a5c010801300121c5c003800f0b261654a3c90cb07620eac1a786f9182a3a2c29084fd02f6017c1b582e3152a380201fc0390042002438b803f28f2010c1c78534807f00e4005802100560b6c0238f94805700e4005802100260024021834b00560c14a3c800f06f600fc309828b098a013201fc15701ce04940b4811680570024010804309f200e40058013050e001c02a860d007e00bc028802b09f6347c87c91dd1caa4c0417580f71f1639bc7b583c50112012465d4051804200e4005804300aa00fc017801300121844306861309f20f4414380070d8a1b0427d817d214a20d48ee827b00a24c042348f8b078a18d432c83f3124a122c4278137001e03a201fc0130012184c27c82db0622039c02b803f0055015e27690f90026002430980e70c221834143805700b2084402d8dbd1e223c3471e8f0b00e611f44888105090e3c2202dc90110a6216488d89292ba6016c13d87771c9d016e00394231b9101667958eff04f6390a02bc0130012184c308805700b2016c82b827b1d3d016e203951f1d42029c09240599cb63e4c7c6876f1f1d015e00980090c26039c07b805911062204415885902524ecc02b886680b31a7c00980090c26039c30887170ec60d848e1805903220ebc3b6800f0da214d449e89450a06235c42e936f00ae4ecc6ee405981ee0844308860d0eea015c6f18ddd1bbe24446ed40578c2600fa02ac021008613e41a5803900160134085804b00aa0b6c18890f9104e03dc276805714c61d8c1b08059032206548ed82ef0eea503a02cc0090dee01dc1d7800f232a131202bc0f711062204415885902524ecc8344055805e13ec684404ba09e3f9a021c043007300240038039009609346f48e8909f20392025c013048e02b402a4039802600e412394be8073001c80b8013007237a46a6840f170627ec09b40399d12004c65f8007202e002438b8137001e01f2010c02104e100c614b8373031e146c0f840138026002438b814f050e04dc2ca800f168e05e40188009027a1f5c04b899d1676047c05c866123124cb45d8925d126224dc1a2809f014a20cc472894d103a450451a804b0072015c0a09339108207940b24057814a027c00395090e1a33f409d809d02c900e6003900927765422018c009027a1f5c00386090492025c59d8661078e04dc4988937001e2534469817927c6312c7fa93bb0c3d004e0048717029e00c4004824901c6182409e8097023e11145a0800f094a05e45a38ff900262ce47d2838b20ee16849e54031800e405c0048717029e04f4010838b012e047c0188585088a542c0608057120605e4448805914fa0ae459f840b29ba1d92018c007202e002438b814f168200c400781790072424a02bc60900121c5c0a7800700ae04dc80b802100620e2c127813d00121c5c04b811f2c4652944838903120a1ea44a6889110da4484141834500b22d1c7bd924307422cfc8e1832e80b3093c1d383a504a64994249802e80af001c02180748073001c3048043202d00c601c8b4100420c44189830506ae002c0078031075e080c00480210e2e1494490859317cd00c600783a106c205e41a28e6d1df23a946dc80311ca500e6010800b05320a5c00380391682003c1d594790762432c12d837304061cdc0f8833724aa0e32023c29900121c5c1af85350e2601941c783150cda1402021c00b00710106073803f80e60492012c1570e2e33bc0d282af00fe4a5430991d1195100862c1800b0a9a0a5c01c8299050e002438b8007004214d4060803f0d1600941af86a900de01a4103402585b60d5c0128032807f002c01c854d0b06008406080090e2e14d4003879709f21b6c374848901424752012c0090e2e0094004861301ce01ccace82e680430a1c004800f0042) (ReplayFast.packedGroup 6 0x56002800704f600542178e78802b04fc002827b0bae006414c8015000e10e41268287081a10bc6d6817528d24ef4054911b0e2e214c10d81a905b60eac1af90cb28f2097418781030f5500662178d4c802b005c00280af04f610bc75d4005802e04fc143800700320074002946d003e3d6a002c01d0032575c0038439049a005c09f8287081a0054024801f004a0a6400290cb0e6e39ac1919661095d00161898311060a3f9c78780051f21009609f82870032103400b80070872093400e8015003e37a200ac0071cae209400a8c1b03222284455919d105a00941898311060a3dac77d88f31ead009609f8299052e09d40038ca506960eac865947906c2096c39b8f570646009477d808501ee3dac15f86a509de3d8a012c4df02620a3a00ec0192bae001c00b813f050e103413d826f003a009400f8e71004e0b6ca3c8e73006a0bb427e8e84804f04fc143801f04f600b4003821b24be109473d4025a79600866f482db28f2042c17582ed104e13f4025401da8da007c01e401b915202fa00cc01904f604fc1438007087236dc6d184251b5e00dc32a81a08033001c21c813f050e10346e68da118362284212911b0061005e21b8017071604fc1438007087210342a68c1d160615fc9de8865115210bc05f807a802f09dc003827d1ed210e41c5854d027e0a1c21784371f8245142bf400b800606f4007801d027d000e001813e8013006400480170036002c09f8003081a0a1c00380530156195474184252afa3b62005c13f0006002c05384a31501006e09f8003003606f400ed6652e2e030a00dc01d00320024b1189091266206c48288c910da241c4a687db06f604fc0018439081a001c00d83bd01be02c40e6911f268e008402981a724021a1c3d4865b0cbe1824150824f05060a041c582fd24fa0934017912106ae110463a9019163d008600d800b827e000c25180090fb6006400e83bd039a4d1cb1189091036037c00b813f000626bc293800a8037005c00e80190012588c4848933120e25341bd813f0006027c05580a500a6128c5af8b61088a03cc674860f0c1601b43ed87a90cba448429384a316ae26ac4d78a1d28ca2f6a00bc0190012588c484881b027e000c40390ad087a5c5c0294009803204fc0018439000e046c3ec80090696051c11594d52a1603744848bdb1036134400d80170255006e09f8003000e0ddc85680a700a604841ee959d008e5b32004c13f0006149c08d87d901ea03bc00c837b01ba050400480530156542c079934717b649a41bb83bd120e01c403680f9016623943f784d525e500261bd813f00060f749a481150011006609281fd00320dec09f8003000e087c298801b06960abc158807f02ce077416e82650ca61d34b6883ad04aa128c029401b827e000c29881f900360804135826d081a111a00dc13f0a4e000a00cc37b027e000c206826d04d614c429381f90402050437a92b3088e0fac1a987db20622424499813f000614c4157834b039e07740fc8439000e00bc618937504aa5c741e34011822e07f41a5800115ee005409f8003002214c42938019005e0d5c09f8287136a26e45ad8b7716ca2c6405c86612932055c1db8979025a49741f783f10452206440a864f0c961ffc44481851099006608e8b5b16ca02e40a09025025900461a5800115ee005409f8003000e405cb3291c30a62149c5bb8b6502ae0504008802f003607d441893d7105e05b40b986bd201a238c3cb8b6d26721344b6a4011827e000c25180530caa004476183a316f1000600a8a3f027e000c073800109461f6c10483771471005e80b84371f29005600a8017014e009c54380170156029c53f80a5013e0074159813f00060f742988527024226244c68a8b150603cc22290c50c164d245ed806d0c1e03e425494650782192c7e04017827e000c2178021027e000c21c840d050e10940128027043e0ce400c8017033a04740f4829f213a00bc2448d150075006636e8007027e000c21c824d081a0a1c19c8017003200a416d863b09e214c40154029805e0c440198582803304fc001840d050e001c00c8c85089e4f42012c13f000610e4003824d004a009c014821e806350dc6ec4029887236942a68029022a0c4431d848d09e2134c015c76523c2074a014c22304f626c2013c13f0a5a000a012c13f000610e4174402389fa402a010c13f086e000a00ec13f0006001c1a595b8802f001c4128da5190a353200ac209014e286a009c00705c900265ed80092189002e036815b00522d7c5ad8b57135611142368bdb0a7250c40598f3680131344b774003801609240718003005e00247448123004e0bec20f4009800600bc00580e300121c5c1ea81b3049609240098007002e00742bc849b065213ec00a84110042003c8ec809506864424110910a8043002c001802f01c60924004871703660f5414b8017003a44942bc84fb000e0a640108e8b076206a426f81b1031e495417a40218756470c1ef800f03d9007614c800706da0b5c1334017805e1b3409383530d8a1e5c52240038016038c004871707aa06cc1248013000609c40118299003a17e401080250232005c3d982ca804b001c16094d5245a099a010c42b0492092c2a686cd000e06d4012401d801609240718003064213ec138802304961534366801300420074012c24901c6))) (q (ReplayFast.packedGroup 3 0x6c25e8c751b920c441688b0b005d006e18984fd005e51e4a5440158dba04fc1438019277a0054432801b1d9d00660038fff104a006478c8c7520160c4c01794792865006609f8007104a0a1c188802905a23fbc1768022802b1b7409f8287277a02a48a2911b0e2e35344298299043606a416d83ab06be432ca3c825d061e040c70a4013a8da15340098ec2800b005400286dd09f2577a002c005002a0064106813f050e10e4206842f1bae05d4a348e6100924ef44a48b910bde219488d91230c96027c45988091152230c48e842504ae0f0ca8488510fde140c34c80f109ae3eec25c817f09d50066003842f1eb9) (q (ReplayFast.packedGroup 2 0x41c5800f001259dc0064001801e002c000800b001e00240088a86800b10dc09f8287000e10e400280131cda3f947b48de3228a10bc7e04013885e001421c94cf000e093400b813f050e103436e80130036006400a90cd1dea00849fc80ab2b9d006e21c813f050e005c0028013000e09342068e1d1b4a) (ReplayFast.packedGroup 0 0x180072b7214c4002800b00020e2c0048a1b07320032004c0050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36793 : (runProg 6 (evenMask 217) (s36793,get4 s36793 0) p36793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 17] [30] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h70 h76 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R Z7366 u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4873,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,Z5972,Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6819,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3559,(R Z7663 u110 110),(R Z189 u76 76)⟩,⟨(R (R u22 Z1099 22) u24 24),(R (R Z5140 u32 32) u96 96),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z1947 u40 40),Z6124,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2860,(R Z6929 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),Z3756,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1307,Z5563,Z1307,Z1307⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6288 u118 118),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3037 63),(R Z7041 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4049 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,Z5756,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6668 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,(R Z7201 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3410,Z7450,(R u65 Z31 65)⟩,⟨Z935,(R Z4916 u76 76),Z935,Z935⟩,⟨Z1847,(R Z6030 u70 70),Z1847,Z1847⟩,⟨Z2678,Z6848,Z2678,Z2678⟩⟩,⟨⟨(R u22 Z255 22),Z3632,(R Z7695 u118 118),(R u22 Z255 22)⟩,⟨Z1181,Z5166,Z1181,Z1181⟩,⟨Z2029,Z6166,Z2029,Z2029⟩,⟨(R u49 Z2929 49),(R (R Z6967 u70 70) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z480,Z3797,Z480,Z480⟩,⟨(R Z1340 u82 82),Z5623,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,⟨Z3086,Z7095,Z3086,Z3086⟩⟩,⟨⟨Z691,(R (R Z4515 u32 32) u96 96),Z691,Z691⟩,⟨Z1532,Z5790,Z1532,Z1532⟩,⟨(R u49 Z2514 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),(R (R Z7234 u82 82) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3455,(R Z7584 u110 110),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1874,(R Z6060 u70 70),Z1874,Z1874⟩,⟨(R u113 Z2739 113),(R Z6886 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3666,Z7740,(R u15 Z318 15)⟩,⟨Z1262,Z5428,Z1262,Z1262⟩,⟨(R u104 Z2074 104),(R Z6198 u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2969,(R Z6989 u70 70),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z519 15),Z3847,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1388,(R (R Z5713 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2314,Z6530,Z2314,Z2314⟩,⟨(R u108 Z3116 108),Z7136,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4546 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5828,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6736,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,(R Z7632 u118 118),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R Z5051 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1919,(R Z6090 u70 70),Z1919,Z1919⟩,⟨(R u63 Z2814 63),(R (R Z6907 u70 70) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3706,(R Z7806 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1291,(R (R Z5533 u32 32) u96 96),Z1291,Z1291⟩,⟨(R Z2108 u42 42),(R (R Z6228 u82 82) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3004,(R Z7013 u70 70),Z3004,Z3004⟩⟩,⟨⟨Z582,Z3877,Z582,Z582⟩,⟨Z1447,(R (R Z5731 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2358,(R Z6594 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z7180 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4816,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1755 106),(R Z5886 u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2570 113),(R Z6761 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7395 u118 118),(R u1 Z12 1)⟩,⟨Z811,Z4891,Z811,Z811⟩,⟨Z1815,Z5990,Z1815,Z1815⟩,⟨Z2647,(R Z6827 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3575,(R Z7676 u118 118),(R u1 Z201 1)⟩,⟨Z1142,(R (R Z5145 u32 32) u96 96),Z1142,Z1142⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z6135,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6934 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1318,Z5580,Z1318,Z1318⟩,⟨(R Z2210 u44 44),Z6316,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7045 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4145 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,Z5760,Z1499,Z1499⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6695 u110 110) u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3203,(R Z7218 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R Z7477 u118 118),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1851 104),(R (R Z6034 u70 70) u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u84 Z2688 84),(R Z6861 u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z262,Z3639,(R Z7703 u118 118),Z262⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5180,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2060 104),(R Z6172 u82 82),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u113 Z2940 113),(R Z6971 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3820,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1355,(R (R Z5655 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6460,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3095 u44 44),Z7104,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z695,(R (R Z4520 u32 32) u96 96),Z695,Z695⟩,⟨(R (R Z1547 u86 86) u96 96),Z5807,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6719 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R Z7238 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R Z7593 u110 110),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5024 u76 76),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1892,(R Z6066 u70 70),Z1892,Z1892⟩,⟨(R Z2750 u118 118),(R Z6891 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3672,(R (R Z7764 u110 110) u118 118),(R u79 Z335 79)⟩,⟨Z1268,(R (R Z5455 u32 32) u96 96),Z1268,Z1268⟩,⟨(R u104 Z2079 104),(R Z6204 u82 82),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R Z2986 u42 42),(R Z6993 u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z3858,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,(R (R Z5717 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2339,(R Z6556 u110 110),Z2339,Z2339⟩,⟨(R u63 Z3126 63),(R Z7161 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4601,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5856,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R Z6746 u118 118),Z2541,Z2541⟩,⟨(R u127 Z3260 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z139,Z3517,Z7640,Z139⟩,⟨Z1075,(R Z5056 u76 76),Z1075,Z1075⟩,⟨Z1924,(R (R Z6096 u70 70) u118 118),Z1924,Z1924⟩,⟨(R u63 Z2826 63),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3722,(R Z7817 u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,(R (R Z5538 u32 32) u96 96),Z1295,Z1295⟩,⟨(R u106 Z2116 106),Z6236,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3008 106),(R Z7024 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z590 u44 44),Z3881,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,(R (R Z5741 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2368,Z6608,Z2368,Z2368⟩,⟨(R u127 Z3166 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4850 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1761,Z5914,Z1761,Z1761⟩,⟨(R u49 Z2595 49),Z6782,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R Z3316 u96 96),(R (R Z7292 u82 82) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,Z7422,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4900,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨Z2661,Z6833,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z213 1),Z3589,(R Z7684 u110 110),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z5152,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1999 u40 40),Z6148,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6942 u70 70) u110 110),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3765,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1326,(R (R Z5598 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2215,Z6348,Z2215,Z2215⟩,⟨(R u127 Z3062 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,Z4174,Z671,Z671⟩,⟨Z1507,Z5775,Z1507,Z1507⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6702 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3225 u118 118),(R Z7224 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R Z7488 u118 118),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1856 104),(R Z6040 u70 70),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2700,(R Z6878 u110 110),Z2700,Z2700⟩⟩,⟨⟨Z300,Z3647,(R Z7721 u118 118),Z300⟩,⟨Z1239,Z5185,Z1239,Z1239⟩,⟨(R u104 Z2064 104),(R Z6184 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),(R Z6976 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3828,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1369,(R (R Z5661 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6488 u118 118),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3101,(R Z7114 u110 110),Z3101,Z3101⟩⟩,⟨⟨Z709,(R (R Z4530 u32 32) u96 96),Z709,Z709⟩,⟨(R (R Z1552 u86 86) u96 96),Z5813,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),(R Z6723 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R Z7245 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,Z7602,(R u1 Z102 1)⟩,⟨(R u22 Z1025 22),(R Z5030 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1897,(R Z6078 u70 70),Z1897,Z1897⟩,⟨Z2767,(R Z6898 u70 70),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3684,(R Z7768 u118 118),(R u79 Z344 79)⟩,⟨Z1282,(R (R Z5461 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2083,(R (R Z6218 u82 82) u110 110),Z2083,Z2083⟩,⟨(R Z2990 u42 42),(R Z7000 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),Z3862,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R (R Z5722 u32 32) u96 96),Z1404,Z1404⟩,⟨(R Z2344 u110 110),(R Z6564 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3137 63),Z7171,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4733 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,Z5867,Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R Z6751 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3265 63),(R Z7269 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z152,Z3534,Z7644,Z152⟩,⟨(R u22 Z1084 22),Z5106,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1932,(R Z6102 u82 82),Z1932,Z1932⟩,⟨(R u127 Z2840 127),(R Z6917 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3737,(R Z7842 u118 118),Z406⟩,⟨Z1299,Z5542,Z1299,Z1299⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6260,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3013,(R (R (R Z7032 u70 70) u110 110) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z621 15),Z3885,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R (R Z5745 u32 32) u96 96),Z1480,Z1480⟩,⟨(R Z2374 u42 42),(R Z6622 u118 118),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3183,(R Z7191 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4855 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,Z5931,Z1783,Z1783⟩,⟨(R u49 Z2607 49),(R Z6791 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3320,Z7331,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,Z7433,(R u65 Z25 65)⟩,⟨(R u22 Z882 22),(R Z4906 u76 76),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6019,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2670 u20 20),Z6840,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3595,Z7689,(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),Z5160,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2006 104),Z6159,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,(R Z6959 u70 70),Z2912,Z2912⟩⟩,⟨⟨Z462,Z3773,Z462,Z462⟩,⟨(R Z1335 u82 82),(R (R Z5604 u32 32) u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 Z2224 108),Z6428,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3073,(R Z7066 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z686,(R (R Z4426 u32 32) u96 96),Z686,Z686⟩,⟨(R u22 Z1517 22),Z5784,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2509 49),(R Z6710 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7228 u82 82),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3445,(R Z7574 u110 110),(R u1 Z45 1)⟩,⟨Z962,(R (R (R Z5004 u32 32) u76 76) u96 96),Z962,Z962⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6050 u70 70),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u49 Z2712 49),Z6882,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3654,(R Z7730 u118 118),(R u15 Z309 15)⟩,⟨Z1257,Z5190,Z1257,Z1257⟩,⟨(R u104 Z2069 104),(R Z6192 u82 82),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u113 Z2958 113),(R Z6981 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z3832,Z512,Z512⟩,⟨Z1381,(R (R Z5708 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2300,Z6512,Z2300,Z2300⟩,⟨Z3110,(R Z7126 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z4539 u32 32) u96 96),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5823,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R Z7249 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R (R Z7628 u110 110) u118 118),(R u65 Z116 65)⟩,⟨Z1049,(R Z5047 u76 76),Z1049,Z1049⟩,⟨Z1905,(R (R Z6086 u70 70) u110 110),Z1905,Z1905⟩,⟨Z2774,(R (R Z6902 u70 70) u82 82),Z2774,Z2774⟩⟩,⟨⟨Z354,Z3699,(R (R Z7792 u110 110) u118 118),Z354⟩,⟨Z1287,(R (R Z5510 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2102,(R Z6224 u82 82),Z2102,Z2102⟩,⟨Z2995,(R (R Z7007 u70 70) u118 118),Z2995,Z2995⟩⟩,⟨⟨Z573,Z3868,Z573,Z573⟩,⟨Z1424,(R (R Z5727 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2351,Z6580,Z2351,Z2351⟩,⟨(R u127 Z3151 127),(R Z7176 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4758,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u42 42),Z5872,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2549 49),(R Z6755 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R Z7280 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3542,Z7651,(R Z165 u20 20)⟩,⟨(R u22 Z1094 22),(R (R Z5116 u32 32) u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1942,Z6108,Z1942,Z1942⟩,⟨(R u127 Z2850 127),(R Z6922 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3745,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1303,Z5554,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6280 u110 110),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3030 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4006 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R (R Z5749 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6659 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R Z7196 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z762 15),Z4859,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1788,Z5960,Z1788,Z1788⟩,⟨(R u113 Z2623 113),Z6812,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,(R Z7349 u110 110),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7368 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4874,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1812,Z5980,Z1812,Z1812⟩,⟨(R u113 Z2635 113),Z6820,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3560,(R Z7665 u118 118),Z194⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5142 u32 32) u96 96),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z1948 u40 40),Z6126,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2870,(R (R Z6930 u70 70) u118 118),Z2870,Z2870⟩⟩,⟨⟨Z429,Z3758,Z429,Z429⟩,⟨Z1308,Z5573,Z1308,Z1308⟩,⟨Z2189,Z6292,Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z7042 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,Z5757,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,(R Z7215 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R Z7451 u118 118),(R u65 Z34 65)⟩,⟨Z937,(R Z4917 u76 76),Z937,Z937⟩,⟨Z1848,(R Z6031 u70 70),Z1848,Z1848⟩,⟨Z2681,(R Z6852 u110 110),Z2681,Z2681⟩⟩,⟨⟨Z256,Z3633,Z7696,Z256⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5171,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2057 104),Z6168,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u49 Z2930 49),(R Z6968 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3799,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1341,Z5643,Z1341,Z1341⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨(R Z3092 u44 44),Z7096,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z692,(R (R Z4517 u32 32) u96 96),Z692,Z692⟩,⟨Z1533,Z5802,Z1533,Z1533⟩,⟨(R u49 Z2515 49),(R Z6715 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),(R Z7235 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z88,Z3456,(R Z7586 u118 118),Z88⟩,⟨(R u84 Z1004 84),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,(R Z6062 u70 70),Z1879,Z1879⟩,⟨(R u113 Z2743 113),(R Z6888 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3668,(R Z7744 u110 110),(R u15 Z320 15)⟩,⟨Z1264,(R (R Z5432 u32 32) u96 96),Z1264,Z1264⟩,⟨(R u104 Z2075 104),(R Z6200 u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2976,(R (R Z6990 u70 70) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z524 15),Z3848,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1389,(R (R Z5714 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2318,Z6536,Z2318,Z2318⟩,⟨(R u108 Z3117 108),Z7144,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4550 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5831,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6737,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),(R Z7256 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,Z7633,(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z5052 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1920,(R Z6092 u70 70),Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R (R Z6908 u70 70) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3716,(R Z7812 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨Z1292,(R (R Z5534 u32 32) u96 96),Z1292,Z1292⟩,⟨(R u106 Z2110 106),(R Z6230 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),(R (R Z7014 u70 70) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z587 u44 44),Z3878,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1452,(R (R Z5738 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2362,(R Z6595 u118 118),Z2362,Z2362⟩,⟨(R u127 Z3163 127),(R Z7182 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4827 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1756 106),Z5890,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2575 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),(R (R Z7289 u82 82) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R Z7397 u118 118),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4893,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,Z5992,Z1817,Z1817⟩,⟨Z2652,Z6828,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z206 1),Z3577,Z7677,(R u1 Z206 1)⟩,⟨Z1148,(R (R Z5146 u32 32) u96 96),Z1148,Z1148⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6935 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1320,Z5583,Z1320,Z1320⟩,⟨(R Z2211 u44 44),(R Z6334 u110 110),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3056 127),(R Z7047 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4146 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,Z5762,Z1500,Z1500⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6696 u110 110) u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3210,(R Z7219 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,(R (R Z7484 u110 110) u118 118),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4968 u32 32) u76 76) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1852 108),(R (R Z6035 u70 70) u82 82),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u84 Z2691 84),(R Z6870 u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u22 Z263 22),Z3641,(R Z7708 u110 110),(R u22 Z263 22)⟩,⟨Z1235,Z5182,Z1235,Z1235⟩,⟨(R u104 Z2061 104),(R Z6174 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2943 113),(R Z6972 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3823,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1362,(R (R Z5658 u32 32) u96 96),Z1362,Z1362⟩,⟨(R u108 Z2274 108),Z6464,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3096 u44 44),(R Z7105 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z696,(R (R Z4521 u32 32) u96 96),Z696,Z696⟩,⟨(R (R Z1548 u86 86) u96 96),Z5810,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2520 49),(R Z6720 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3242 63),(R Z7240 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,Z7594,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5025 u76 76),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1893,(R Z6068 u70 70),Z1893,Z1893⟩,⟨(R u22 Z2757 22),(R Z6893 u70 70),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3677,(R Z7765 u110 110),(R u79 Z340 79)⟩,⟨Z1273,(R (R Z5456 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u104 Z2080 104),(R Z6210 u82 82),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2987,(R (R Z6997 u70 70) u110 110),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),Z3859,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,(R (R Z5719 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨(R u63 Z3127 63),(R (R Z7168 u110 110) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4610,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5863,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z6747,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),(R Z7264 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z141,Z3525,(R Z7641 u118 118),Z141⟩,⟨(R u22 Z1081 22),(R (R Z5091 u32 32) u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1929,(R Z6098 u70 70),Z1929,Z1929⟩,⟨Z2829,(R (R Z6914 u70 70) u82 82),Z2829,Z2829⟩⟩,⟨⟨(R u104 Z397 104),Z3724,(R Z7837 u110 110),(R u104 Z397 104)⟩,⟨Z1296,(R (R Z5539 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2135,Z6244,Z2135,Z2135⟩,⟨Z3009,(R (R Z7025 u70 70) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z591 u44 44),Z3882,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1471,(R (R Z5742 u32 32) u96 96),Z1471,Z1471⟩,⟨(R Z2369 u42 42),(R Z6614 u110 110),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3175,(R Z7187 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4851 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z5918,Z1765,Z1765⟩,⟨(R u49 Z2596 49),Z6783,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,Z7296,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z7423,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4901,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,Z6007,Z1828,Z1828⟩,⟨Z2664,(R Z6835 u110 110),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R Z7685 u118 118),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),Z5153,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2001 u40 40),(R Z6154 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2902 104),(R Z6943 u70 70),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3767,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1327,(R (R Z5599 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u108 Z2217 108),Z6404,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3063 127),(R Z7052 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,(R (R Z4326 u32 32) u96 96),Z676,Z676⟩,⟨(R u22 Z1508 22),Z5779,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6703 u118 118),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R Z3226 u110 110),(R (R Z7225 u82 82) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,Z7567,(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z1857 104),(R Z6042 u70 70),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2701 49),(R (R Z6879 u110 110) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3649,(R Z7727 u110 110),(R u15 Z302 15)⟩,⟨Z1245,Z5186,Z1245,Z1245⟩,⟨(R u104 Z2065 104),(R Z6186 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),(R (R Z6978 u70 70) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3829,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1370,(R (R Z5662 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u108 Z2285 108),Z6490,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u108 Z3105 108),(R Z7116 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4534 u32 32) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1553,Z5814,Z1553,Z1553⟩,⟨(R u113 Z2526 113),(R Z6725 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,Z7604,(R u1 Z103 1)⟩,⟨(R u22 Z1026 22),(R Z5031 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1899,(R Z6079 u70 70),Z1899,Z1899⟩,⟨(R u22 Z2768 22),(R (R Z6899 u70 70) u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R Z7774 u118 118),(R u79 Z346 79)⟩,⟨Z1283,(R (R Z5462 u32 32) u96 96),Z1283,Z1283⟩,⟨Z2095,(R (R Z6219 u82 82) u110 110),Z2095,Z2095⟩,⟨(R Z2991 u42 42),(R Z7003 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z562 u76 76),Z3863,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1410,(R (R Z5723 u32 32) u96 96),Z1410,Z1410⟩,⟨(R Z2345 u110 110),Z6568,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3138 63),(R Z7172 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1733 u42 42),Z5868,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2546 49),(R Z6752 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z159,Z3536,(R Z7648 u110 110),Z159⟩,⟨(R u22 Z1085 22),Z5111,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1933,(R Z6103 u82 82),Z1933,Z1933⟩,⟨(R u127 Z2846 127),(R Z6919 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3739,(R (R Z7849 u110 110) u118 118),(R u1 Z408 1)⟩,⟨Z1300,Z5546,Z1300,Z1300⟩,⟨(R u106 Z2170 106),Z6264,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,(R (R Z7033 u70 70) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),Z3886,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R (R Z5746 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2401,(R Z6624 u118 118),Z2401,Z2401⟩,⟨Z3188,(R Z7192 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z758,(R (R Z4856 u32 32) u96 96),Z758,Z758⟩,⟨Z1785,(R Z5954 u70 70),Z1785,Z1785⟩,⟨(R u49 Z2610 49),Z6806,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,Z7333,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,Z7434,(R u65 Z26 65)⟩,⟨(R Z888 u20 20),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6022 u118 118),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2671 u20 20),(R Z6844 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3596,Z7691,(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),Z5161,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2007 104),(R Z6162 u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2917 49),(R Z6960 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z470,Z3774,Z470,Z470⟩,⟨(R Z1336 u82 82),(R (R Z5605 u32 32) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2225 108),(R Z6434 u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3075,Z7069,Z3075,Z3075⟩⟩,⟨⟨Z688,(R (R Z4470 u32 32) u96 96),Z688,Z688⟩,⟨(R u22 Z1518 22),Z5785,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2510 49),(R Z6711 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),(R Z7229 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R Z7576 u118 118),(R u65 Z63 65)⟩,⟨Z969,(R (R (R Z5006 u32 32) u76 76) u96 96),Z969,Z969⟩,⟨(R u108 Z1864 108),(R Z6054 u70 70),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2717 49),(R Z6883 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3656,(R Z7732 u118 118),(R u15 Z314 15)⟩,⟨Z1259,Z5191,Z1259,Z1259⟩,⟨(R u104 Z2070 104),(R Z6194 u82 82),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2961,(R Z6982 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z513 15),Z3837,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1382,(R (R Z5709 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2302,Z6522,Z2302,Z2302⟩,⟨(R u108 Z3111 108),Z7127,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z4541 u32 32) u96 96),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5824,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6730 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z7251 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R Z7629 u110 110),(R u65 Z117 65)⟩,⟨Z1063,(R Z5048 u76 76),Z1063,Z1063⟩,⟨Z1906,(R (R Z6087 u70 70) u110 110),Z1906,Z1906⟩,⟨Z2806,(R (R Z6904 u70 70) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z364,Z3701,(R Z7794 u118 118),Z364⟩,⟨Z1288,Z5517,Z1288,Z1288⟩,⟨(R Z2104 u42 42),(R (R Z6225 u82 82) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),(R Z7008 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z576,Z3873,Z576,Z576⟩,⟨(R u84 Z1429 84),(R (R Z5728 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2352,(R Z6587 u110 110),Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R Z7177 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4766,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1737 u42 42),Z5874,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2550 49),(R Z6756 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3272 63),(R (R Z7281 u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3543,(R Z7656 u110 110),(R Z166 u20 20)⟩,⟨(R u22 Z1095 22),(R (R Z5127 u32 32) u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1943,Z6110,Z1943,Z1943⟩,⟨(R u127 Z2852 127),(R Z6923 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3746,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1304,Z5555,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6284,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3031 63),(R Z7037 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z643,(R (R Z4007 u32 32) u96 96),Z643,Z643⟩,⟨Z1491,(R (R Z5750 u32 32) u96 96),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6663,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,(R (R Z7198 u82 82) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z763 15),Z4870,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1789,(R Z5962 u82 82),Z1789,Z1789⟩,⟨(R u113 Z2624 113),Z6815,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R Z7351 u118 118),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7375 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),Z4875,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1813,Z5984,Z1813,Z1813⟩,⟨(R u113 Z2636 113),(R Z6825 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3561,Z7666,(R u1 Z195 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z5143 u32 32) u96 96),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z1950 u40 40),Z6128,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6931 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z5577,Z1315,Z1315⟩,⟨Z2203,Z6304,Z2203,Z2203⟩,⟨(R u127 Z3049 127),(R Z7043 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,Z5758,Z1496,Z1496⟩,⟨Z2454,(R Z6690 u110 110),Z2454,Z2454⟩,⟨Z3201,(R Z7216 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z7458,Z35⟩,⟨(R Z938 u20 20),(R Z4919 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6032 u70 70),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u84 Z2682 84),(R Z6854 u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u22 Z259 22),Z3635,(R Z7701 u110 110),(R u22 Z259 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5178,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2058 104),(R Z6169 u82 82),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u49 Z2932 49),(R (R Z6969 u70 70) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3810,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1343,(R (R Z5653 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6452,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3093,Z7097,Z3093,Z3093⟩⟩,⟨⟨Z693,(R (R Z4518 u32 32) u96 96),Z693,Z693⟩,⟨Z1536,Z5803,Z1536,Z1536⟩,⟨(R u49 Z2516 49),(R Z6716 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3238 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,Z7587,(R u1 Z89 1)⟩,⟨(R u84 Z1006 84),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1880,(R Z6063 u70 70),Z1880,Z1880⟩,⟨(R u113 Z2744 113),(R Z6889 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3670,(R Z7746 u118 118),(R u79 Z328 79)⟩,⟨Z1265,(R (R Z5443 u32 32) u96 96),Z1265,Z1265⟩,⟨(R u104 Z2077 104),(R Z6202 u82 82),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2978,(R Z6991 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z525 15),Z3849,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1390,(R (R Z5715 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2319,Z6540,Z2319,Z2319⟩,⟨Z3119,(R Z7150 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z730 15),Z4554,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5853,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z6738,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3258 127),(R (R Z7261 u82 82) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3505,Z7634,(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R Z5053 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1922,(R (R Z6094 u70 70) u118 118),Z1922,Z1922⟩,⟨(R u63 Z2820 63),(R (R Z6909 u70 70) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3719,(R (R Z7813 u110 110) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,(R (R Z5536 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u106 Z2113 106),(R Z6231 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3006,(R Z7015 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R Z588 u44 44),Z3879,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1465,(R (R Z5739 u32 32) u96 96),Z1465,Z1465⟩,⟨Z2363,Z6600,Z2363,Z2363⟩,⟨(R u127 Z3164 127),(R (R Z7184 u82 82) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4838 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1757,Z5895,Z1757,Z1757⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6763 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u127 Z3296 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,Z7411,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4894,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨Z2655,Z6829,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z207 1),Z3578,(R Z7682 u110 110),(R u1 Z207 1)⟩,⟨(R Z1150 u24 24),(R (R Z5147 u32 32) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1989,Z6139,Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6936 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,Z5585,Z1321,Z1321⟩,⟨(R Z2212 u44 44),(R Z6342 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4147 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1505 22),Z5763,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2477 u44 44),(R Z6698 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3216,(R Z7221 u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3420,(R Z7485 u110 110),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z4976 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1853 108),(R (R Z6036 u70 70) u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u84 Z2693 84),(R Z6872 u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u22 Z267 22),Z3642,(R Z7710 u118 118),(R u22 Z267 22)⟩,⟨Z1236,Z5183,Z1236,Z1236⟩,⟨(R u104 Z2062 104),(R Z6176 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2946 113),(R Z6973 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3826,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1364,(R (R Z5659 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6472,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3097 u44 44),Z7106,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z697,(R (R Z4522 u32 32) u96 96),Z697,Z697⟩,⟨(R Z1549 u96 96),Z5811,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2522 49),(R Z6721 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3244 63),(R Z7242 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,(R Z7595 u118 118),(R u1 Z100 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5026 u76 76),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1894,(R Z6070 u70 70),Z1894,Z1894⟩,⟨(R u22 Z2763 22),(R Z6895 u70 70),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3680,(R Z7766 u118 118),(R u79 Z341 79)⟩,⟨Z1274,(R (R Z5459 u32 32) u96 96),Z1274,Z1274⟩,⟨(R u104 Z2081 104),(R Z6211 u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2988 u42 42),(R Z6998 u70 70),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z3860,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1397,(R (R Z5720 u32 32) u96 96),Z1397,Z1397⟩,⟨(R Z2342 u110 110),(R Z6562 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3128 63),(R Z7169 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4634,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5864,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6748 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),(R Z7266 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z146,Z3528,Z7642,Z146⟩,⟨(R u22 Z1082 22),Z5094,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1930,(R Z6099 u70 70),Z1930,Z1930⟩,⟨(R u127 Z2834 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3733,(R (R Z7838 u110 110) u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1297,(R (R Z5540 u32 32) u96 96),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6248,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3010 106),(R Z7026 u70 70),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨Z1478,(R (R Z5743 u32 32) u96 96),Z1478,Z1478⟩,⟨(R Z2370 u42 42),(R Z6615 u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3177,(R Z7189 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4853 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,Z5922,Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6784,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R Z7305 u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,Z7424,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4902,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨Z2668,Z6836,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z233 65),Z3593,(R Z7687 u118 118),(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),Z5156,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2002 u40 40),(R Z6155 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6944 u70 70) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z459,Z3769,Z459,Z459⟩,⟨Z1330,(R (R Z5600 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u108 Z2219 108),Z6412,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3068,Z7059,Z3068,Z3068⟩⟩,⟨⟨Z678,(R (R Z4377 u32 32) u96 96),Z678,Z678⟩,⟨(R u22 Z1509 22),Z5781,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6704 u118 118),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7226 u82 82),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,Z7568,(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5002 u32 32) u76 76) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1859 108),(R Z6043 u70 70),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2706 49),(R Z6880 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3651,(R (R Z7728 u110 110) u118 118),(R u15 Z305 15)⟩,⟨Z1254,Z5188,Z1254,Z1254⟩,⟨(R u104 Z2067 104),(R Z6188 u82 82),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2955 113),(R Z6979 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3830,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1371,Z5699,Z1371,Z1371⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6492,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u108 Z3107 108),Z7117,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4537 u32 32) u96 96),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5815,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z6727 u70 70) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z7247 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R Z7619 u110 110),(R u1 Z104 1)⟩,⟨(R u22 Z1027 22),(R Z5035 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1900,(R Z6080 u70 70),Z1900,Z1900⟩,⟨(R u22 Z2769 22),(R Z6900 u70 70),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z349,Z3688,(R Z7783 u110 110),Z349⟩,⟨Z1285,(R (R Z5463 u32 32) u96 96),Z1285,Z1285⟩,⟨Z2096,(R (R Z6220 u82 82) u110 110),Z2096,Z2096⟩,⟨Z2992,(R (R Z7005 u70 70) u110 110),Z2992,Z2992⟩⟩,⟨⟨Z567,Z3864,Z567,Z567⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R Z5724 u32 32) u96 96),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨(R u63 Z3139 63),(R Z7173 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4746 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1734 u42 42),Z5870,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2547 49),(R Z6753 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),(R Z7271 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3538,Z7649,(R Z162 u20 20)⟩,⟨(R u22 Z1086 22),Z5112,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1934,(R Z6104 u82 82),Z1934,Z1934⟩,⟨(R u127 Z2847 127),(R Z6920 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3741,(R (R Z7851 u110 110) u118 118),(R u1 Z411 1)⟩,⟨Z1301,Z5547,Z1301,Z1301⟩,⟨(R u106 Z2171 106),Z6271,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z630 15),Z3978,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1482,(R (R Z5747 u32 32) u96 96),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6628,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3189,(R Z7193 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4857 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1786,(R Z5956 u70 70),Z1786,Z1786⟩,⟨(R u113 Z2621 113),Z6808,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,(R Z7341 u118 118),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3397,(R Z7442 u118 118),(R u65 Z28 65)⟩,⟨Z917,(R Z4912 u76 76),Z917,Z917⟩,⟨(R u104 Z1845 104),(R Z6024 u118 118),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2672 u20 20),(R Z6846 u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R Z244 u70 70),Z3613,(R Z7693 u110 110),(R Z244 u70 70)⟩,⟨(R u88 Z1162 88),Z5163,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2009 104),(R Z6163 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),(R Z6961 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z471,Z3793,Z471,Z471⟩,⟨(R Z1338 u82 82),(R (R Z5606 u32 32) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2229,(R Z6442 u118 118),Z2229,Z2229⟩,⟨Z3082,(R Z7080 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z689,(R (R Z4513 u32 32) u96 96),Z689,Z689⟩,⟨Z1519,Z5787,Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z6712 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R Z7230 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z7577,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1871,(R Z6056 u70 70),Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3661,(R Z7737 u110 110),(R u15 Z315 15)⟩,⟨Z1260,Z5192,Z1260,Z1260⟩,⟨(R u104 Z2071 104),(R Z6195 u82 82),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2965,(R Z6986 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z517 15),Z3842,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1383,(R (R Z5711 u32 32) u96 96),Z1383,Z1383⟩,⟨Z2303,(R Z6526 u118 118),Z2303,Z2303⟩,⟨(R u108 Z3113 108),Z7129,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z4542 u32 32) u96 96),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5825,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6731 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3254 127),(R (R Z7253 u82 82) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R Z7630 u118 118),(R u65 Z118 65)⟩,⟨Z1064,(R Z5049 u76 76),Z1064,Z1064⟩,⟨Z1911,(R (R Z6088 u70 70) u110 110),Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R (R Z6905 u70 70) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3703,Z7795,(R Z375 u40 40)⟩,⟨Z1289,(R (R Z5521 u32 32) u96 96),Z1289,Z1289⟩,⟨(R Z2105 u42 42),(R (R Z6226 u82 82) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3002,(R Z7010 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z577,Z3874,Z577,Z577⟩,⟨(R u84 Z1435 84),(R (R Z5729 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2356,(R Z6588 u110 110),Z2356,Z2356⟩,⟨(R u127 Z3153 127),(R Z7178 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4802 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1749 106),(R Z5879 u70 70),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2551 49),(R Z6758 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),(R Z7282 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3553,Z7657,(R Z167 u20 20)⟩,⟨(R u22 Z1096 22),(R (R Z5138 u32 32) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1944,Z6118,Z1944,Z1944⟩,⟨Z2855,(R Z6924 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z423 1),Z3747,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1305,Z5556,Z1305,Z1305⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6285 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3035 63),(R Z7038 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4018,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z5751 u32 32) u96 96),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6666 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3197,(R Z7199 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z765 15),Z4871,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1791,(R Z5964 u82 82),Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R Z6816 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,Z7354,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R (R Z7393 u110 110) u118 118),(R u1 Z9 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4877,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1814,Z5988,Z1814,Z1814⟩,⟨Z2645,Z6826,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3572,(R Z7674 u110 110),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5144 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u104 Z1951 104),Z6132,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6933 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,Z5578,Z1317,Z1317⟩,⟨Z2204,Z6312,Z2204,Z2204⟩,⟨(R u127 Z3050 127),(R Z7044 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z5759,Z1497,Z1497⟩,⟨Z2470,(R (R Z6694 u110 110) u118 118),Z2470,Z2470⟩,⟨Z3202,(R Z7217 u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3415,(R Z7459 u118 118),(R u1 Z36 1)⟩,⟨(R Z939 u20 20),(R Z4920 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z1850 104),(R (R Z6033 u70 70) u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2687,Z6855,Z2687,Z2687⟩⟩,⟨⟨(R u22 Z261 22),Z3637,Z7702,(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5179,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2059 104),(R Z6170 u82 82),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2935,(R Z6970 u70 70),Z2935,Z2935⟩⟩,⟨⟨(R Z483 u42 42),Z3813,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1344,(R (R Z5654 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6456,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3094 u44 44),Z7098,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z694,(R (R Z4519 u32 32) u96 96),Z694,Z694⟩,⟨Z1545,Z5806,Z1545,Z1545⟩,⟨(R u49 Z2517 49),(R Z6718 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3239 63),(R Z7237 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z7588,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5020 u76 76),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1885,(R Z6064 u70 70),Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R Z6890 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3671,(R Z7763 u110 110),(R u79 Z331 79)⟩,⟨Z1267,(R (R Z5454 u32 32) u96 96),Z1267,Z1267⟩,⟨(R u104 Z2078 104),(R Z6203 u82 82),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2983,(R Z6992 u70 70),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z531 15),Z3854,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1392,(R (R Z5716 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨Z3124,(R Z7159 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z731 15),Z4578,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5854,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6744 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3259 127),(R Z7262 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R Z7639 u110 110),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R Z5055 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,(R (R Z6095 u70 70) u118 118),Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R (R Z6911 u70 70) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3721,(R Z7815 u118 118),(R u88 Z385 88)⟩,⟨Z1294,(R (R Z5537 u32 32) u96 96),Z1294,Z1294⟩,⟨(R u106 Z2115 106),(R Z6232 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3007 106),(R (R Z7023 u70 70) u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z589 u44 44),Z3880,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1469,(R (R Z5740 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2364,Z6607,Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R Z7185 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4849 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1758 106),Z5903,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2594,(R Z6777 u118 118),Z2594,Z2594⟩,⟨(R u127 Z3298 127),(R Z7291 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R Z7419 u110 110),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4897,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,Z6000,Z1821,Z1821⟩,⟨Z2658,Z6830,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z212 1),Z3585,(R (R Z7683 u110 110) u118 118),(R u1 Z212 1)⟩,⟨(R Z1151 u24 24),Z5148,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1990,Z6140,Z1990,Z1990⟩,⟨(R u104 Z2891 104),(R Z6937 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3764,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1324,(R (R Z5587 u32 32) u96 96),Z1324,Z1324⟩,⟨(R Z2214 u44 44),(R Z6344 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),(R Z7050 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,Z4149,Z669,Z669⟩,⟨Z1506,Z5774,Z1506,Z1506⟩,⟨(R Z2478 u40 40),(R Z6700 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7223 u82 82) u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,(R Z7486 u118 118),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R Z4978 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6038 u70 70),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2694,Z6873,Z2694,Z2694⟩⟩,⟨⟨Z269,Z3644,Z7720,Z269⟩,⟨Z1238,Z5184,Z1238,Z1238⟩,⟨(R u104 Z2063 104),(R Z6182 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2947 113),(R Z6974 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3827,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1366,(R (R Z5660 u32 32) u96 96),Z1366,Z1366⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6486 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3100 108),Z7107,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z703,(R (R Z4523 u32 32) u96 96),Z703,Z703⟩,⟨(R (R Z1550 u86 86) u96 96),Z5812,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6722 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),(R (R Z7244 u82 82) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,Z7596,(R u1 Z101 1)⟩,⟨Z1023,(R Z5028 u76 76),Z1023,Z1023⟩,⟨Z1896,(R Z6072 u70 70),Z1896,Z1896⟩,⟨(R u22 Z2766 22),(R (R Z6897 u70 70) u110 110),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3683,Z7767,(R u79 Z343 79)⟩,⟨Z1277,(R (R Z5460 u32 32) u96 96),Z1277,Z1277⟩,⟨(R u104 Z2082 104),(R Z6212 u82 82),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z2989 u42 42),(R (R Z6999 u70 70) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z3861,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1398,(R (R Z5721 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2343 u110 110),(R Z6563 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3136 63),(R Z7170 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4725,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6749 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3264,(R (R Z7268 u82 82) u110 110),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z148,Z3531,Z7643,Z148⟩,⟨(R u22 Z1083 22),(R (R Z5104 u32 32) u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1931,(R Z6100 u70 70),Z1931,Z1931⟩,⟨(R u127 Z2837 127),(R (R Z6916 u70 70) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3735,(R Z7840 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1298,(R (R Z5541 u32 32) u96 96),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6256,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z3011 106),(R (R Z7031 u70 70) u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z620 15),Z3884,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1479,(R (R Z5744 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2373 u42 42),(R Z6616 u110 110),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3182,(R Z7190 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4854 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1782,Z5930,Z1782,Z1782⟩,⟨(R u49 Z2598 49),Z6790,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,(R Z7330 u118 118),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R Z7432 u118 118),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4903,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6016 u110 110),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2669 u20 20),(R Z6837 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3594,Z7688,(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),Z5159,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2004 104),(R Z6156 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6945 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z460,Z3771,Z460,Z460⟩,⟨Z1333,(R (R Z5603 u32 32) u96 96),Z1333,Z1333⟩,⟨(R u108 Z2223 108),Z6416,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3071,Z7060,Z3071,Z3071⟩⟩,⟨⟨Z684,(R (R Z4378 u32 32) u96 96),Z684,Z684⟩,⟨Z1510,Z5782,Z1510,Z1510⟩,⟨(R u108 Z2499 108),Z6706,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7227 u82 82),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,Z7572,(R u1 Z44 1)⟩,⟨Z961,(R (R (R Z5003 u32 32) u76 76) u96 96),Z961,Z961⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z6044 u70 70),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u49 Z2707 49),(R Z6881 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3652,(R Z7729 u110 110),(R u15 Z308 15)⟩,⟨Z1256,Z5189,Z1256,Z1256⟩,⟨(R u104 Z2068 104),(R Z6190 u82 82),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u113 Z2956 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3831,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1377,Z5700,Z1377,Z1377⟩,⟨Z2295,Z6496,Z2295,Z2295⟩,⟨(R u108 Z3109 108),(R Z7124 u110 110),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4538 u32 32) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5816,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6728 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),(R Z7248 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z7621 u118 118),(R u65 Z115 65)⟩,⟨Z1038,(R Z5046 u76 76),Z1038,Z1038⟩,⟨Z1901,(R (R Z6085 u70 70) u110 110),Z1901,Z1901⟩,⟨(R u22 Z2773 22),(R (R Z6901 u70 70) u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z353,Z3697,(R Z7791 u110 110),Z353⟩,⟨Z1286,Z5465,Z1286,Z1286⟩,⟨Z2099,(R Z6222 u82 82),Z2099,Z2099⟩,⟨(R u106 Z2994 106),(R Z7006 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z568,Z3866,Z568,Z568⟩,⟨(R u84 Z1422 84),(R (R Z5726 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2350,Z6579,Z2350,Z2350⟩,⟨(R u63 Z3140 63),(R Z7175 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4757 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1735,Z5871,Z1735,Z1735⟩,⟨(R u49 Z2548 49),(R Z6754 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),(R (R Z7279 u82 82) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3540,(R Z7650 u118 118),(R Z164 u20 20)⟩,⟨(R u22 Z1093 22),Z5114,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1941,Z6107,Z1941,Z1941⟩,⟨(R u127 Z2849 127),(R Z6921 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3742,(R Z7852 u118 118),(R u1 Z414 1)⟩,⟨Z1302,Z5550,Z1302,Z1302⟩,⟨(R u106 Z2172 106),Z6272,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),(R Z7035 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4005 u32 32) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1483,(R (R Z5748 u32 32) u96 96),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6658 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R Z7194 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4858 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1787,Z5959,Z1787,Z1787⟩,⟨(R u113 Z2622 113),Z6809,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,Z7344,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3399,Z7444,(R u65 Z29 65)⟩,⟨Z934,(R Z4915 u76 76),Z934,Z934⟩,⟨(R u108 Z1846 108),Z6028,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2673 u20 20),Z6847,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u22 Z250 22),Z3620,Z7694,(R u22 Z250 22)⟩,⟨(R u88 Z1165 88),Z5164,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2010 104),(R Z6164 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),(R Z6965 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z473,Z3794,Z473,Z473⟩,⟨(R Z1339 u82 82),(R (R Z5607 u32 32) u96 96),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2230,Z6446,Z2230,Z2230⟩,⟨Z3084,Z7081,Z3084,Z3084⟩⟩,⟨⟨Z690,(R (R Z4514 u32 32) u96 96),Z690,Z690⟩,⟨(R u22 Z1520 22),Z5788,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2513 49),(R Z6713 u70 70),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3234 63),(R Z7232 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,Z7578,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1873,(R Z6058 u70 70),Z1873,Z1873⟩,⟨(R u113 Z2738 113),(R Z6885 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3665,(R Z7739 u118 118),(R u15 Z317 15)⟩,⟨Z1261,(R (R Z5420 u32 32) u96 96),Z1261,Z1261⟩,⟨(R u104 Z2073 104),(R Z6196 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2966,(R (R Z6988 u70 70) u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z518 15),Z3843,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1387,(R (R Z5712 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2304,(R Z6528 u118 118),Z2304,Z2304⟩,⟨(R u108 Z3114 108),(R Z7135 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4543 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5827,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6735,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3255 127),(R Z7254 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7631,(R u65 Z126 65)⟩,⟨Z1069,(R Z5050 u76 76),Z1069,Z1069⟩,⟨Z1918,(R Z6089 u70 70),Z1918,Z1918⟩,⟨(R u63 Z2811 63),(R (R Z6906 u70 70) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3704,(R Z7804 u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1290,(R (R Z5532 u32 32) u96 96),Z1290,Z1290⟩,⟨(R Z2107 u42 42),(R (R Z6227 u82 82) u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),(R (R Z7012 u70 70) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z579,Z3875,Z579,Z579⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5730 u32 32) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2357,Z6591,Z2357,Z2357⟩,⟨(R u127 Z3154 127),(R Z7179 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4815 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1753 106),Z5882,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2569 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3555,(R Z7658 u118 118),(R u84 Z179 84)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z5139 u32 32) u96 96),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z1946 u40 40),Z6120,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2859,(R Z6926 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z424 1),Z3749,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1306,Z5558,Z1306,Z1306⟩,⟨(R u106 Z2182 106),(R Z6286 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3036 63),(R Z7040 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4034,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5752 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6667 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,(R (R Z7200 u82 82) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z767 15),Z4872,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1796,Z5968,Z1796,Z1796⟩,⟨(R u113 Z2633 113),Z6817,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R Z7360 u118 118),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36793 ok36793)
