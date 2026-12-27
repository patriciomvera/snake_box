import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 91266713255974) (lf 57349)) (node (lf 417827) (lf 1117010363385823248) (lf 417827) (lf 417827)) (node (lf 663561) (lf 963886874261880908) (lf 663561) (lf 663561)) (node (lf 136904835915945) (lf 74770012209160) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 3342667) (lf 990907372917112880) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 9298122869240100470812) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7584096337) (lf 666607515869544456) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011731804368) (lf 7674755336560062316552) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1243008891726479364) (lf 3449251) (lf 9002947965552190685254) (lf 1243008891726479364)) (node (lf 16443220117) (lf 9298275998224501112872) (lf 16443220117) (lf 16443220117)) (node (lf 8120967253) (lf 105014500835364) (lf 8120967253) (lf 8120967253)) (node (lf 16577650871) (lf 8560280119092047478796) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 92364077334544) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559227) (lf 9298113876334496874550) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 1044957722653294666) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 846767993437601828) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335431) (lf 3490079) (lf 909820588183650346) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 7822176177757792567324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128657491845258) (lf 1117015860944044108) (lf 128657491845258) (lf 128657491845258)) (node (lf 7181262891) (lf 8117315064743311228936) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3293529) (lf 7748542335944778924082) (lf 10537246853)) (node (lf 26941189349415) (lf 9297942731852075089960) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020455122562727954) (lf 990866691188293640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 666609713080860684) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 95662008287248) (lf 1044949470007853136) (lf 10537312389)) (node (lf 101717107957927) (lf 7822284274044454305838) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1004423674323501094) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 765693303735009300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572181645) (lf 1008901980485435408) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 1116994970222952506) (lf 532543) (lf 532543)) (node (lf 942181) (lf 1044950569250971730) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 115454224236580) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1220741) (lf 3408175) (lf 1098976173398310960) (lf 1220741)) (node (lf 31338833174565) (lf 7084369465202851627036) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139655) (lf 8855401042256591503444) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314358860) (lf 990866690986606600) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 44531361898509) (lf 3473761) (lf 9002857885863061717048) (lf 44531361898509)) (node (lf 35737416622121) (lf 7896071247040891846696) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995624981) (lf 945832893937762316) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 8560036924712169029644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659209) (lf 1080959575597105187) (lf 10134659209) (lf 10134659209)) (node (lf 12416639145) (lf 9150512897748741242926) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767885) (lf 134148203995184) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599019) (lf 7305739396888977145876) (lf 16980599019) (lf 16980599019))) (node (node (lf 778255) (lf 1135009369000722448) (lf 778255) (lf 778255)) (node (lf 1153027620231151800) (lf 1080969471202000960) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1099005867393450088) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 1044936275599491108) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 945864778902454320) (lf 13356032135)) (node (lf 57728186064937) (lf 927827290380402716) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436465229) (lf 8855446079352376918102) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3285391) (lf 945857084065988664) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 8855392010868080934952) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5839151175) (lf 891794096455729172) (lf 5839151175) (lf 5839151175)) (node (lf 8121147495) (lf 7453313345080875483148) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 1080980466318344227) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 9298239972726016966702) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766869) (lf 990900776048754758) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672121417788) (lf 7674755343157132083220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 136347495530512) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 8855419045659984740416) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 666607514057605128) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 1098992666072973348) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 8117396146029278461990) (lf 90119)) (node (lf 1315073083908046852) (lf 1135026961187029008) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1663051) (lf 1117009263874179148) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 891787497707962376) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624369291) (lf 3359055) (lf 120953527566384) (lf 13624369291)) (node (lf 11745452171) (lf 9298167905236374257692) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353743) (lf 122604673597448) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731804368) (lf 7748569334452799012872) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1243039678521843716) (lf 3375485) (lf 9003056051943247773766) (lf 1243039678521843716)) (node (lf 134153036513428) (lf 8855256906177794457646) (lf 134153036513428) (lf 134153036513428)) (node (lf 1794139) (lf 114355585286180) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 81367081975828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736280076) (lf 981877083783626768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 864793388137316410) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 1099000918181838922) (lf 1843297) (lf 1843297)) (node (lf 909407) (lf 1044926379994693668) (lf 909407) (lf 909407)))) (node (node (node (lf 1089541) (lf 3260709) (lf 1098971775351783466) (lf 1089541)) (node (lf 127005338443943) (lf 8855193845887406506012) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921869) (lf 1135043453861691468) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 765686706665242632) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3473755) (lf 7748569357542543196210) (lf 1140973575)) (node (lf 25841409253391) (lf 8264961092519480180776) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410819158163) (lf 74774039224328) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 7674512144379207122956) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659591) (lf 138546786885648) (lf 1044950569519480914) (lf 5838659591)) (node (lf 9076653869361651925158) (lf 8855301942174068244526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 105015306240048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 909808493555744788) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117288054694580748428) (lf 837769590141796368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 9298113878533520130106) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1099000918718709842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 134148203610148) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 945857082320945200) (lf 4764803079)) (node (lf 26940786663433) (lf 7084387479601361141788) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967755) (lf 9150566961834990714964) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 7453286321284087955464) (lf 7584211023) (lf 7584211023))) (node (node (lf 26940249612297) (lf 3162467) (lf 7674755362948341383224) (lf 26940249612297)) (node (lf 62126769446959) (lf 9150449844055423057960) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 1044912086343999500) (lf 7852433429) (lf 7852433429)) (node (lf 16443662549) (lf 846753699786522636) (lf 16443662549) (lf 16443662549))) (node (node (lf 12416458901) (lf 105558217064483) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 8855392014166615818286) (lf 16711622839) (lf 16711622839)) (node (lf 53332555702301) (lf 1098976173398417458) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 8117396136133673811988) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 963875879145439248) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 8265069192104676802624) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 630578717038575624) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 1044938474622779428) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740061023700435124228) (lf 3408193) (lf 1098987168514752560) (lf 9740061023700435124228)) (node (lf 89464347826477860678582280) (lf 1008892084881031196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6510223439) (lf 9298239994716249522262) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 7453331357280361742344) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 3506545) (lf 9003002001051137835064) (lf 10403094675)) (node (lf 12550824083) (lf 8855401018067335692328) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951430) (lf 936830092729516052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 8560117989505461846028) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698127515) (lf 837755296490422288) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 7822257256844736544822) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 1044957722384859206) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 8117504222524730900500) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346513) (lf 1008919572671741968) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 9150593972437638709312) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 6567707497755597504520) (lf 16040911015) (lf 16040911015)) (node (lf 3408135) (lf 120953527566372) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 548883) (lf 3375389) (lf 8560181054193896308774) (lf 548883)) (node (lf 1315106069256880132) (lf 1117024657037197328) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 1080981565829988428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425576) (lf 990866690986508296) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42333143932939) (lf 3539279) (lf 134148204101680) (lf 42333143932939)) (node (lf 8633913991695749628042) (lf 7084333443002902364200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429430990) (lf 891817738707189768) (lf 131956429430990) (lf 131956429430990)) (node (lf 8255348851) (lf 9002947931467330224136) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537312403) (lf 3539325) (lf 8560235117180634153034) (lf 10537312403)) (node (lf 31339772796951) (lf 7822257252446690033710) (lf 31339772796951) (lf 31339772796951)) (node (lf 104575551798932480008470554) (lf 127556167467044) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121131065) (lf 936830091722522644) (lf 8121131065) (lf 8121131065))) (node (node (lf 103914386186381) (lf 1134999473395925008) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581245) (lf 8043645209526441345082) (lf 1581245) (lf 1581245)) (node (lf 123709890896033) (lf 1044949469739343952) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105583) (lf 909820588183601188) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 8560199070791429079082) (lf 1409392645)) (node (lf 127005875364007) (lf 7084333436405832597532) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625501773) (lf 8043744299713359953998) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722712141) (lf 9002776794681489833992) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3154239495) (lf 3244381) (lf 8560235103986494619698) (lf 3154239495)) (node (lf 91277957943849737030778894) (lf 837761894768394280) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089988771796639890) (lf 666609717040283660) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727597867123) (lf 747674506507878412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237127) (lf 85767007789084) (lf 1099005860212736104) (lf 1237127)) (node (lf 1515577) (lf 954858784151928878) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 114354578513968) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 1044916484390125588) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615890572) (lf 1116992771199516688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 9298167921729048674362) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1044957723861254236) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 945853783786012708) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 1098979471933243440) (lf 9597689991)) (node (lf 57727112241161) (lf 9150422815860589019164) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 9298167936022699835476) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 8560090965708674318344) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429028706310520840) (lf 3211625) (lf 909828287046959160) (lf 82209907429028706310520840)) (node (lf 62125695639569) (lf 981877083783921704) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785941) (lf 81370236092436) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 945832893065068556) (lf 16712114405) (lf 16712114405))) (node (node (lf 87970997764232) (lf 116553870311459) (lf 87970997764232) (lf 87970997764232)) (node (lf 1515689) (lf 8855401021365870575662) (lf 1515689) (lf 1515689)) (node (lf 68725718556701) (lf 1044936275599810616) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 7453331363877431509012) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 1116998268757737488) (lf 1269903) (lf 1269903)) (node (lf 1867988) (lf 8855392024062220468288) (lf 1867988) (lf 1867988)) (node (lf 2007269) (lf 7305541231908302716936) (lf 2007269) (lf 2007269)) (node (lf 17248952513) (lf 1098987168514752548) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1138699) (lf 3522881) (lf 1044946171204288560) (lf 1138699)) (node (lf 128104447402121) (lf 8043735265026314502172) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 9298167939321234718810) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 846751503984590856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 3277173) (lf 8560181066288524214332) (lf 14161207443)) (node (lf 12416606357) (lf 8855419032465845207080) (lf 12416606357) (lf 12416606357)) (node (lf 9076798001593970114710) (lf 990873288258060308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 8560181039900245147660) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 1008892084880637968) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8855301946572114755638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520860) (lf 936859779543466058) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345000124) (lf 8560235087493820203028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12953329821) (lf 963886874261880848) (lf 12953329821) (lf 12953329821)) (node (lf 126458200121478) (lf 9298276011418640646208) (lf 126458200121478) (lf 126458200121478)) (node (lf 1908841) (lf 7453151213295266594824) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 134148204101668) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 8560280133385698639910) (lf 1204357)) (node (lf 56628540153895) (lf 6715371533333206204444) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439435) (lf 1080983764853276748) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976939) (lf 747672308155727880) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474236461066) (lf 3277139) (lf 8117459203021131530290) (lf 9887797112474236461066)) (node (lf 1392780) (lf 8043564134837543878696) (lf 1392780) (lf 1392780)) (node (lf 50033618231379) (lf 1004413776705437704) (lf 50033618231379) (lf 50033618231379)) (node (lf 111830139851395719213236274) (lf 9003001974662858768392) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14295474325) (lf 3441023) (lf 9002956978249003581520) (lf 14295474325)) (node (lf 93696104730989123407855654) (lf 9150422825756193669166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 105014500917286) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 1098959680723779604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914654638221) (lf 927837185984806928) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548445) (lf 9298023806540972556346) (lf 1548445) (lf 1548445)) (node (lf 1153045214564941984) (lf 1098992666073096272) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 103358119936036) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 1098971775352274986) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 8264925057125391384604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249052440094493458444) (lf 9298122896727891165262) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13429788193594314408036) (lf 891787497708060680) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222791) (lf 3318163) (lf 9003056040948131495986) (lf 11745222791)) (node (lf 1071961176664260774) (lf 9297996775047603634216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820755) (lf 891789698409218060) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250681428) (lf 990868890009763852) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642899) (lf 1116985077504344104) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 1116988373153185838) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 122610311200816) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 7453286327881157722132) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 927843783054671888) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 954868679756578880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 127550597431391) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 891813885987192868) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 1044938474622779440) (lf 11208351879)) (node (lf 31338833158153) (lf 8265006121918684200988) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 8265123247394833252438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 7453313342881852227592) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3244397) (lf 8560226100085774745656) (lf 1204243)) (node (lf 1466419) (lf 1134999473396219944) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 81370236190740) (lf 14832803989) (lf 14832803989)) (node (lf 16980549845) (lf 1098955282677366796) (lf 16980549845) (lf 16980549845))) (node (node (lf 101165808386184) (lf 131948912148515) (lf 101165808386184) (lf 101165808386184)) (node (lf 136902151184553) (lf 8855446057362144362542) (lf 136902151184553) (lf 136902151184553)) (node (lf 105181121531399715726983196) (lf 1004413780866187334) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329235005) (lf 846758101054357524) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564823) (lf 117653516156944) (lf 1564823) (lf 1564823)) (node (lf 15302557828) (lf 8855401031261475225664) (lf 15302557828) (lf 15302557828)) (node (lf 7047274535) (lf 8117197971152999383048) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 945870276460675108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033517067) (lf 3162443) (lf 990906273405468720) (lf 5033517067)) (node (lf 1044936279962468488) (lf 9298113862040845713436) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436448785) (lf 9298276029010826690656) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 8117459179931387346952) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7748434236364146507923) (lf 3309943) (lf 9002947960054632546364) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 9150593959243499175976) (lf 16443138197) (lf 16443138197)) (node (lf 794711) (lf 1044957719029415956) (lf 794711) (lf 794711)) (node (lf 16577880279) (lf 8560226075896518934540) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237069845) (lf 783718697226534928) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 1135007169977614390) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 1004423676739420234) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 9003056024455457079316) (lf 1056891) (lf 1056891))) (node (node (lf 15101075617) (lf 1135023662652096528) (lf 15101075617) (lf 15101075617)) (node (lf 860231) (lf 1008919572671742028) (lf 860231) (lf 860231)) (node (lf 8121032745) (lf 666607518889443336) (lf 8121032745) (lf 8121032745)) (node (lf 3326221) (lf 936839987327270950) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 1098969576328527910) (lf 90117)) (node (lf 1368227) (lf 1135024762163740688) (lf 1368227) (lf 1368227)) (node (lf 7047094281) (lf 981901273039798348) (lf 7047094281) (lf 7047094281)) (node (lf 136905372803301) (lf 801715503818375176) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3375437) (lf 1044950569250865200) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 8265123215508996046876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223377) (lf 666607518017028104) (lf 6510223377) (lf 6510223377)) (node (lf 140753663541480) (lf 7748542312855034740744) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1243039678521843730) (lf 3539321) (lf 8560235114981610897478) (lf 1243039678521843730)) (node (lf 103366442500244) (lf 6863008546213539004462) (lf 103366442500244) (lf 103366442500244)) (node (lf 991317) (lf 93464864047140) (lf 991317) (lf 991317)) (node (lf 2039929) (lf 1044912086612508684) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 927833887449874448) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559227) (lf 8265105215404137693238) (lf 12953559227) (lf 12953559227)) (node (lf 1827035) (lf 111057922941002) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 891803990382395428) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1204363) (lf 3178789) (lf 936842186350526506) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 7895963154052764991516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212746) (lf 1135030259721961548) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771370446980) (lf 3359067) (lf 8117477217419641045042) (lf 85771370446980)) (node (lf 26941189349391) (lf 6863008542915004121128) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410953392339) (lf 1004423672310235144) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 666609713886167052) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 119857706909712) (lf 9003056057440805912656) (lf 14295474325)) (node (lf 100617327796375) (lf 7896071250339426730030) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1044940128051331110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 828743699055116308) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730837) (lf 1080959575597105168) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 1135009369000869946) (lf 516155) (lf 516155)) (node (lf 876647) (lf 1044957723190165586) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 120952453464100) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3457327) (lf 846777889042399280) (lf 1105927)) (node (lf 22542605918217) (lf 819740899189112860) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 9150548947436481200212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1044909887320358920) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 3490145) (lf 7674737348549831868472) (lf 26939175837705)) (node (lf 26941189333009) (lf 8043645199630836695080) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158293) (lf 990868890211549196) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114419) (lf 8560054939110678544396) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416376981) (lf 1080959575597277230) (lf 12416376981) (lf 12416376981)) (node (lf 1515703) (lf 7896161322331974303790) (lf 1515703) (lf 1515703)) (node (lf 68725987057749) (lf 990889780932476978) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 7453313349478921994260) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 105558217064464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 1116998268757835840) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852597349) (lf 134148204101727) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 101162317971492) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3522875) (lf 990900775847247920) (lf 1122313)) (node (lf 57727649128457) (lf 954848888547278876) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412365) (lf 9150593984532266614870) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 828737105475076104) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570256915) (lf 3375473) (lf 9002956965054864048184) (lf 5570256915)) (node (lf 12550856883) (lf 9150539916047970631720) (lf 12550856883) (lf 12550856883)) (node (lf 7986667543) (lf 1004411578487455764) (lf 7986667543) (lf 7986667543)) (node (lf 8121147479) (lf 7674674273965792755724) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 1080980466318344259) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 9298276001523035996206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733455517) (lf 1004423676470984774) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852565098911132447113276) (lf 8560199058696801173524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214830097) (lf 138546787221520) (lf 2214830097) (lf 2214830097)) (node (lf 56630687883271) (lf 9150566950839874437184) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 6124985639985762959368) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 1044950569250865188) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 8560118003799113007142) (lf 155655)) (node (lf 1315106069458231330) (lf 1080987063388209168) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 50033081294923) (lf 1135023662652096588) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 909801896485879816) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624500363) (lf 3408207) (lf 1098999263142838320) (lf 13624500363)) (node (lf 15772016811) (lf 9150666010240467468316) (lf 15772016811) (lf 15772016811)) (node (lf 131956429430990) (lf 860278797419986952) (lf 131956429430990) (lf 131956429430990)) (node (lf 140753663492304) (lf 8117504215927661133832) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10537312403) (lf 3391869) (lf 8117504252211544850506) (lf 10537312403)) (node (lf 134153036562580) (lf 7084387489496965791790) (lf 134153036562580) (lf 134153036562580)) (node (lf 51133398278219) (lf 115455096930340) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034805) (lf 828743699055018004) (lf 8658034805) (lf 8658034805))) (node (node (lf 85837127663780156267462668) (lf 1008898681950502928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 7600923351756606799930) (lf 12685107357) (lf 12685107357)) (node (lf 6510321745) (lf 945870277333106768) (lf 6510321745) (lf 6510321745)) (node (lf 115457138689183988937637950) (lf 91266713174052) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 872488965) (lf 3309861) (lf 9002812842170206535722) (lf 872488965)) (node (lf 100616656707719) (lf 9150341751067296202780) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625469003) (lf 7896161339924160348238) (lf 59929625469003) (lf 59929625469003)) (node (lf 15772246187) (lf 7305676339897124077576) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3490139) (lf 8117504239017405317170) (lf 3154255887)) (node (lf 91276186993368266130636814) (lf 8855256902879259574312) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 133605361377491) (lf 122604674187272) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 8117234002149041668108) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 138546787147792) (lf 9003056058540317540434) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 9150449847353957941294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 105015708942384) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 936830091722620948) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414157133615939732) (lf 864791188308672528) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 8265105217603160948794) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1044956066809086015) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 891810587452260388) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3326259) (lf 990893079265738800) (lf 2617434119)) (node (lf 57727649128487) (lf 837755297698627612) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858300559) (lf 9298140914424935563348) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 7674647250169005228040) (lf 7584210991) (lf 7584210991))) (node (node (lf 44533509398537) (lf 3228003) (lf 7748542339243313807416) (lf 44533509398537)) (node (lf 62125695688721) (lf 9298023796645367906344) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045589) (lf 76973062479884) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028053) (lf 891789696731316236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416360585) (lf 105558217089088) (lf 12416360585) (lf 12416360585)) (node (lf 12953526441) (lf 9150539919346505515054) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 1098976173398679602) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 8560117993903508357140) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 981890277923356688) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 8855365002464456196160) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 630578717843881992) (lf 7852564517) (lf 7852564517)) (node (lf 17249018081) (lf 936857579513495588) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11342520455) (lf 3440961) (lf 936859778536783920) (lf 11342520455)) (node (lf 89464347826477860678565896) (lf 1080949679992700956) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965263) (lf 9298276023513268551766) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 7674692286165279014920) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3539313) (lf 1044936275868319800) (lf 12013707411)) (node (lf 16308986035) (lf 9150548923247225389096) (lf 16308986035) (lf 16308986035)) (node (lf 999917328870719638) (lf 1004417076045676564) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 828739304498331660) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 864776894657298448) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 864791189114060854) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053717661) (lf 108858899685446) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 8560226080294565445652) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830161) (lf 1080977167783411728) (lf 6509830161) (lf 6509830161)) (node (lf 126458200178887) (lf 9298167925027583557696) (lf 126458200178887) (lf 126458200178887)) (node (lf 16577781959) (lf 6789068426640514777096) (lf 16577781959) (lf 16577781959)) (node (lf 3457287) (lf 1098999263142838308) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 8117504232420335550502) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1135039055815114768) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 1117010363385823308) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465768) (lf 1044909887320260616) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 15944059559941) (lf 3162451) (lf 9002839868166017318962) (lf 15944059559941)) (node (lf 12684976269) (lf 783718699239850024) (lf 12684976269) (lf 12684976269)) (node (lf 131956429430990) (lf 891787499385962504) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679251) (lf 8560235080896750436360) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670547) (lf 3359103) (lf 8560280153176907939914) (lf 117108525670547)) (node (lf 65424767508531) (lf 7896044228741662457902) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357961242) (lf 127550328922148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621024313) (lf 945837291111481364) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 121506572230797) (lf 837765192095219728) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559197) (lf 8265006138411358617658) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474209) (lf 1044957723055947856) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105567) (lf 1044928579017981988) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 9002947950159027896362) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 783712102170083356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132727140365) (lf 8265105228598277226574) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930661) (lf 801715503818473480) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3277149) (lf 9002956961756329164850) (lf 5301985295)) (node (lf 96218744414351) (lf 8264979106917989695528) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970819895442) (lf 76972189581324) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 68727329415253) (lf 76969035464716) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1499287) (lf 92364077334563) (lf 1499287) (lf 1499287)) (node (lf 35737953558569) (lf 963865983540887598) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 114362027737136) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 81371108605972) (lf 8389615731) (lf 8389615731))) (node (node (lf 270363) (lf 1135007169977434128) (lf 270363) (lf 270363)) (node (lf 35738222010417) (lf 9150666026733141884986) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 120953527591004) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 1044932977064558628) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 891816085010481200) (lf 10134560903)) (node (lf 31339370061861) (lf 864776895462899740) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813078204559) (lf 9150666041026793046100) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 9002812823478508863496) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429036952849072140) (lf 3260777) (lf 9002920936257845018680) (lf 82209907429036952849072140)) (node (lf 62126769446929) (lf 1008898681950797864) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443416787) (lf 122605478903828) (lf 16443416787) (lf 16443416787)) (node (lf 16712114389) (lf 990868890009862156) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165808402580) (lf 116559171977292) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711622825) (lf 9150548926545760272430) (lf 16711622825) (lf 16711622825)) (node (lf 68725718491165) (lf 909830485197799484) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732084845) (lf 7674692292762348781588) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564827) (lf 1135012667535654928) (lf 1564827) (lf 1564827)) (node (lf 1736836) (lf 9150539929242110165056) (lf 1736836) (lf 1736836)) (node (lf 7449944167) (lf 7453115184498247565320) (lf 7449944167) (lf 7449944167)) (node (lf 17248821441) (lf 936859778536783908) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006739467) (lf 3547567) (lf 111057922768944) (lf 1006739467)) (node (lf 101166412513416) (lf 8265096193911231774748) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843434513) (lf 9150666044325327929434) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184944) (lf 9002857859474782650376) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013756563) (lf 3309941) (lf 8560199080687033729084) (lf 12013756563)) (node (lf 16443187379) (lf 9150566937645734903848) (lf 16443187379) (lf 16443187379)) (node (lf 6510272597) (lf 1004423673115541524) (lf 6510272597) (lf 6510272597)) (node (lf 16712130791) (lf 8560199054298754662412) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 1080949679992307728) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 954863182198439990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 1004417079669555274) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606779068) (lf 8560280123490093989908) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 15100813469) (lf 1008922871206674448) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442438) (lf 954876376337989708) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121098345) (lf 7674512142180183867400) (lf 8121098345) (lf 8121098345)) (node (lf 3244301) (lf 801731996492890150) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1044926380263669798) (lf 1335429)) (node (lf 56628540203047) (lf 6862945485923151052828) (lf 56628540203047) (lf 56628540203047)) (node (lf 128657491869899) (lf 1117012562409111628) (lf 128657491869899) (lf 128657491869899)) (node (lf 8255283307) (lf 6789149491433807593480) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887797112474035109892) (lf 3293523) (lf 8560181060790966075442) (lf 9887797112474035109892)) (node (lf 12617859212) (lf 8264925063722461151272) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222141603906) (lf 936823495659749384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 1044909887589253128) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220741) (lf 3473791) (lf 8560280156475442823248) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 9297996778346138517550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 860285396503117862) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 747678905225494548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506840682637) (lf 954858784151683088) (lf 121506840682637) (lf 121506840682637)) (node (lf 2072765) (lf 954865381221695546) (lf 2072765) (lf 2072765)) (node (lf 1153045214564843680) (lf 990907373118521426) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056415) (lf 108856349163556) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122437) (lf 3309867) (lf 936846584397054000) (lf 1122437)) (node (lf 8486322024707295297670) (lf 8855220867485170778140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 9150593980134220103758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 909801896485978120) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892706439) (lf 3375457) (lf 1098976173398786098) (lf 13892706439)) (node (lf 1071961176664260750) (lf 864783492532666408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433491) (lf 909804096918732812) (lf 7852433491) (lf 7852433491)) (node (lf 13724918087124272316500) (lf 1044912086343516172) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 1116985074618228776) (lf 12282159239) (lf 12282159239)) (node (lf 1405189058262908968) (lf 1135002771931103278) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725718605901) (lf 127556167467056) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255332411) (lf 7674647256766074994708) (lf 8255332411) (lf 8255332411))) (node (node (lf 221199) (lf 1008908577555300368) (lf 221199) (lf 221199)) (node (lf 96718788228421268288176160) (lf 963875879145537600) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925283) (lf 127558314983528) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 909828284765110308) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 103361341259824) (lf 13355835527)) (node (lf 57728185999397) (lf 8855301932278463594524) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125265038) (lf 8855419057754612645974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 7674674271766769500168) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3260781) (lf 936849884811231288) (lf 1543675923)) (node (lf 32439284424723) (lf 8855364989270316662824) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443416725) (lf 801722103908155412) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040563618513108) (lf 7674647252368028483596) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 131948912148547) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 9150593962542034059310) (lf 16711688377) (lf 16711688377)) (node (lf 123709890978005) (lf 936857580520210502) (lf 123709890978005) (lf 123709890978005)) (node (lf 68726792364093) (lf 7748524305053594992660) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826967) (lf 119852807847952) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 9150548936441364922432) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8559919828922833928200) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 990906273405468708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597722763) (lf 3244363) (lf 1044949469739221040) (lf 9597722763)) (node (lf 1044936279962468488) (lf 8043744272225569259548) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192781) (lf 9298276037806919712880) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279994892218925104) (lf 8560181037701221892104) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1220629) (lf 3375481) (lf 8560280145480326545468) (lf 1220629)) (node (lf 12685090965) (lf 9298167911833444024360) (lf 12685090965) (lf 12685090965)) (node (lf 8120967255) (lf 81371108990996) (lf 8120967255) (lf 8120967255)) (node (lf 16577880247) (lf 936825695555420172) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129505521685) (lf 819747494782369808) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 8265096208204882935862) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 1044946171204288575) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 1098959680724369428) (lf 1056879) (lf 1056879))) (node (node (lf 303139) (lf 981902372551442448) (lf 303139) (lf 303139)) (node (lf 581641) (lf 1080977167783411788) (lf 581641) (lf 581641)) (node (lf 108807751488355205487820840) (lf 9002677715489687502856) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375377) (lf 945847186716229670) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 9002812839971183280166) (lf 155653)) (node (lf 1400995) (lf 1008926169741606928) (lf 1400995) (lf 1400995)) (node (lf 860169) (lf 1008922871206674508) (lf 860169) (lf 860169)) (node (lf 132506789388457) (lf 828737101985251336) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 3391821) (lf 115455969345584) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 9298140883638609985564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965201) (lf 105012487553032) (lf 7583965201) (lf 7583965201)) (node (lf 132507124957392) (lf 8560199052099731406856) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1243039678052057092) (lf 3187075) (lf 8560280150977884684358) (lf 1243039678052057092)) (node (lf 134153036562610) (lf 7822239238048180518958) (lf 134153036562610) (lf 134153036562610)) (node (lf 991329) (lf 12818186276) (lf 991329) (lf 991329)) (node (lf 8121147509) (lf 9003056020057410568204) (lf 8121147509) (lf 8121147509))) (node (node (lf 85837127537679366701088780) (lf 954855485616750608) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548475) (lf 8265123229802647207990) (lf 1548475) (lf 1548475)) (node (lf 1827031) (lf 122609103372362) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 936839987327189028) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3195173) (lf 990885382684278826) (lf 1335443)) (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140427) (lf 1117024657037197388) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943787) (lf 747672312182259720) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3391835) (lf 8560199075189475590194) (lf 1171471)) (node (lf 61026184060971) (lf 7084369471799921393704) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605092925651) (lf 1044940126038065160) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 6789068428839538032652) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 123156241842192) (lf 1098992666073202768) (lf 1237015)) (node (lf 135801968418983) (lf 8043645202929371578414) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 105014501408806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 846758097833033748) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730829) (lf 1116988373152940048) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 8855392020763685584954) (lf 516151) (lf 516151)) (node (lf 942183) (lf 115455969452114) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 127550328537124) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 909828284765110320) (lf 1543577607)) (node (lf 57727112241189) (lf 7822239228152575868956) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 8265123246295321624660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211051) (lf 74774038839304) (lf 7584211051) (lf 7584211051))) (node (node (lf 44531361882121) (lf 3514795) (lf 7748524324844804292664) (lf 44531361882121)) (node (lf 62125695688745) (lf 8265006128515753967656) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852499029) (lf 1004423672578670604) (lf 7852499029) (lf 7852499029)) (node (lf 139104664576213) (lf 801717702841729036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376969) (lf 1116988373152940067) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 8043735274921919152174) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 1004423675128807474) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 7674674278363839266836) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 927847081589604368) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 1135012667535753280) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258149) (lf 134155384815724) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 1098979471933243428) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 22541129293831) (lf 3350935) (lf 1044943972181000240) (lf 22541129293831)) (node (lf 57728185999369) (lf 963856087936237596) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434573) (lf 9298167937122211463254) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855513644349823500462) (lf 9002839845076273135624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3457393) (lf 8560280143281303289912) (lf 5570453523)) (node (lf 12282388627) (lf 9298113868637915480104) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 909808494965243924) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 7748461250260765179916) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 756690501989793808) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 7084387493895012302902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218709) (lf 1044943978019749958) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 9002920916466635718676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346525) (lf 954876376337989648) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 9298140903429819285568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 6272559592575707807752) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 1098993765584617508) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 8560136018197622521894) (lf 155659)) (node (lf 10773348921001831055364) (lf 1117015860944044048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385855918146) (lf 981902372551442508) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9150666052579048063144) (lf 936823494652755976) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 3457359) (lf 127550597431344) (lf 1155085)) (node (lf 12550758539) (lf 9298275991627431346204) (lf 12550758539) (lf 12550758539)) (node (lf 15034097870) (lf 1004393985495842824) (lf 15034097870) (lf 15034097870)) (node (lf 1990771) (lf 8560226073697495678984) (lf 1990771) (lf 1990771))) (node (node (lf 1220755) (lf 3416479) (lf 8560226109981379395658) (lf 1220755)) (node (lf 1499191) (lf 837765193303277614) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 120952655151140) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121131113) (lf 846758097832935444) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663781805736230924) (lf 1080956277062172688) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 7822284280641524072506) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095471648) (lf 990906273606893648) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105595) (lf 93461709930532) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 7453313361573549899818) (lf 1409359877)) (node (lf 127005875314855) (lf 9297915703657241051164) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458688525) (lf 8265096221399022469198) (lf 51132458688525) (lf 51132458688525)) (node (lf 1126030764498567338) (lf 7748398197666958622728) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301739535) (lf 3539291) (lf 8560226096787239862322) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 9150404808059149271080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089990970954121427) (lf 1098953083654496264) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9224480056519836713138) (lf 8559955859918876213260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044238822162438) (lf 85767007526940) (lf 1044956067077619804) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 105015977410608) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315186360) (lf 945837291111579668) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939724) (lf 100060658843664) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 9150548933142830039098) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1044956072647655516) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 909824986230177828) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 1044936275599491120) (lf 4765048839)) (node (lf 31338833174537) (lf 7822257242551085383708) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967751) (lf 8855446078252865290324) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 7748434226463977652232) (lf 7449927759) (lf 7449927759))) (node (node (lf 82208726765350394861289480) (lf 3260771) (lf 8117477220718175928376) (lf 82208726765350394861289480)) (node (lf 35737416572945) (lf 954855485617045544) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832804051) (lf 122604942622732) (lf 14832804051) (lf 14832804051)) (node (lf 16980582645) (lf 909804095509233676) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458889) (lf 1116998268757737507) (lf 12416458889) (lf 12416458889)) (node (lf 1581241) (lf 9298113871936450363438) (lf 1581241) (lf 1581241)) (node (lf 68725718556749) (lf 990893079265796152) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 828743702544842772) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 1008911876090232848) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 9150512907644345892928) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 6789032397843495747592) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 945864778902454308) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11342520453) (lf 3473729) (lf 945866977925742640) (lf 11342520453)) (node (lf 101716168335497) (lf 1116978477548535836) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 8855446081551400173658) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695729) (lf 8117414143935113560072) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 3424627) (lf 9003056044246666379320) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 9298122875837170237480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 945837291984273428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 9002839847275296391180) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 85767007469584) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 7822284278442500816950) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520916) (lf 1098987168514957382) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606975708) (lf 936830093601931284) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6510092321) (lf 1117005965339246608) (lf 6510092321) (lf 6510092321)) (node (lf 117661570228358) (lf 9150666030031676768320) (lf 117661570228358) (lf 117661570228358)) (node (lf 16577781927) (lf 6936642379230459625480) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 127550597431332) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 8560226090190170095654) (lf 1106053)) (node (lf 30239724216359) (lf 1135043453861691408) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 1135024762163740748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621449384) (lf 74774038741000) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 42333143965709) (lf 3195219) (lf 7674737345251296985138) (lf 42333143965709)) (node (lf 12617859212) (lf 7600842277067709333544) (lf 12617859212) (lf 12617859212)) (node (lf 16107962577) (lf 1004411577682149384) (lf 16107962577) (lf 16107962577)) (node (lf 7852679219) (lf 8560280116893024223240) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 3383707) (lf 9003056054142271029322) (lf 10537312389)) (node (lf 30239992635415) (lf 8264979110216524578862) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 7248535588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121032761) (lf 990873288056274964) (lf 8121032761) (lf 8121032761))) (node (node (lf 121508719730843) (lf 864786790262095888) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980123837) (lf 8855301948771138011194) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 114356457824336) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105535) (lf 97859890708516) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 8560235099588448108586) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 7822203199355556839452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 8855401038958056620110) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 828737101985349640) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 3293533) (lf 8560280139982768406578) (lf 11745222795)) (node (lf 131403384971431) (lf 8855274917277769089064) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970954113170) (lf 860278797688422412) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727597867093) (lf 828739301008506892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1761431) (lf 92364077555752) (lf 1761431) (lf 1761431)) (node (lf 66524816023607) (lf 1008901980485681198) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294605) (lf 115461539381296) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615723) (lf 1098959680723877908) (lf 8389615723) (lf 8389615723))) (node (node (lf 270359) (lf 864793387331960848) (lf 270359) (lf 270359)) (node (lf 96716463925156082222497824) (lf 9298276008120105762874) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 1098999263142862940) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 1098976173398310948) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 936852081955274800) (lf 11208302727)) (node (lf 26940786647049) (lf 7822284264148849655836) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297862) (lf 9298239993616737894484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 6936804508817045258248) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072136) (lf 3178861) (lf 7748569360841078079544) (lf 82209907429036952849072136)) (node (lf 11216124826914795094032) (lf 1080956277062467624) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916693) (lf 860278798225293332) (lf 14295916693) (lf 14295916693)) (node (lf 139104664461525) (lf 1044912086343614476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101165137297544) (lf 119857706909772) (lf 101165137297544) (lf 101165137297544)) (node (lf 2039993) (lf 9298122879135705120814) (lf 2039993) (lf 2039993)) (node (lf 105181121531399715726983244) (lf 990895278490615868) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727329366109) (lf 8117414150532183326740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826971) (lf 113254932774928) (lf 1826971) (lf 1826971)) (node (lf 1867908) (lf 9298113881832055013440) (lf 1867908) (lf 1867908)) (node (lf 7986815079) (lf 7674476113383164837896) (lf 7986815079) (lf 7986815079)) (node (lf 9482761497348356702400) (lf 990902974870536228) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2885787659) (lf 3162439) (lf 1098989367538040880) (lf 2885787659)) (node (lf 127555698237606) (lf 8855392004271011168284) (lf 127555698237606) (lf 127555698237606)) (node (lf 6510223437) (lf 9298276025712291807322) (lf 6510223437) (lf 6510223437)) (node (lf 111225344864161882050265136) (lf 7674737322161552801800) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161240211) (lf 3342709) (lf 8560226102284798001212) (lf 14161240211)) (node (lf 12685041813) (lf 9298140890235679752232) (lf 12685041813) (lf 12685041813)) (node (lf 712789) (lf 1044940126843371540) (lf 712789) (lf 712789)) (node (lf 16712130775) (lf 7748569336651822268428) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 1116978477548142608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 1008906378532192310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232471708) (lf 945866978798223434) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1139548161054572732) (lf 9003001981259928535060) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1581217) (lf 1080980466318344208) (lf 1581217) (lf 1581217)) (node (lf 663623) (lf 963883575726948428) (lf 663623) (lf 663623)) (node (lf 66528037642281) (lf 8117233999950018412552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260685) (lf 828753594659766310) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 9003056034351061729318) (lf 1138823)) (node (lf 56628003266567) (lf 7084306414808068325404) (lf 56628003266567) (lf 56628003266567)) (node (lf 119860593516682) (lf 1135026961187029068) (lf 119860593516682) (lf 119860593516682)) (node (lf 7315742795) (lf 7674593206973476683784) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474236461060) (lf 3342675) (lf 9002902918560800620594) (lf 9887797112474236461060)) (node (lf 1540236) (lf 8855220874082240544808) (lf 1540236) (lf 1540236)) (node (lf 102157552558725185994768402) (lf 945830694914506760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 9003056017858387312648) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408773) (lf 3506559) (lf 990906274479308880) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 864786791067549742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 945860936248999974) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 6789149498030877360148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719763613) (lf 963865983540641808) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091037) (lf 1008908577555447866) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 1004423677276291154) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 111055640854564) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 990889780730806320) (lf 10000375941)) (node (lf 1384489) (lf 9150368772665060474908) (lf 1384489) (lf 1384489)) (node (lf 12249124504285802504204) (lf 9150666037728258162766) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13429788193594314408012) (lf 936823494652854280) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892968591) (lf 3408225) (lf 7674692312553558081592) (lf 13892968591)) (node (lf 1071961176664227982) (lf 7600923341861002149928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933397) (lf 1004413776973873164) (lf 5704933397) (lf 5704933397)) (node (lf 13724936101522781798484) (lf 1098955282677268492) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642887) (lf 95662612267043) (lf 14429642887) (lf 14429642887)) (node (lf 1405189058732695592) (lf 7822347324439237607470) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 51133398229021) (lf 7248535600) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 8560090972305744085012) (lf 8255135803) (lf 8255135803))) (node (node (lf 778267) (lf 1080966172666970128) (lf 778267) (lf 778267)) (node (lf 96718788228421268019740704) (lf 981890277923455040) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1089999768121016482) (lf 1099005865245966440) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 8657969217) (lf 936849882931986468) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 1098981670956531760) (lf 11208417415)) (node (lf 57727112224777) (lf 9150449837458353291292) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 9150566962934502342742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 7748461248061741924360) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3309933) (lf 9002947957855609290808) (lf 1812111379)) (node (lf 63225878470707) (lf 9150512894450206359592) (lf 63225878470707) (lf 63225878470707)) (node (lf 1098999269653364884) (lf 1004400583371014164) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 8560090967907697573900) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 136347495530531) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 9298167915131978907694) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 1004417079401119814) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 8560181044298291658772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564815) (lf 123151745384464) (lf 1564815) (lf 1564815)) (node (lf 5839118407) (lf 9298122889031309770816) (lf 5839118407) (lf 5839118407)) (node (lf 6912794663) (lf 630578721870413832) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 1044949469739221028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10403029131) (lf 3260747) (lf 114356457701424) (lf 10403029131)) (node (lf 127555698237576) (lf 8265105201110486532124) (lf 127555698237576) (lf 127555698237576)) (node (lf 53331750395921) (lf 630578720997998600) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 891787500258377736) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46731190509587) (lf 3408249) (lf 1044938474891575356) (lf 46731190509587)) (node (lf 16443220153) (lf 9150666016837537234984) (lf 16443220153) (lf 16443220153)) (node (lf 991319) (lf 1098983322371915796) (lf 991319) (lf 991319)) (node (lf 16577781975) (lf 9002947933666353479692) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 837761893560287248) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 8855392018564662329398) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 1044946177043005514) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 91262686642212) (lf 1056863) (lf 1056863))) (node (node (lf 319523) (lf 1008923970718318608) (lf 319523) (lf 319523)) (node (lf 7047012361) (lf 1117005965339246668) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803303) (lf 747672307484622856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408145) (lf 990883183661023270) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 548869) (lf 3178773) (lf 6936804525309719674918) (lf 548869)) (node (lf 1466531) (lf 1080983764853276688) (lf 1466531) (lf 1466531)) (node (lf 1477237857751449608) (lf 1080980466318344268) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 136904835899561) (lf 846751500763168776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3457357) (lf 1044956066809086000) (lf 11476885643)) (node (lf 12550791339) (lf 9150593952646429409308) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 74773166325768) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541456) (lf 9002920909869565952008) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 1044943972449714246) (lf 10182981046450943836164)) (node (lf 134152768077972) (lf 8264961095818015064110) (lf 134152768077972) (lf 134152768077972)) (node (lf 1549304248956272724) (lf 111057050353700) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 66528440393785) (lf 747678904554389524) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736280084) (lf 963862685005709328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 9150593966940080570422) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 1098989367538212938) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 990883183660941348) (lf 974943) (lf 974943)))) (node (node (node (lf 729663413244969092) (lf 3227941) (lf 93465736511530) (lf 729663413244969092)) (node (lf 96218610196615) (lf 8264898035527627112476) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162635) (lf 1135039055815114828) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 9002758780282980319240) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3440987) (lf 9002920932959310135346) (lf 1140973579)) (node (lf 61026184060967) (lf 7822239234749645635624) (lf 61026184060967) (lf 61026184060967)) (node (lf 118211795902611) (lf 1044909887320743944) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 6936642381429482881036) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 136350381572112) (lf 8560280157574954451026) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 8265006131814288850990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 1098983323579875366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 891794094777827348) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6936696433977169445004) (lf 1135002771930857488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 9150539925943575281722) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1098993765584724050) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 7248150564) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 936849882931986480) (lf 2617319431)) (node (lf 31339370061863) (lf 9150404801462079504412) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912858300615) (lf 8855419056655101018196) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 1098953083654111240) (lf 7584211047) (lf 7584211047))) (node (node (lf 44533509398541) (lf 3539297) (lf 9002902921859335503928) (lf 44533509398541)) (node (lf 35737416622097) (lf 8855301938875533361192) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820693) (lf 1044912086343737356) (lf 6241820693) (lf 6241820693)) (node (lf 16980549875) (lf 828739301008605196) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805747849) (lf 1116988373153112110) (lf 10805747849) (lf 10805747849)) (node (lf 12416639145) (lf 8265096203806836424750) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057741) (lf 1044957721042681906) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 7748461254658811691028) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 954868679756480528) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 7822347334334842257472) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 5460866824533992112136) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 936852081955274788) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2751602697) (lf 3375425) (lf 108858899480624) (lf 2751602697)) (node (lf 89464347826474012186542088) (lf 981870486714155036) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 44535523155985) (lf 9150666042126304673878) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 7305757404690416893960) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3482023) (lf 990893080339775544) (lf 10134659219)) (node (lf 16308953267) (lf 8265105207707556298792) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 1004413777510744084) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 8117396131735627300876) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550643867) (lf 783712100156669968) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 837769591349788726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890928797) (lf 1044943972181205062) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067245789) (lf 7748569341049868779540) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830173) (lf 981897974504865808) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 8855446067257749012544) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 666607514862911496) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 1044956066809085988) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 7674737338654227218470) (lf 286739)) (node (lf 10773348921001831055364) (lf 1135030259721961488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99739700883462732043010058) (lf 1008923970718318668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080992019110461608) (lf 945830694041714696) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 15944059559947) (lf 3490127) (lf 1099005860212703280) (lf 15944059559947)) (node (lf 15772115115) (lf 6862972514117985091624) (lf 15772115115) (lf 15772115115)) (node (lf 16107839694) (lf 105012487651336) (lf 16107839694) (lf 16107839694)) (node (lf 7986913395) (lf 936823496532164616) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408787) (lf 3506557) (lf 9002947967751213940810) (lf 14295408787)) (node (lf 31339772796967) (lf 7600896323561772761134) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 122610311200804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077753) (lf 891794094777729044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 1116985074618007568) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 7896071256936496496698) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 1004423677142073424) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105591) (lf 801734195516096548) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 8117396148228301717546) (lf 2483101701)) (node (lf 100617059360903) (lf 6862972507520915324956) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 8855392031758801862734) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930667) (lf 765686710691774472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301723147) (lf 3178845) (lf 9002947954557074407474) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 7084387486198430908456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 981902380739747986) (lf 1099000913752653832) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007157) (lf 9002677717688710758412) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 89620667269148) (lf 9003056064037875679324) (lf 1237139)) (node (lf 9076653868811560468630) (lf 927837185985052718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 111057050353712) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410180968632) (lf 990873288056373268) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8117414155484147122316) (lf 954863182198259728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 8265123232001670463546) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1044956066809110620) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 936846584397053988) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79187223900077411688054791) (lf 3424567) (lf 101162317971504) (lf 79187223900077411688054791)) (node (lf 57728185999399) (lf 8264979100320919928860) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858267791) (lf 9150593983432754987092) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 8117369107938839773192) (lf 7449927727) (lf 7449927727))) (node (node (lf 82209907356971112272592904) (lf 3309923) (lf 8560199078488010473528) (lf 82209907356971112272592904)) (node (lf 62126769446953) (lf 963862685006004264) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206611) (lf 1098955282677751820) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 936825693676109836) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 828750302433935496) (lf 1116998268757762112) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711688377) (lf 8265105211006091182126) (lf 16711688377) (lf 16711688377)) (node (lf 51132995575837) (lf 990893079467360312) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846119099) (lf 7305757411287486660628) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 1080969471201902608) (lf 1269911) (lf 1269911)) (node (lf 15369674885) (lf 8265096213702441074752) (lf 15369674885) (lf 15369674885)) (node (lf 1908965) (lf 6936606350433440595976) (lf 1908965) (lf 1908965)) (node (lf 17248952545) (lf 1044943972181000228) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 92368171745412) (lf 3506497) (lf 990902974870536240) (lf 92368171745412)) (node (lf 128105521160359) (lf 1134992876326453276) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192783) (lf 9150593986731289870426) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 8560136001704948105224) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013723795) (lf 3178869) (lf 1098979471933669432) (lf 12013723795)) (node (lf 12685090995) (lf 8265123222106065813544) (lf 12685090995) (lf 12685090995)) (node (lf 1108007568553853078) (lf 1004418175557320724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113038991888536552793096246) (lf 7674737324360576057356) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12550627467) (lf 963856087935844368) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 8265006136212335362102) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008927827197329564) (lf 1099000917913403462) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609606975676) (lf 9002947938064399990804) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319069) (lf 1135020364117164048) (lf 1319069) (lf 1319069)) (node (lf 126457663250566) (lf 9298239982621621616704) (lf 126457663250566) (lf 126457663250566)) (node (lf 15503777959) (lf 7305577260705321746440) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 1099005860212703268) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 9002947947960004640806) (lf 1138821)) (node (lf 30239321546759) (lf 6420223628153316507676) (lf 30239321546759) (lf 30239321546759)) (node (lf 129207314800843) (lf 1008926169741606988) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1098953083654012936) (lf 1925227) (lf 1925227))) (node (node (lf 9887797105876965343236) (lf 3227987) (lf 7748524321546269409330) (lf 9887797105876965343236)) (node (lf 1540266) (lf 7822203205952626606120) (lf 1540266) (lf 1540266)) (node (lf 1728595) (lf 909801897895477256) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 990866692060708872) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286293) (lf 3408255) (lf 8560235120479169036368) (lf 1286293)) (node (lf 65424633159703) (lf 8855274920576303972398) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 134148203995172) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 1044916484390027284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 95662612267024) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980123837) (lf 9150449853951027707962) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714698912) (lf 122609506025552) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056439) (lf 101158828245028) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 8560280135584721895466) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 7895990175650529263644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625468941) (lf 9150548944137946316878) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630988) (lf 846751500763267080) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892706443) (lf 3342685) (lf 9003001997752602951730) (lf 13892706443)) (node (lf 855780147877691534) (lf 9150422822457658785832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 105012756086796) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 936825693676011532) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 1116985074618007587) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 1080959575597350958) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 120959097602096) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 7305712375291212873748) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 102259682131984) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241712) (lf 927847081589702720) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 1099000919389798492) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 846777889042399268) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3326265) (lf 990895278289027120) (lf 13355786375)) (node (lf 57727649128485) (lf 8043645193033766928412) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191291231262545068174) (lf 9298276022413756923988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 7305739390291907379208) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849055752) (lf 3195245) (lf 8117504242315940200504) (lf 82209907429036952849055752)) (node (lf 11216124835161333628944) (lf 1116985074618302504) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16443482325) (lf 105013292957716) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 76973062094860) (lf 16980549861) (lf 16980549861))) (node (node (lf 101165808402568) (lf 123156241842252) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953526441) (lf 8265123225404600696878) (lf 12953526441) (lf 12953526441)) (node (lf 105180088500219139439820828) (lf 909835982755938374) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68727329366077) (lf 8560136008302017871892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237135) (lf 116553870311440) (lf 1237135) (lf 1237135)) (node (lf 15302557828) (lf 8265105220901695832128) (lf 15302557828) (lf 15302557828)) (node (lf 7047274567) (lf 7748263089678137262088) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 1044946171204288548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033271307) (lf 3424585) (lf 945870276460675120) (lf 5033271307)) (node (lf 127554691580040) (lf 9150539909450900865052) (lf 127554691580040) (lf 127554691580040)) (node (lf 7583965261) (lf 9150666047623862812768) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991998988336) (lf 7748524298456525225992) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161436819) (lf 3252619) (lf 936852083834486844) (lf 14161436819)) (node (lf 16443220147) (lf 8855446054063609479208) (lf 16443220147) (lf 16443220147)) (node (lf 8120885333) (lf 1044916484390510612) (lf 8120885333) (lf 8120885333)) (node (lf 16712130743) (lf 8117504218126684389388) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 1134992876326060048) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1080963973643862070) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 990902975072010314) (lf 1826911) (lf 1826911)) (node (lf 1153060609204125884) (lf 1044916484659019796) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1843361) (lf 1117009263874179088) (lf 1843361) (lf 1843361)) (node (lf 7047094343) (lf 981897974504865868) (lf 7047094343) (lf 7047094343)) (node (lf 7584161833) (lf 8559955857719852957704) (lf 7584161833) (lf 7584161833)) (node (lf 3293453) (lf 846767993437683750) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1098969576329019430) (lf 1204359)) (node (lf 56628540137479) (lf 756690504405811228) (lf 56628540137479) (lf 56628540137479)) (node (lf 128656686538890) (lf 1080987063388209228) (lf 128656686538890) (lf 128656686538890)) (node (lf 7315742763) (lf 7748380183268449107976) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246859) (lf 3211609) (lf 7674755359649806499890) (lf 10537246859)) (node (lf 1433647) (lf 9150368779262130241576) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 1004418174752014344) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 1098953083654602760) (lf 16443662547) (lf 16443662547))) (node (node (lf 1745045) (lf 3539327) (lf 9003002014245277368400) (lf 1745045)) (node (lf 93696104730988573316399126) (lf 7600923345159537033262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 990896932522786854) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283577) (lf 8560036929110215540756) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914386137229) (lf 981880382318559248) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 1080966172667117626) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 1044950575089516626) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 114354578391076) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1155205) (lf 3359023) (lf 1044932977064558640) (lf 1155205)) (node (lf 26940786663461) (lf 9297942725255005323292) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 8265105231896812109908) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 945830694041813000) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9346855575561) (lf 3440993) (lf 8560136028093227171896) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 7822284270745919422504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 936825694683004940) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250566740) (lf 747674507178983436) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429905047) (lf 95662612439086) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 8265069182209072152622) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 134153237332016) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 9002812830075578630164) (lf 16980599027) (lf 16980599027))) (node (node (lf 778263) (lf 1116994970222805008) (lf 778263) (lf 778263)) (node (lf 869299194305118368) (lf 1008911876090331200) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 1099005860212703327) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 990893079265738788) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 936857579513495600) (lf 13355901063)) (node (lf 31339370061833) (lf 9298023790048298139676) (lf 31339370061833) (lf 31339370061833)) (node (lf 1712209) (lf 9298140915524447191126) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 8117396129536604045320) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3342701) (lf 8560235107285029503032) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 8265096200508301541416) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 1004406080929234964) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 9002812825677532119052) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107144219) (lf 136347495530563) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 945864779774967878) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 9002902902068126203924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 131948912148496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5839052807) (lf 8265123235300205346880) (lf 5839052807) (lf 5839052807)) (node (lf 16040927463) (lf 9002641686692668473352) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 114356457701412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476770955) (lf 3293515) (lf 1098992666072973360) (lf 11476770955)) (node (lf 1400875) (lf 8855401011470265925660) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 1004379691844468744) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314385) (lf 9002902895471056437256) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46731190509573) (lf 3424633) (lf 9003056046445689634876) (lf 46731190509573)) (node (lf 16443187349) (lf 9298239969427482083368) (lf 16443187349) (lf 16443187349)) (node (lf 794709) (lf 1099000914557960212) (lf 794709) (lf 794709)) (node (lf 16577781943) (lf 8560235083095773691916) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 864783491727163408) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 9150539923744552026166) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 1044946171204460618) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 828753594659684388) (lf 1007735) (lf 1007735))) (node (node (lf 352291) (lf 1080981565829988368) (lf 352291) (lf 352291)) (node (lf 860241) (lf 1135020364117164108) (lf 860241) (lf 860241)) (node (lf 132506789404841) (lf 765686706262540296) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440913) (lf 1044926379994775590) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p29039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d211dc203047508ce101823289e3161427844ef8b0a13ba276c58509d90c9e1d6832686570eb4195514f816a453a176c20705d90a46102829089d3161427444eb8b0a13aa1e0c3a907810efe1d483be8b3316042cc45298b0614a2292c5830a49149e2c185268b2f16042cb45958b02165292fc34924bd46062c29180a31b0eb48c65269807e4582933c04122c9207640e81c2906b240441a5247826a491c0a8484f9202213a8b5d16b05bd499632c8682a4c7202c47943f380c217bc1f95261817202d4013525f875a1bdc099832aa4bb15942cc525b9e5e415c0be8ed2a4b307941bc925782ba061a92ac1e7118e061c40cc873103112660b0873d0932144a929c74506e10f5e01d83d6a4a31794308524f8caa194c2de524d875a04cc19348ff920223fa306c5e50c1912c635584b0a497059404f81a6a4931f0c3b752478b0a20cc91a86fd09dd49160fb8152896303dc25852438c5616f2920c58103ee1f142cc437387560dca91fc1c5039e053a91ec1f70b3120f6432883ca47748bc91cc1ef039e06aa91bc0ed096548d602a8238895b160c2c284aca46717b42f487a8a4630a1c1b842df84020b7a917c1ef029d48b61658b2aa45729dc5d3837917a548a607684b0a44f2f0c5368379174146fe3e191be8fdf22e43f7516f8406179411a43c3875207d41ca83c2907f45bc41f522581560aba1bac3ab06e9488e1d5874506e906b60b381ac857b0ebc15e5221875207c41df521f85724876330865d0b79486e0ff807505050f1e3e983c6a43320dc3f85217a42e38d40628ec6a42f031c0658dcca42b1e5c3c6872ca4271ebc3af5211826a13b2907c1c5039e0542906c1ff00f20a0a905c1c5039e055a903c0e1006a130c8a8d183107345f4082480b9172202a406c865101920ce2f7915090030ea43e981f907851b9e24381eb0f7615e432583a701560d7c45d88c1122a239c40d883f122620044729207055e034c06a86770cf209fc2ec804700ea00ac30f85c1050620ec41c88b911ee1f844658833002616a411181270dce070c3c5815b0e620dd2904c7d303f20f12903c64b074e0b2c05582aca40b1ecc1dc52038af21eec243858c832f027c0cb8059004d48062e3802f232d47fe03a91a8a3fb171c3ab863ea3f7172430f81ff00ea466c14091f9906e208a8fbc6950992037c08282df23eb212440347238e361c8c3d451f3899204128f8c079050147be144828b08412126482884882b30b14167899482ab05540e38158a3db03dc25a431b874a0c6a8f5c05b017a0fca8f4c32122a1479e43391e5922a20fa8f1cf0904863c6a8f0c5790b1a06148efc8bd1027243440951dd826a055a8edc7bb0af2192422291d98cf2475e8b788888e7f1d0439f85bc9ff33e7c7fc82431c7908de1018236a3ab020420f5151840645428e9c3a9078d47460dd80d2a39f057c28a51cd8c960b1433c44598b0e02f422c51cb810210828e4c6270b7947162bc81ed238a16348e3c86f1187231446151c583da0ef28e1c73d02c20d928e0c3ab0e9a46fe32987a8a37b16042b38598a377160c1d5874f0f5146e602083d483631b2c3b841af835e07140d851a18b52468431f420f8b8a083a8dbc8250fdb241c3f651b58cb21a1a8d9c1770ae546c628487510ae51cbe0fd8823041d1cae397878f0e5546be3e1876ca35b236441351ab8eaa10dc31f51a9805610d40628096a34f095c10651a58b560fba8d1c5a92343235448288c8a33f1d5426586bca33b12dc082519b83f600cc10851998c3a18ea8cbc1fb0421465630f863aa32707bc0a95191905e235246cc8f711b1463e3ab86bca31b1c0409f832aa317199c247487990f224144115189802e0f528c3c1470282077a8c2c4c301c2041a8c1c5cb04214606380813f09d945fe083917d905220264708808a2f71c6438e87a8a2f300fc1ea517782fe10dc04e468b8cae1a1a320c659057918f631485bc8b3716042cd459f8c82167c31e46858d0a1e4434551758c3a10ac31f40e98c56022c20f40e781d2039c0ef516b9092241447744598cc6116289dc44707aa16b420f42bb875e0aea3bbc5870cc611720cbc18f032e027c0ef80e722751dd63ba878d0eed44ee10180a3004e063c0cb913a800f001c001916aa2e7161c22c51718f1619e4489916f922a238a43ac90510f11f663ec8874910f239c4434f918c3e18747c84837920a20da468c61f22cd215e09a81de8fcf1f9c42b489990a20cea3efc7df11311f6e3ed88d0a2db1c3476c516b8c3a10428b4c87b11ee225a8b3c8d50c7d20c64838830a2cb17448b1c4db07b145862e783d4856f0ebc15b487f805e00ac014916107a91f8e3f1887ea2c3173c75d482f920a20ba8afc8f710714576460915b91ce20028acc139027a009a8abc13b026e009a8aac131025e009a1e2c3a90789454e05582c701a94546030823887770e841dd514f8f2a1e4414482baa29b27dc4f984fb13e1452e0f7813302ad45260b28169084108360fd820ca28f1e543c6816706e5451616482d31325450e8a1866f0cd641628a1d05b0ce243f28a0d14108ee12042358bf8a28344fc60f848313bd44fe23a847908c227a289ec059227701740ef513985920b4c4d25137807e0f62750d135226e00ac0178ea0a26f44d46f080331b8d44d60168031006a3722899c1ed0771) (ReplayFast.packedGroup 6 0x2b406951db8c6a476a983c7cf0b354c0e3e191b4878b4c1c14383c5038a0724981533b8f324b3a99cc10b034d4a9e3e292a6a66f09fc97fc15d25fd4cd60b18165004d4cce09a84eea5ff0df497f47eba2b61faa998c8a5111549de2fb806724ed4cbe1ed8444a65b1e3c3cb8772a6571fe446f53298f8a1d143b953278df21ea2992c40b2647194422146a58d4a1ea2990c1f10fa20f1298fd14908b94c160b39304a63b1f8c407531b83de055a98cc4a30a4a1e5c27653178fae4c564119196a3b702ac32591daa62705741bc8188a6230dfc3d983baa61f078c98586eb86fa1baa986c0ab058e034a985c54b26131ec42c65307850e1e343c8837503a24b3a8e6c8c111ca456c45d91e505a202ac32591cd1216094406a46e785961b9a982c28726074b3c3cc8374a603057497fc73906cd4bf62e883d890af161442b52fb8f664be61dd92f78ec24bd64768868a5e704540858026a5e3089419681d70c814bbe3e992de8cf702940dd867aa5db128c90852eb807e0f4a974c1bb25a14b9e0eb814ea5cb15742cc52e38e7a102c28a52e18e9e14a296fc1f506ae474a96ec5290a4e128c2ba46eb8e7205741d1854b0f62079c2bc88bb117a216440988ed06ce0d940c381890ec21d7c8cf80750c3e1a5406f80950c76235441b884910360a0416f86eb0c9e208296dc48705a64a7a96cc13306554a6e324929aa5af0b1c05592d0a5ab0a64969c03d01454b461dd92a901a54b3e14382baa59b1d84965c81912214b260b08514a58f07240eb8150a58b04cc19652c380aa08da923d2470b1947468e88188a583179411b52bfa5520eea95ec64908854aee03380d4a57317bc1f852b782be14fc95ac7370a294ace8d6863ea543079c95052b183de04640d4467b86ce09fc15d46758cf61dec33a52af83ce1632956c1e525571ef41dd52a9900621ba953c56925214a963df83baa54705fc79852a1a406477c0c4529f8f7e0eec8e3d1c70b194a760998152a53702b4221529991ca19e294bc18923be163294ac3dd08894a4e43888eaa52307cc2cc528fa40a01ba946c6490cf14a2e2c69289918623a2943d1cf01a94a1632c82baa507198c15d52818ca20aba93fc5e30c2149f613f927b811a0a6293cc5cf07a149de06a91cf0cf149d68ad8814a4e71cdc289525d83ae055a923c76111da22f2918d20322ba0352912c2511f490f1e1d483c6a43f043c0a9520783e2474a902c05100a6077a8fbc7e1101d47ce0fa91d2a3e303ec0a751e18386232a8edc0d30cee473e40288ea91ef1cdc47b51c5815a03528dfc6570d1146ae32c82b8a34f218c463519f8ebe171c3b046e787561b9a0cbc03d032d460e1019246a2ef0ebc90f5153840247da899c1e723c1247e01691f2923b00c48bb491b8b8e467a48cc5cb231d245e2e391aa922b0e848e2491388de476a486c58124b912662bd84988e831d048df490b874e4892483c3af246105661688158920b0e84902490183f6481a47cc62123e123de2bd91ce91e300d48c148e78b96465a107c1fb041d231601b806e83631f040d848b98b8a469a104c1fb04110ef61d083bc855b0e9c156428383fe0a0a142c1ff05090a060ff8280882b0f2c20a48ab83d2454a2c6c5790b190c761d2831c844707f4111422183fa0882157c3a7055d0aae1d382aa88230f2c208431f874a0c7a18cc3a506310d8e1d1836285630e9c158420b83f6082a170c20105c121ce1d0913287730e841dc43b787420eda1dac3a10769127e1e6849e87cb0f241f2449b879a126a24ec3cd093914462bd85108a2b15ec28a44438afe110a287c57b0a1d21c6439887090c721cc431480590e620120e1c8c50385205e4628816911f23144474865918a22aa401c8c51005004e4328012905b219441647f990ca1fe2425c865109504b645c812c8fc322e43f048b5917222d2450c8b911411fde45c87f6913722e444d47e591ce1f92472c8e711c92236473888c9087239c421469992021a6243bc90110ed23b6486890a914b24344524885921a221242dc90d10b5208648a88208fd324543f448a3922a228a444c9151111216648a8858909b245442648e191c223c2459c8e1116521564708854916323dc458487b91ee21ea423c8f7108d1fce47b87f2913f241c44f4853920e214a40dc90510351f5e48287d691272414449478b92361e2a467c91f0f15233648b878a919724743c548c992321e2a410c9130f151bbe47c86ee8d3323b434c45a9919a16a240fc8cb0b51206e46485a8901f233c2d441c39042070a3f5c81f03851fa640d81c2825b203c096404f8fd2013a3f2c7eb009d004e3f280128fc31f8400947dd8fba004a3ebc7d7002508460fd85c7042149c602084d907b10d861d1836086cb0e8c1b2436787460d9a289c57b0a2511162bf8444881f0f2c20744138796104a206c3cb081912861e684a0a4a70eac92943c783f20f1a91ec581247948d61019234a42316149085243840a490a937c34d078547a62f791e8a40707ac901520d8c4248328f6c6ab23d949b62e4919aa37b07cc8de526b80ae46928e1c3a3238519061d7864085730ebc15c42bf875e0afa22ec58708b9148e2c1852288af161c22b44558b0e115222dc58708b50ca61d68328865b0eb4196432f875a0cba1b8c3ab06e10dbe1d5836e8473080c11c42358406)) (q (ReplayFast.packedGroup 6 0x3d2aa3fd47f07e2137ca429483290244c2a42d4811e09520e07094811fde20e641c926ca90303843499455093d51fea3f8fcf12024422a3fc0e109c20fec74e8e130d2607ec24f947d9a3a23c2a3dc13509d551e625e84bb1ef151de3cb878f28eb1b5c3b754738112022c1ba538d8e024e32a38c5ad0b56111c1f7838f803a107a0d6c38f035951be146816f06dd20c64188824a8db0b7c4248822842f07f410b821923ed51ae98887e910cd51a60f29342a8cf039434b84a0a8cb0c3c19d546381be20e2a30c8711205517e47088daa8bb1ee41de53f181be4fc2a2dc3ab075a0ea4a2cca4316d60de45b354578b4a0b7aa2ac89d101a0412a29c1a5014551464178220a89f12f4082544d87320c2aa25c0190046028aa24c33103b2072c0a9518f89861a4c8c7544785ee0a5aa22c0810145510e38786ba922f187c48b5441841650fe8d6863aa87b0b2c31d47ed8fda2094104543b83b2072c0ab409181221f5aa1cc7db0bf550de07582ec9acb0b4c1658b2096ff0ccc5bf4d2380fe0a42680c075012d3296315808b05213246213863a8d1b1a3469185cf075e0eb42d5823b00aa340464883fb080a3592648cc9107f23292310c621082150d616982cb163950ce00c83d8a86313342cc542f9386265c16489dea85b16cc20f542b802a0f52691cd2307a950a606f8d2524c6247a692c5c31a49509e017820ea84b047c0a854178b960832a02c57f0166070a691c0410076348a8c5c5c501be4f9a693c43f2315349634a94069a4707640e581509a3f208c41587d7101602440834d1d913620aa68cc2ed060d34061d683af19ab17bc030823a996b17248cb91ad22e91a3668e8cd50d1a348c645c5cf23711a3668085c5191620a447094171a3e347466a92671a4e1a342629404991734046458cb524da3492645cd1d19aa499c693868d1a0249a469185c5282e347c262870d0d7623d44168d19005e322ca11c11f2695508600e80a29a3334042e28d190419507e99f8186a83b173c938541b80ee20ac3fb809aa833111c07454179a3a3354a08c04109b20f4aa04c04107a5347668e94112811505602b83f0a82701e43108412a8233474a07c4b7281b17441e853d380ee026a68ecd1d1a0200d441c8d01006a465c2df93d9191634049e993c2a81717449ec54098992349aa03c70d09921aeaa02c70d0d75346e2e88d1aa80707640e5814ea803135c1e84d1b89ae44da346c6950d1a346a68ec0e101be34749fe8d1aa7ff00d408253fd87560eb49fdc0f70d560bb29fcc5cf27b14fde2e791368d1b0eac1d6868d0d260bb407b8d1ca7eb1c4435d53f391b218e29f8d26302094fbe08292630d754fb62e0866d0c754cae995809a8fe71fcc41353eb806a04148be820ea7d300d49f3c10522fa08329f2c5e307e14f8e34b80e5093d4f863ca87a30e514f7e8cb93dd8d764f6e4708828a7b300ec1ea53d78ba20f5a9eac6950d75346612b8d18a7a7095468c53d18b9e0f5a9e7c11f02a54f3602a8232a6df192c9b7530789124c1a9e5c3a30e722082968c7bd03d20b4c96853c9840a080c15c53c78fa24b7a354c7c90c121a0a352c6a90d494f1639c8760a6ab009c9309354a78700d410453c1812a078c0c453bf8ba245e29dec2bb057a0a2c11485bca77707dc09a85990f1e13ba9dcc64b090a0b2c33c53b7839e14a2991c0b326454ed609a8150a76748449d8c78f0f3e1a0a1dfc1f5077d46de8db820ca75f05cc3a78524a75b1f043658728a7571f2c39453a9a5520ef29d3c15d274b1ce41b253a3871a488a9d0c7b10a6216329cfc7cb091e166a9cec6ed02560c729cac35927294e6e2a58188a59b154c9665399a11a3a6c12a8feca72f09647d253958f9a474a966c37d25994e4e9c993951f820954826539584c609747cb53939c6a398412b8e04a2af455c01382e506554e462f98b00a51b17d4946538f8a0a13e462e853118d54e3609f84f081e303d407881dea71712a42b85301956a2bfc9808a28950b151c2a4852f15094e2625184e8a70f2b645589301143d4e162a385490a8229e29c1c167070e069a9c0c1f30ace165a63bc3ab02ce077a2b4c56918ed4dfe33180bd08b54d7e095935ea6fb216c43452a583da4a92964c73d259130f62408569984a118c61e41ad8ad207cc0d6461583c61ebc04a91da8c27184c2d58614a3a3078c401881723a14dee04a81e308fa4c2c9bcd15d01a547be3319283017a0af48f7822704520fc422e422f817208bc15e410f821e047401347eb8fd6034a9bbc4a309d94dd60238222a6cb198c9b253738fa616629b8c7370ec14dbe1658676a6db4d5c0c34a87a6da2a1c2a98c20a6db152c2a38a6ca6d722344605369827e13ba923c7b1248d4d9e93082bc8cf7190c33d5365817a0af29b1c16703554d8625480f8a6bf1bb418d535da6ba055c0aa811d22a94d76035806d243f455490f8026a6b705b40ef534f8f1e1e449a75359a59606229abc81710c1210642d8840a59b057439c92cd03114d5614482baa6a30d9c9a88514a6a70e8c42c87e906ca049416c832aa6a32194430531d888a110c2eb931d08254d3e11282bd03ae0cb21e2c38307894d361439283817a4a0a13dc2130be209ea9a5c03b07a54d262f583f0a68f204c0c4529f83da4a7a9a2c8a511794d0e1dd934183124cfe40b886ea67b) (ReplayFast.packedGroup 6 0x18ac21153159866138498a8d68a5330b4c94c53438b0a160c8f653158b0a160c2c383eb07da16cc00e8422a5f30414931d2630d794ba609181aaa57310b40bf8a64a3eb47d424092b8a4371e6c3c981a324ce1dba6c9d21b0b1930ce6198c358f4a1e4c3414c33986a16042c2858725d230cc60784651b254ba661a84810b02161c6c94c358b0216142c38c61186a30442318d938916364a95cc5870b0a30d42c0846918c14a663de864903d211cc944d19d0779486e9448678a3eb16042c28587186611ac63051d38f7a0eda8ced29910d9457e97a875ea2a300542d583d49bff16142c18dfe9c5f1a7c2564e2b834e15ba6ffc0ed095d37c602b83ec9bcb154c23f809503c61ebc1bf82d325d24d0a6f1c74f02e60dd2640c7b30e6e4be241dc1f506b6474a40fc20304e91f9603092b88fc7134c1eb46e18f921cb2058c3470659013e06f8695020a47d4170400f809e5254a43800f007601046f080e10d2612dc00b80151c2a02c444d87e30942127c28484df0842382c20884e1087e522a058c03b008237840708693096e00a4479821d1c26515424f80b109c2178c704421d8b86501a027c029009e5254a4384b7043a193e0fd915087c70134110421d809e52542e58693290e12dc01d8041005200548cb88231052224c470849f0d76137c270870d1bde4f946fb40e38bca4f9a027d495290e010401d80e10b961a4c25b8029232e20a447086bd009e1d5c6fc404f896e1a4c2e58029008200ec07091971052238435d804f0e2237aa027c041007603840728de905de37b2007d4950d26521c25b8c91007601040148015079a185c2d9804f01c6003c0708de11be2172c4738823105221d440d88e10d761c0c38687111bee37ac308826f1bc617746f783ef087e10446fc40e3a90e52540278693096e00ec0208029002a038c6f08df103f6172c03b93150b66185c1e6889310361f5c24f84df07c65222071d495290e24042d98693096e00a4a2a80b1896e00ec00a883b093d013e30b8693096e00ec0208029002a0f343158e2b05b2038c6f08e151bfe03842e381ff00ea521440f921b050202c4027881a816300ec020919d1bc1013e1e688930fae128424f8129016208741f191c310b6013a071ce2b05b200a4020803b096e18ac30b8693079a07ec2e587e5232e038407188231052320c6408df91bca20dc40d88e1123247ec90d86bd0d76193c39c87ad0dc2233442d83649c5700ec020915f0fca03940708de88fcb12dc2e58015005200ec349862b232e20a447086bb0d7a1eb40fd8617079a208c40d88930b66128424f857b09be1cdc1f88e2f0fca138471547e58dd207ec03a91fb0fae0e9c3278129016208741f187e50f1538be7178e7d00ea0f8c3eb515f802a00a4020803b096e18ac2d986170d260f346f08e151bfe380c07085c703fe01d440f8281053e20ec24f889d0fbe212c00985a905be0874186823b1bf920ee26f84e1292d207e2d98617079a20ec8af889b0fc2207c24f84df07c6525e1f88e08a92b00ec01480411bf6038470b9487096e20e474f519d8052201c8ce54938bc60fba3fac8090fe9523ea478106a92345fc936548f894252364498806a9170fb4704548987e237baa40c4970a565202a43cc9107a1520e2c48574a903148c285842d180551fe0be917f232d51e63158420a84f20b49364c91807e00ec0208029002e17441e785cf07be12f464851b3873e0a72693c2631f5118ee30e842f0822349c31d51a985320a741c282909beb01dc217809699233244a3c4d1f84aa3cc2648cc91097637ea648c5ad0b7e324468f84bb1eca107c1fe8f5f088e100c7b74dc98ada05a42ba4d1f9a3e12ec7bd4dc784ba509a68fcd1f09763c6268fc42f0c3a01dc12e820d104620ac41388750fee236420884132352026c31d863f087e142429b81770cce1d4424785731ed1324625d8eae92a318743358c9087bf00a400b947f07be10144a8441180ee187420849518b5a16fc6fc8de11bf6371c349926d104620ac41488930fee238435e86bb12321d443aa870f1bda37d46f582ef1bd2519c28484210ae637c40bb8077085e026a1efc5ad0b7e16ac0148017002a038468f8693290246cc70a8dc907be224c477948287bf0f3424f84a109be14241f884211c12382c2eb80770c3a10bc4a883df23ed46ce34980e1079a07eca438ddd28fa127c25084df0a120fc42108dd11ba6175c30e850b0b52376447088090d7a46143a891b2a8fb07eca3e548783f651f4a43869301c2127c26f83f109c239f2a43c69324da20a44709406a90316fc349948111e6501aa40c0e1290152168c7817d11e6202c8c254838d26501aa40c80b123d4f9e19082389d0f203448f4d1f8b7e00a468f8ddf01c23af412e93e69a3f03842df80291a3e3fc474f825d27ce3fc268fc0e10b5a16fc2d58029002e00542028e1724da208c41588271126202c46c810702ee05fc74c8d1f1ca6519c28484210ae63a1c3a8861d085e18fa68fc0e11c2e49b4415880b020e05fc74c817d1ce605dc411889303f60f341778e6504b6347c1cd85730a12127426f83df07e239fa208c42f0821347e68f8acd053a0bbc13e547f8b7e16ac014801528fe3ddc7bc8f171d5a520426f83f109c23d72a40c69324da208c414889311c2127c35d891901ca1c447ab8f3d05de))) (q (q (ReplayFast.packedGroup 6 0x52729f9d45110454dc69f98826a2bb457406743e38bba0f8a680c1e506fe241243cc8a510d11fce0198d010fe608320d9c15f26b24dc20c6c8790825062e0c581b3031947ae3cc879128e90fce1f991eb056d535e1f780b9056d5356a6580610cc644faa69c369060d53466298bd1066a2df2a67c33716e12aae56383351555091e13082471f11533602e8238a997018411b54c99bfa092c70954bb816a52eaa5cc7990f2252e2a5fc7910f3e1cb2338c6710cde52fa338cfed0ce23f7aa63c44d00c20fbaa62c86b109e4e72a61c48f298307dc2cd54bf8cda3f72a5ec7111fdd06d647d8903109a21c418e81b5077152ee03f82b6a97315943b654b78cc61242a5ac7910f3e1c92a59c11f061552c611280b0813b1fdc6fa4099813a000c04c54af82ce0dcaa56c05707dd0b8634a80df05c152ae083800d013552a606f8dc0a7cf16bc2d5832127ce007c17654a782c603e20cbc203032d4dce0179372a8831724a2054918066524241cc03310714d569e49354a77b48749de54438b86510a25cc5c7097151fe019947ea31700d48c5539b83ce4e6a30ac47f0c294b5e0f492d6a4f707ac93d54a580660832a51c035041925462e08950a80b0e9ca02532581664c92982c38b26094b8e0b092e2a61b07a498652db83d64b6a9cbc13b272d14e62a78538816304cc05847e38ba21f8a9d3c37d274d4c460f29310a617079c98554a183ee477247cc1ff11f123c60fd88f090e71efc439526f8f8e49ba67cc4c319f1527e9c9825304c2384aa4ec0750c3e0a02a4dc51708414da63809368a933177c2f087a8a8cb0904a32431b8dca0c6aa4bc2871bc54dae03f807b05751c16382875e888b16349b58444a91705a4292548183e6165aa27c79f0f321ab49275407839e071c0d4513f8bce0fba5fcc05b03bd11a689f846913ba11b45fc4469890611a44ea53a3a746120c240847513bd4e8e9d18a0b08ee27729d1c48508f2307a9cbc22b06594de612f8265272d08862ec8220a6e7090c8dbd1b700d1323e3468243047e323a9adc8b1112d4c5632d85bca6271e648b9527b859602ac2439379240524563df8914a43702b42398649088907e60fc9372a3f3022428f8420a337160c9ad483b8f9a20ea8c2c6d30e5545ae1aa81529c5f079c0c34e2b83ce06226ffc1e526251106213844117f533e601a8cf89b831a5416f4c498ba24f649338c489b77224c24f4db189c24f8a6d1c53f14f936062e884d707b1323606f869522d63492619c1fb11e247e447c456d850e4e8a256cc33191a12dc2d784ad0ba236049a5856c991b12dc1eb84b7186616142c18c8d0ada50cc257456d87fa327c261856d195d36066c08db7098636726c0c4cb098236a2646c4b7191a38bc26384c91b6d323626384bd1b3930ce6198405191935a62e891369ab345f49ff4c33a92a0ffc6ae85f11865351e01b8d2180fe028a67fc20d105633be4058ceb81c2513a673c4c30d75338e15d823a992b03849ff459d8b3a1694a214c8d8b0a161c64a83f319191ade38686b698eb14bc63a456f8eaa30a226dc819119d12e63aa86b6884712e4211927a897312e426d84d90ade1e6c3c994071a8e1dba2b7c5810b0615ba45cc0331171337e5ca82cb161515be0d1856e99bb21d42084cd38bb2011c128822097eb13446ff44db8972339c26d8c3317e915b62c0858309ae15b46a34c338f4a1e4c2c0858718652fd66758429088216042c2858717ea2fe42708cef09e613345f94c998b0a161ca1583ec9893076c0e6815089b7338c0ed81cd292a054225cc08d039a075426d84b919e6339c0d4842d19fe08043c985810f421c943868cdf14da14cc61044b989b6334c64c8cdd085a522c3c987a10b061c946908d590a1612e46244d599b5213146044d218b02337c61081190a6629b266fc5831835337666984db193210b4a4582010e1a16042c18da90a16305c2c2858309f6303264cc201080a0fe464c94951ab1334e1008405194652541fc8d6294e334841f98d6289b7136c9338a708a7316042c1853919a529c6717808d039a07542c18cf319ce06a4677850b19ba12e45384cdd99ce33cc7178cef0a1610b43cd94810b02160c669c545182d136e10084db19e6339c03b842d096e368c4498cd30066360441587f70136060c66f84d305ee33bc6b48cdc9b47208c6698d818b8a466a6b4c50b28cd351e68d8581039a07542c192671c5515b63b5856c99f31a4c931918498671a0c24547dd8b5a4f621f0c7dd10f61042100c5810b0630cc100856d0ade486c1f04c4b8f361e4c2c085830ada15bc0d2876e840330cc1008da3292e37046dd93151b021e6c3c985831b621db425f850b0eaa312a619c2011b46525c6e08dbb262a3604619879b0f2616043d085830e4a0f8426c8db10eda142c3aa8c7509f631c21f0c2011b4630cc0ed81cd02a21384a4a8d68840336eca4b8dc10b8e4c546c0861d079630cc0ed8585039a160c8f6948b1a8e33e4100869501be526425b84cd1b620544215891b292a23bc4798d6910ea206c40583e1000e0412a4cc5830b0a12bc25685af2865525ea4b8da309a638baa4bcc3303b607342708d69292a499c0a854958b0a161c6f8548b89aa37faa44c35102a54c5698a8da3290b16142c18587083a106c01185b90969501e2c085830ad9108e2c185870116) (ReplayFast.packedGroup 6 0x4bfc4308859102e223c4848dff26464f1421789dc89c71ce43d985792ade0c5e2c688bb117a231c9e588ed10e21d7c3838872825b190c3cf8969137626e44c9930b016622ec46391e510e20ac44398213066a02c44d4404b8f660e84ab3897513da2694ab489bf0af255bc97f815d01661ce4430885f10b2216c40b9405108624244668e2f01b60ac43af85db062e138c025868f025a1bba18ac79125be190c3cf897717fe283c4e989a713de27040f3815d0af20e84059831510ce21cc19a89b30162210496c43158c861e7c8f288590fd20ac41b08213062a02c44d9522d8f224b7c91652918abe4a4294bc0950a924a5a5a0cee30186396a4f6c9ed16820b1c5e64bffab2228525f5c47d08e22ffa111c04d0445253e5f582c716b9251e6528298928b2514acc930a928b253c1638947128a1bac58c494f929a253c3758b96971f216499b481faa9625ac1be89b485cf13f45c740218042207c0fb82e72a71207e010881eab5714eca7a55638f72558aab5c0ad01562cfa583cb6f058e2c1aab3d56b141952be01b80a296af149c5ab46d5a95e2f12362c5650daa1b14927554b86f60dfc4b4553980421e4496f9567169e07dc40fc79f06a254fc40f952f006e04cca9c954aab4f3594ad38bd0ab5355ec1638b60ab4f0b1c5a455a58aa62772ad0d5a1138d568e86c870d21b956864fa82c91335567e1c28374972320849e5873717212cbe23e8471165e0b1c5db559d8a8e28caab3c5052acd55ceab989d2aa5f09f413a80552a5d566e13e827500d608eaab3c0210b121e4496f913905cf1e7c1a8953f04ea207c035952f05ce195c927848d2acd566623e847117f9565e5e19595858e2ce2ac9ca5d058e28f28aed15d0b1956465b182c717e1550e3cc95432af2493a93ad275019d563e8aa8156ab1b0b244b3558b88da2edaac4c27102ad561e07b84b2ab0b15743b640218f224b7c010557d8266553a691cd21052d199607d83068043199433e879129820082332c3510f3e199432d958501624b64abe82711a460a5c17a8154ab0b0d44aa385df0c161994ac185af0f4e1e94a10944b047609cc01b80a3016e01fc03e8297230e34661c28d18ab070e6408b830aab03296cabfc2cb146155f63cc879f070a54a6171952906e555ee5f782cb165955e61cd91eaaaef1ec42225575966e0b1c5e05573934e0b245095571854230caab6d333089a166a5a9cb1d0c6a2cb2493cb53124e26725a7d56d169d2d4e5a982cb058e2f62ab6d57305a655c25a9cb2305a62d425a7d56d1415249e4e482c913fd00869168605124e2d4c282850309fa2d3c1638bcf00422f5a5a7cb4f00422d1a5a9c5050a0613f44f9802113f9249e916892716a655ae5ad82c717d12d4e27f84f916a60b1c5e9802117b5249e3cf8927141a13e492784ff140212944fb522da27248b4ab585052ae72f9c1638b58aad70b4c1658505164d48b69168505141548b6282956ca27355ac89c8bed058e2d7a89cd139245955aeab58a10aae30b2c593556f83da53daab6c9a105922732ab5d13913a1508600a94208d8b1e643c886c4aad3283450a854b12e94ce61cc9338aacf1814342556587360a72ab1c7ad17d555861c282e328dd557e1cc829caabb1ef41dc5549865609b41974c75810e5522543cc75150d556e3dc83b8aab329645c9837d17d531e61bd8a4a950f2a1c63c4c75950e30a45438c74aaaf1b643b850f7a1ee19b487a5551aaa214a2923c635248d55563db87b917cd554e2998be2aaa3149c2548574aa9f0174a97554d8c6a2f0aaa5d39722ad55263128290aa8f1734a8655458bce0faaaa1c39b0d8e4922aa0c205053154fe1a8827c8ccb1e9c3cc87a50f225264a8685ad0cc954f62a9853f182d54be3d387990f4a1e44a97553b8c46107aa9cc7a70f4a54de03e807b03bd54d602d83eeaa671524566553195f213e4575552fa46608eaa96c4fd164513c632a86570f3e0d44a8444ab895613c25a9cb5300422d2aa95c1ef022e0d4491d81ab00da01ac0b18165004e081c1815529839e0caa904c3812411210610982d9056221041b054af8a7e2ef2175c38705d652baa93c34f078d549670e82551f09531e2f394c68043195432b879f094a04d4277924f00420fbaa91c34d078d54861a182e6aa3f0cac194813b046d53ce2a894f2aa3b0d440aa551b86a25412a8cc3530da64eaaa8bc6cd0e511b16362876caa2b156c2cc416782ce0e1ca89c2e306e5544610182070651543e2a893a706fa05749b6550d8bbe182a98ac65f2629542e1a986c32755542699994ad2941541e1a894a0aa0b047c0aa550389da13a409e83ee87870d2c1e1550186864b62a7fc3550e510b9e17392d8894b1294908549fa93e097c9c954fd8a062f3aa7dc35d0dc153e635a875ea9ef079c4b554f5a5c64cc69989324a9e71d7c965d2cb030d53c612b823f1c454056a788fdd047e4052a78c25704963e12a5cc263049209547c446d58daa52e2a77d4ef166a119c59f54ef88e211f459754ed891a1a12a75c2e3231953a612a8f16a6430e4c99054e7a246095c7f054e5869a47ca92ad2550b19538e3db8afc88af015c22b54e1838a1492a6fc34104e93a36746826304ae3832746cfdd04aa3a32a6ec5051589471e3df91c710e5536e0b9816b096553661fd9106a8eb04fc1965451906e)) (q (ReplayFast.packedGroup 6 0x184aabdd57b05a60b244bc557b95220b2c4bf55778fca0af43319544822b045408583af24c2077c0b292f2aadf4f24013926100aa0af2ab6cac9131e0b4c57e500b847e094c805556b83d20eeaab4c399022e06ba41fc64b055e20fc4dcc7b51371559e099814e820300d4106917d02014afe0f492bf0199558e13985e50c1555660f480cf25520ee2aaac5b52a69554635082ecaa9f01bc028805708b5552e23992d09feb41347fa8f96aa8f015c03755418c4e106aa9cc56b0ee954c6720842b1c7554be3cc878d0d0554863c687970e4954368a19054a9e31b34a77c39b0ee953563cc878d0d0d532e30185fd0e7d17fe2ff86050e7d53260fb87cb0b351fb607093e88213030c3f68068820704240028102a973095496f53ed8c3a4fb26c9c7bb03ce364a50dc37b1435060e0bf81831e494a8e9518ed4a93b2874565837d155d2336466955895d72b8c27a8aeaa8eb1b64a594cf98b9633e28c7c5c7231d185616586149d7f0a3475f53738f6e558a99bc7b52aa90f0e3e383c2921b07dc48652df8b925292625cd1b18954b6637d952085d71d2417552cb8e0251d294bc5ef299549de2429276a3b711fc8ed4b3f8f321e442ef8b3f0edd4a2e1998b72967f1b5c59f4fff9ffe09047d245e98bd2535289fc44d227d3fd61228ff4a45b10d42138ee0a44b402487282451f7d48663888715211d47fe1229000a3d7177c2e7860ea34f09a441a886a95632ac450f519d97822e7c1bc8a6a95632ac41bc8abaa05b015c89f4ff784164f6c35f4f99839e1492622c53d0a9231127c4cb1116420de451a4ebf82de567a715ced5048a3afa712d0591c473e641228ff69c370e6c9244aa7866a2a9a5c3c50309fa31025b7cb6f06660ce45c34beb86f22e72128cbeb04a2097412190189c3317a411a4dfd850e567a5dac7bb251619da5b2cbb516c92a8e551837914312c4e5898ac69a33187430f902c99bf391412e8fa698eb037c41c4c3b88ca30ea5ffd1ff243252725cccb9920363fb41218e9a97332e6470a82451c492e6612e8b988c4318849554b6f97d20cdc5b7494f958a2aa419a8af88c434a4c4a7407980f218825f5ce211c22091474a42519fce09447c34bb5a97253c4a644bb192023a4a5cccf8b04a23fb25c9c5cb212109361268b931c2637f41278e0497272e4c12d82411c452e4e5c98e60849b2e64132824d04b23e225cccb991efe09447e04b9984ba090c8054b93848a386a5c8c6950d792d965c88e4316ca38025c8cb91244a3df25c8c25d04863ffa5c5ce4304b638025b2c25d048a38625abc6930d792cfe3668610965f0bfc0a84b13956a0de45144b0f808e4dca581c6d716052c1e3cc87910ede47ac581c6c7249d26fe1bc89be95cf54c427e850515cd2a362fc85f7184929463c8879f2a2d293e355958694931724106476b86061dac18349ed8f7a467495649e98a66300a4dfc15d28d126ee775842921a126e62f9867893531e7c2f395032a8925d63de83bc92d31b34185494f8f7a19da4a2c6ed109e0c7a3bfd29325550d9e3bf8366919b23341bd837f149d23365d8837915110dd61c5837490831ce40ae884090bf0a1c1c6829690b71cdc0af853f0a25210696587608e0f0a1c1c282968e0b0e6c3cc87910ede55e4363921c8ddf4c2c8d392fe8dd74ddc2b845db82da5542271c4e306f60dfc52844e3951a0de45da44ab9a320c2a252c1f70f221e7cab643ddab2e27821b1c4a50b790c5e2a3858c862b1e9c3d28625052231d404181de85cf56a4169957a809715843b6402180421e9c3d2879106a20a7414c83850c4a0a4463a80230106012c0fb81df0266553ca978273230e166c33e95472a1a0c1c2d782ec8097008414c8625053a0e1463a8ca504fe0ddcab283512abe55043c892df0c861e7c0258315062e0f7433386570bb61eb417383a30e720d8c52c956b164e2f2497f857f10be216c42188cd05621b9410980b1160d0d8e3d686570f224b7c3cc857906c622ec255852b0a9614c42938a56895707ac597858c86c71ce43d686430f3e21649e592ff06c61b9416c92d914810b9e3d686570caa1e4496f86430f3e2e2c5248b93161615fc056847103c6152c1d3858d088a22ec1ed91e50562084c058827516ca181437282e70b7a2e4409a84aa87bb2d3cac0854b19be4bfc0ae88611186205c98580c71c550c5e3c892df0f32190c1d082c703d20b4c3d984e30cae176c18b8a39162a2cfc97f87390afe216442d886712122334aad87070ebe14ac29f8b56862f195c32183dd03d253bc18b854b2b390c5e39c85790f660c5a1eec6570f6607a4321879f145e2c3c2a580ad08e21634abb88c707b621c44398335160604cc27783dd1625176eab389452b25138e16982c7169e250c4a08a3b162e1bac97f815d0a964c2c43080c7102e38aa18ac79125be2ffc4a787b7062a55ec52f8b990cae05745f5812d17890c563db82c705a62d8451f8b1b0cae05745f58b3b025b07ac94b404b80420a6413f829d070a0ddcab283512abe1e4496f8643245a195c18a804b12d627344ca89d1136a4bfc2a585790f620e9c39c885910b6242438288cc80970084aaf83512aca0a741bb8385053209fc9168657062a1e4496f86430096195c3c892df0c8611a409684e30bb656944b845db8a96151c4b644e38f66138c4b889a113d2) (ReplayFast.packedGroup 6 0x164c5ec8c1114fe27fc1bf8925812a51a22c9c4bf0d5e1e0c0dc877d0afa164c5328bbb06fe0eec97a92128b2712fc2be847f0c6a1a6c4f8451f940631a423f8c1488a7077425f859308a21a7c2da87950f221e342bb845f08a645cc28f959303bd1a6e6d29267097a33ea228c1dd097e1a7c3c7921083bb12fc22f89552bea077434f869b08a2249460c84ec924b12fc34f857725ee30aa228c4bf03ba1a7cafa857708be30ac228933e83bb1be422f95f513b625542bb8579124a4c544b792e10e8e16f420b917303ba56b43d45607803616c41ea56058af215f423b8c0eabeb2554afa4d4f873206aa6a1c2f706020bf42be8579187e1b4c631839117ae350c2a98c0e9a8733c46a78d0d1a860ce4a31d3c3006a518ab01cc6108fe27f2b00c1730e9e0dca1adc35b078157fe0d58d1b034d57e63af854d181d57de2f19414abe70ef4a30d4610e2d56b63cb84e508a552064c5847f15ed319e2e686da987311dc60d49db8af6117c34589da98571a7434f869b03b213b2491c1f7260d1be62e884be8d2f071c2cb44bf8d2e1be449184bf23720f442ad84a309b925be2da85b707ce4b8234bc6f90afa1a5c4b787cb0f9e319c609847f140125be37c895588be530234bc6f9124612fc34b857f0afa117c61589550d6a25bc2ca859b0aba072461c95ad22e525be34b89550d6a1be42be87cf0f8a57cc60a49558df2248c2be845f2bee156c4aa859529021f3c4b789d9090a30424b7c4790afa280c4ff896f0c6a154c6d955f78df2117c2be8c0129821f3cafc4c2b8e061be449186970afa117c3c885950aba156cafb8c2b0cae57e4af9c7030d6a57cc23f8c68abfb132467b55e5896e30daad6c4b707b2010426295e50a2e132425d8ceca9ff05b4013542b898a57929dbc35502a94c4e3e094fe8df312fc37c93d907ea100464946f98df20ffc25f85e308024f6465346f98df212fca1583eea5c34c5422a845b082e075cadd85bc8df357d437c892309464b8237cc6f92be930660e781d7262614a237cc92308be4cfc37c879f0f3211449db84ec8df304d422f933f07ce248c25f84ed0f2e1be42299173082e16f400d83d488a707442298528924756b460c892325ed56b62bc8c190af6117c491857d18b256b4276878f182e11dc3438c6cab5b15ec2bc857d026a316299fc4eb09d2075c3cf845aa5ef15ec2bc857d18b21e7c9084c199832279e2bd857d13cd30664918c192421472697b83b89833117c3c794c097ef4cfc1dc4a078f8a53024f3c9fb08f230324aac7c52b59248eafe857b12461f3c4ed4923abfa57fc22f84bf0af615dc2be859b13b6072c4f386572a6a45cc22d892308f230344aa8a06924715dca9a857b0afa248c4fd8a0789ca0f9c8e487a893cf15fc2bd8bf708f2279a4edcc19140e11dc4ed4c1988f2121460c55ff88be07242cd87cf2bfe15ec23b848513b557fe2bd8c1908f2281aafec5790af6281423c8c16abf7074429452e1897e0f424abc17325c12496492847912ad30ae2bf857d185557e64f8847f188157de6098c150d6a30023a3c7470e9616f261bc04107b130ae6158c370d6a30e2afac57d0af2303c23c89fcabe7280c35a8a00abe3305c23b8c6c8bc3178437c85bca88b00fca2255ef899a0f422abd5df02fe21f44598556abdb132464155e5899233c268ecd1d093534f644d88f2897f1a5c2e784bf07fe36e264ac8b91a7912fe2e785ab07fe344c20083f5194e359ca0a8401194e15ec2bc845f269612fc6d084cd094636bc2188755182e30743e28594897f12dc25f849b1b5e227426c880d192a33da457c40d115e155225fc431097d56a63e595a8abbf15fc2bd95dea6b7134491b45558af615e4af2449b8af615f4349849a897f15ec2be8693097e15549ad849aabd708f410545558af615e43aa84bf0aa957a60408026abcf01fc01355e58eaa1552af1c07b010245ca206c57f0af6187420655e184b6528aaefc077081d1a5e34b83ff27f236faaeec4b707a5576e0bf8556abb315ec2be80e10939575e20788af90ea22ba076c0ed004d575637a92108d2f100465642df8d2e0b7aae9c7c7078112be28d84b3095e1be499955d18c3a104aae7c8231b8d4b6e2a5837f25b557363e5923cab971eec2c651c783da471aae4c3ad0dee1ea2ae3c6dd0f3e0c74ae2c2130579570e16687bd2b0d51e60459478ab7b0184ade55c183ee165aadfc6030bfa16f289ed13d047556f62f783eeab771bf427755b98b6616b4308535782ba4bfc9ab93c0a7bf172c9ef536d82ba4db497f55b7a11241bc2178ed2aa6b1a9c35187a8a927524c2f1953500c21902adac5e504711a7634e869b0f514aee137925082430b340f4846d25750446088812124c14a063e491b4975731941bd8baa816702cc94053b98de61bc42de5207890a1ef445591cf27710d3e3e6834f240d19de32484730ced4ea60f493a8869304cc0fb86f724be0d240a982f9275556ce3809333252e0d0c96555b186aa0d4430955af86924b12ad6c5650b2956a637a8724a7534ea406a55a586ba09d2ad0c6f7296156761698974ab331224344c6570f9e1a2220cc41908b9565e3e0876cab27017c1f855918dea13baac3c64b015649daabdd57b153a26341638ac69fff44e42818ff5ab4e56827becff51ffe096c1278f7cab0317ac3d45563aac6)))) (q (q (q (ReplayFast.packedGroup 6 0x3eaa048c435085e17442e78091214e42bc85c9471216502461ef85cf086a10bc21b80911b3a0f3c26690b507f204e21e7c5cf214242c4a388dc08273428ca38909881230f7c1e785b10272009c02185cf096e10d421780911f5a3ebca38909e812303841e6803103f623c4a488091104504e61ef85cf0ba216ac25b8031085e10dc6db813921423eb48528e49a14e05b6349870d27bd04e600f80d901f61084284816d02720fc484f8e49228f42e4859c3f92139427e7d983f91f553926478882311261d748588dc187f2425a6dbc4cd0952108485143df87be00641e943df9b8236dc1ef4d8f81c220e21efcd8f00c603ec046927907a250341e983df080a42c26dbce491b6e363c2178d7924f210148524e499b1e10dc2029279216937066db842f086e132425e8dc11c9235e4a0690a69c93503485b4dc1a81a42ca6dbc5af07a13676855909f293642a26c7c42f086e32426bcc517096532461e8934b07a616b47278e49002e3244a4d8e4c9ac71bdcad74d51a55203426a2c357077d2e3e2a98d3910222e3c14b4d4386f24ab269cc15d06fa06220d9c53f0365343e0f385332b964d14289421f843e26441698aca843f0b3c16889d283fb21240fe869501be206c3eb821f1b8133ce2c29326998b16d42d7861099471a941764295870a0a5264cc69301c24fba642c385292d03b6070947f0b42523a06bc03901d9034606881b701ad31ce26384c51e6931b63468c85049234121b9c1cf06e531a63d9815f0a7e51a2630c0ad2a9531762c693450a2930e63e6835923e50d6e3e6835a825b11f40964c2b872e574a60cc6cd0e552f7e2fa826885bf039416f4baf8b8a082a5d5c6010c0e16f25c2c79706e52e0e2d583f094e34da494b92ca93e30ebc3e786590f51279e172832693b7173c93f4955a66a069a488d24f0d0520062e4943f25bd027604e882a8fe30df45c447eb888e107a3f0c6cd262512b630f863e8307060c75181811d91108e5318c0b0a9630121fbc3f71a1d100e3fa810487ef16042c384ad0fc2108c10083f71ac652542018ca287ef108c10084ad0b02161c1fb87e18916363a3eec5850b0e12fa256cc35084749a43f88ca308464fe440044238fe2328c2c18587084635e43ee841a88471fc465184230b8a4fe41004423998a01dc3f88ca3292a358c1e4803303f6083441584230fd61f840268911096e12b49e8820088474fe421149118fd64fa23f8c7f111f635e23f8c7f11b6e172c662891104aa34e2488c0770796244401981fb041a208c3eb87eb19e6322c21147f1998a00cc0fd85810b0e34e406189551ac60f241fe82010b9a23ec6bc80770fe2025c214848d1b1d1fc648887f10fae1fac679804122c525562e88c98922316142c38047009229c247dc5830b0e106c20e85ad231121360bb84b7020d1fae07080df0fd5200610082571a711fae6a293431b391e1e23d95ca8f070384261875d8d26128238fc03f014505b60b680f88df34fcc10646cf8fa21a0a360d297017a56f234dc0ab0fd51a5e36786c10b79164e1a588008aef0bdc8c644bf8bc60faa0b3c4bf02ce114e26b940c82cf117cae0816688a305c4a7f41dd806e57a20b3c16708d106fe0f78150837b4d643af41678df206fc9d181dd0f1e11440b381bd097e4bb422944518df215f40df8579037a077425f8c0f08a2580c229c7c90f861b6a228c57d0af206fc0ee960518c21f0c0ee845102ce1e3425f845309a6522a229c4bf03ba06fc2be8579181e1144b028c6118ca1f445eb84b714fa154c1bf8d431aa9114626b84be837f059c0ee87c50f9606f425f84510ab606fa228c45f2b8106fe37c86da82cf06f40ee878f08be059c19881bf0aee279a0dfc167066215ec2be857918b211440df8b85231a293c8c044518af215ec0ee857d18b21e3c25f84d3242106fe2bc857b08a2059c19a871f17bd059e2c9845103ba15ec2bc869702ce31c43e387c317be114c636416788a21a6c481887111f621342c981dd0f1a15ec0dc81bf0af21c7c5ef81672ab51c7e0ee857b0af21f44af8469788a21a6c2c981dd097e1abc3c1857b037e1df42bc95f10f861f44638869717bd1a6e25f86af0f0e1df41ff87168d2f1e3447d88fd109a23b43ae816786ee0dfc1bd8a83175e451c0b382d906362e122c9c9e703ba1f142288703037a1e3c25f845f0df21b6c26984d70d2e13b2229c4bf0d5e1e1c0dc877d0cd619bcaf94451837a077422f859308a611422c9c1dd0af615e463787c92be1114e19884530f1e15de09a81f72b82054c9ad921088a715ec2be857918b21f2c62e445188a207743ca87910f1a12fc2bd85770af231bc8bd871f07fe3542228c1dd0af61f2c3e78c3918e506f60de845113cd0bae3af92f52ab506f625f869f03ba1e343c7857d0af206f4292948b039e0bac229859309da30fc53e854f1b3612f49338cf08b27114c0ee878d097e1a7c0de8525039e1e3c2be857909da303a229c1dd08be1e3425f869f037a14940e2859685d71b2425f41bd897e1b240ee84bf0ed21e0c0dc877d0afa15e422881bd0aea114c6328c3f0d5e1f243e88c6317ae0bac5d595f9122221c4aad833525b22e0a28fd2f50775114e2be857918c2319461f869f181e18d434d41bd88a2077425f87690a561a7c0de877d0afa117c3e787d30abe114c9bf89270a3e) (ReplayFast.packedGroup 6 0x46f2b18c1690ac64ac21b9c16903de4ba21acc35906e5564609a9590873b0e74ac953a9815a4ea2b17c54b253d4a2619c85f5251158b623d962b8a924a7ab14c205052d589e08f8306a4a7081c102838924a51d963dc93a8899f1f2cae684cf0e491d8e3b287790ec511be6108bfd08de15a2b12c98f130e13ec4c556238bca09c491a4fab86963eaab10c1a101024b4ab0fc7e52c3b4dbc9624fa1897a3e82b0dcc731e5d457ea048150876f1ecc8af83b6ac33028c96980372769496e3a4874d2b7d060e0c1925aac2f1224a64557b83ce07940f189cca64f079c2a4847d012a457297bc54b0ec14ab60ac957aa1ef075c05b80bb02ae035c0a940ed82fa03b2856d0f7215a4bdc4c25099a1324ab499352898f7a4a22429c8531049585616380b2a8d70e840af946aac271d141c69248ac23195c341490d8f8a2432b07cf390d05583644988ef16ad582e1c282e3060549de1689276a9bf0894a6f536386a2560a1c3c38726c5495e1be9256ac130df40ae80fb030d58161cd876eac0707bc0d395f9839e054aafac7bd059219e2a0fc7c10e8a1dba9bed41f2ad549ee04a927a91ef102c47b51cd83ca057c0c34dbb8e6e1ecc3af47cd91de00146dd46e7a6fa4e9a009c013110210521e0c6e7090e47321b9c7cd07810ca61718329064e1e5c1b955f38f2e1e3439455178f82545a111c5dd044557c63cb876e9efb091c7be52218db21dd21c9c393069a4882af4c08d1a71579e04a8d38aba71f2493255cb85c60c12ad7c37d278956b632b84548eef02f43bb559383de045c0d555758b5616d42fe891083e307c41c981aaaadb11ec31a8bb4aa9720cc9b255418a0a262aa69d4d306152aa62828aa898ef07bc63b46c18d820aeaa9dc9dd059a2efaa7fc55114d153f6a478af90a062b7aa47c50509fe2b8aa43c50509fe2f4aa3fd4fd17d1515697f937d1a0150b609a916aa64f4c9c56a53f385a62b12375c6eb0ae94fbe368872a9f033f241258f80a12f425c58e82c313854f4602b93cf807601ba9c5c7d129c94cfe99f8980a6df17ac3809414a6b32efc2828bc29f630dec9e24f8f810e0a627bfc135279d0db6314836d0521091e7c782471efd3ac6758823f1f613ac676082571d614d162a3854115c940b632b902ca6870bb4181533f95760b1c54953278cce42641698980a62b2b2455b837b16014c4e50982cd17dd0a561438294a5ef0b3c4e352f5859a2f9a970c7c10e5947ce9b2953b23e54ab616782cd13bd42664e1909915754aa64b982c7147549fe1cc8308a3e703a415c5173821a054a8b1d56d22c60b4416789d0a2c728441668beca28707240a950f793ea43dc570513ba6ca03a287bc2cd17a142b616882d3157d42ae8a190f6a1472a7c165898ea14355d44ef501b840a015c01b95e680130a8430f822100120a027c5d01b0496095c7c5501b9fda08fc80d4fad869a3eb284fd09f05860b044e3509f96420b344cd509ba71615d2805c077012d3ec61258eba82b305648058fb0a1330b445e05097859a0b044cb500b85860b044e74fb193460b345944fad87220efa172c2e523193eae1c992209eff3e3c7bf824b1f813e3e12b900a9e773f043868fc49e7319640104f3792fe0cd44bd4aa9958a0cd45544e4f853a01fc14b4e4d85ee3fba724c0db27fd37a63e586f50e593706a4383d29a1f1cdc0af8d0e9b3b079c299858c992311fc9b745d7826653322d4c60327711476074829887bf16d42d7860a87931474aa0416d8c560a6209cc23922de016415d400f886e10bc007816d07920fec09c43c999220f2479e93f91bd10f268dc84d90b9e42d20b6c3f90273003c21a842f086e04e40b680912156504479d416d9e6e504484c4139a146504479c4091a8e2111c1ea8015002e50b41f7400f886a10bc0078017012204e41ea85cf213642b4a3890a4827310dc217843507be003c00b8091027212dc01883d50ba20f242d49471215e05b47d745a9896e39340b68faa879300c47248fac82730f5409c84cd212e42a4a3890a0827304e48554091879236741ef8091099a003c00b83f9120237021e4cd9d0b8e0f7c04884cd0792003c25b842f1f623eb4070869309c20fec045849f1c063e3c3ef93f903fe187c2d485d71f6537068b090b09b3b0f7c04884d70fd70fec729841fa7f20fe485c43cf8ba20f52048c43707f60f3c2e783f92169003e1ef8435085e10dc04885b3001e107c26690a3215636746e0441f812216cc21787eb083e428472790971b3b367489d4e4f87f6003a20fc00f012216b42d983df085e10dc20f83d5002a0fec72683ef088e428c26b90a69c9b426426b909c883f003c070809107be12dc018842f0d2620e47268fad1f5618ac7c781ff00ea107a726c5ad0b660f547d68d9d802a111c1f747eb87be12dc21a90a901c21faa20fc3cd00921384009889d093d003e1ef8437012216b41e784cd09ae4f64726800f07a90f3e9ec8e4e81230f7c21b8091079e4f6420f8e4f099a393220fc3cf07be427c2668437085e10d46ce90a1083e111c1fd9096a13f10dc2178435079e3674851841f088e37021e7c091086a10bc21b83cf214642ac20f93d9088e393c6e0c3fb213136dea2a875c879f0f7c07084b7086a0f3c3f5c8391f5d0f3e1ef84d701220f5400783fb085e0f3c48090a70fd642721e7cfad0fd6)) (q (ReplayFast.packedGroup 6 0xc440587f72955371630e943c9b534fec1834d8f9b5242247d18d8f210136a63fa817f20e641b47ce80e12921249e89c84fd124d365e4d082c113990dae14c836b053936262e594a29b0b46b42cf4d738c5646a26b7c0332015063637a9502811318740c64085811202143d24d5da89e1a1a671d1a70779333664f81208feb01dc0bf803101361fd40814cbd8c3a0f2c2e3869323464662657c3ab24b61602201c031080637d2622c2ef053905be0b7816b004d1e4e2d286b10bf5139e2739348831f00f40a0814716fe3114051818f0f2532ae269940c9947192c16589b8993f0ccc10a963a991307249734c7f8f9218249324c7786ba1f2c0fb86f70266358cac4872c822b0ebc09a81ef022a215c0a7806d2669312e086811b24c11d2e20b874b2bf61172624cbf704aa095c74e4c45ac0e2dfc01e92f30145310e2ad93770f1e166261fc7c525c9146e27285190a36073261ed34b22bd07362c081cd227d14e62a8853895572aac19c94ce987707dc61ac13502a5307693082be80bb017402c81de90a3212442846c1a49a4b2c25845e98bd21b0494b4087810e077a601c3530e552fe6056864924ed2fde7d4908f04ba391a5fac5c9041507360e68bf88c7b073431e45e7839a179a5c8c1cd18ed2e2e0e68ca2822b073408a4b7f839a54da597c1cd2a691a760e6869c950b073489e47dd839a4a3a3d4c1cd2b911e960e691868f430734a4c46a5839a1a92078c1cd01e11e4e0e692048e8307343a04723839a48ca0cbc1cd032d1a8e0e687228d0307348bd4587839a4702073c1cd01cd16060e687a883bf07340ef456986624de4a4f8b8a8a731eb4a7c41bd82ba1ce40de448b83ca0de45fb925888df0b0416189c8888307345fc83ee88372a1429c43f786d20b8c671432f8b6a1a8c19795492585080602a82712581076e1bf91c6839b076c0e6949527f208041fb83f91ab90fde0e693f90f2631243d087250f4a076c34082010b02161c1fb866b1b8a1c342378c3d18750fde0e693f90f2631243d087250f4a076c3408201292a16042c385690e1a35bc6e284411b1252148fa84e11b51076e0e685810b0e4fe461a848a83ab13e462141cd96fe1f740ea8caf03b6073459741d583b607340a88c890b962e440ea83f717ea327c34984bb08361aec47a882d191207541fb8c4b18fe49b4655441b83aa0fdc5fa8c9f0976106a5c8c1d507ee076c0e684d902a11f762c08587080a0fec20082010fba12346ae4b7f83b607340ab49e989ae4f5a071c26f01c50b7e18782de9223179430748fb80664f7a3cdc5cb172116ee1058829104e238446c85858d7a169c8fe45838be617dc515441d86722dfa20dc5810b0a14141cec4fd187d07560ea839b073216ea0eac39d0a5607340ea841b25d216ea20dc79b0f26555a1cec52b03aa10741ce841a83e3048c0f8453795b214c4568452d803a01ba20dc41b0b02160c2968c17184614dc602452d91f6150c2968c1c91f7302c2988c028b77106c2c085830a72308c60b853f14d114e62128a6f0a62299a212c5330a96307220ec41b0b0614e420e854513d11076533852d14c5106e47d841b0b02161c24584248837161c2c1841d083630d49348c44883b1e4c20e85bb188910962128431085635ca212cd85084a365a2ddc5ad0b7616e49348910988b3114666842d1b09311621b842b197910762d685830b0e462420e45398b02160c29c8a7314d214d454145398b02160c29c8c45180946963cf86a891070f4c1e88015234914560af840b0872220c44488a308861e0428a566b8a8e2452b34c0ad0ca20b1c156465f8f3e1e4432f865b2cc61ca22bbc2fd0aed599e08f93b6accb151c8e356638da21b0c2de5661858e0b3454d565f816e02ec087565d8c123062b2dc47d0a8e4a7a648c7af0c6a3242958c1ef25620464afc565983d6034ab2bc06302a9590629f9640abcf078c2a995e6a4f7152493d5655894613aa468d41310ea2342b29c8ab080a5672998d33111ed59468aa815097f3017c5fc52af8f764abaa89c09523a11f1e0b9874f070a544a3b8c5470f0d0e563e386d9072a1dc2b27d335035159360f7923f034d592e37b9516ac9302ec013529d86864a72b23c39b244159160f7811702a1590e19a955a87130e2414794770b790dce2b18372ac83057c93988791a0131760af81e718b948c624381eb24610276061802f013a52e2b1fc00100160412b1cc7430edd56062689228aadb156c2cc81c726ed4a1e2a3956c8e3b4a1c4dc463d8bca080c2e6871d22f61a7431e45e78bce56022cfc7550b3d57d615a8298abc31a549ef546d81be1a54a3651db8f5e476aae1c1e92c7123de29d88f69f631ecc7d8559d8c9657d2a29c03728a531a61bf8c6880971d0c0254c8f83d2570a090c0ad024131b66478c6c91cf00cc4734ce98b8a57824f8c1e92b39279e2c089f0826f04dc4f3416782ce33a264dc167193536460b38d909b1b059c6c64d0982ce342265fc167197d36560b38d949ae3059c6b84d8b82ce362a6ccc1671b31356e0b38d5aa4c3581c930484186fa210292ac1e724a945760f5915ca3b70b2c8ed4c458a9e311299cc1632671542e378950aac7b1824a7d43f3a5060fcab1dc1e90ff6456c8f2886d12161decb1cc2c70779479e95291e7055d58de3e794c0ac6b045c96956338f9e) (ReplayFast.packedGroup 6 0x4ccc57352178392497279bcf37131d48167cf8e3d04b2411a5a0d2171682411a2dec7a10b7918362e7860c865b1bec19651d78cc602f415f41398bca04e2314d51f22dd189631286290d011afe90287972a2d1ae607782ec8b431afc2d086b88cef19dc8eb921a8a6314c49d09231117606ec45192729b2712046c945ed8fca08d68c0883309d213ac2f694cc827b29c41199297046a04f4add549b95f2121c4c745218a4213720e3c1c7172e0df45f84ba98d9a5484b4e4ba397462f141bc8a6e949b2ea45268bd506fa2e325b8cb71158e085459452a3973e2f041bd8c26975329341bf837917513c4e25d84c91e253f4e4e18473176d14467e9842f1fbd071e2718a5c833b057c2884199839e071a0cac19d032a077a0c8d07b07f2417a079c1990322077a077c0ef01e5404636c830a8e4f1e8c3ca8726a01b08fc8084d79a01a5ad22dcd49b0b7235e2546ca8d15aa17cc56b4627a546421a311c4210c46189aa40d48108fa11ec4c6426184c2094c7ee55e1848a400aa4ac7a929293fceaf08ff2ad435a847de55878eee46a2214d5872d6e10a476b56b7886a109c76655879d9e41ac217907c928f0e144a34429885241ca806c5f92b0e2fb27c0cf8104ae08fc80656b5ab0e2b1ab0dc7cb0e49533e1d694cea14747cc851554baa964dfa118c28b04613e861688fa0a3ff47fc7d350a3a8f258046524fa1859e273253ccfa11e1129365268a7906f62952639cc732c3613248454ffd9ffa421c1228fa28b07160c54585f914510b1616290a2a4334864826870d20a10b16b5a82c505a22692b5acb5f05862842851d0a315f908be1179354ab0f17dc2f98ac8aa23302456685f5180d08c611885bc87e74a5c2f783f2a933581ca4c546b85fa0a720e3c1c7034d1e4e2e18792995f1f246574ccd859a333262ec53318b943de0e490f6a5ef079497b4955ac522552084c2550211327e1638c9e99471214651432f8d560cba9e4c5c9095910962a48424a6cf4f249b34705ac0e1c124b7c5ab12dd455e2a99156a77b581c9de5177ac0e45da3a5c65b0e954a6e239929aa6fb145c26685ad0842008c2d784b28e47084c39140138796004a9b6c1e326f94bde2bd946a9933130c64c4109805e0422946c7b5251912be3d892f681db00d407640f581ea12ba9abc2d12b0d4cfe1be936ca2af0df49ab4c51aa22455a583d629160d29ce2a18c5114e5425e84b933ead6730145f9847113ad5ac60f7924b227918b6b03862c883b10745b6833717a5588eb1196af8c825ab66259142ad57427c55f8985058e2a5ab52c037014614b600b852c957b2b0c5488aaf2d4a2af2b54cbc50a96294a9b9d3730f622fc2b53d62925e64b92294c5290a4e13342ba436985320da414856a588c253d2b51ce5b04aa3ef21b4c29906d20a72b50c25721b10bae3d682eaad3f3144544854d14e52a9e5718aa7157d5a761cd9204a93b0e3414840f381e6077a55cc7c90e51290652e83371481286e50d949d06fe0de455c4a1b945a286c50e4c518a9e154c628538585d20dba8e4c7b323910e761ce8c4ea49f4564276462da49e18b2924d62929961c849244e219c4239047fe82431f45150e2c493850a85075627f850503a952663e494988a87108c2a1854514dd5a6e12a8fe6ad33151c2a48a5ea933526434156978dea4b82b4ac5ff0b015a4e16c93a6acef59dc9654cf399e61602abac7c92ae908de02e8236ab933c241228f1a9c435724710823f1c215a4608d810d004d399e73783f91ccd526632986552931212e42588dead1f3bb421b90e8ad1b084c11a87238d1a1c8ab45c52f0a922892b40c5472d015a26184938305d95a1e872825d1f7d5a162028e38ad070b8ca805533aa66287c2a08a20aa671514a99539395de14f451345698ad24e4ab40c553144d38ae7158eb2a36f00bc8db4a199456286419a8a1cacff109c779567d8b5616d436d522da45a3f2c1fd8e0c81cf455401380e702a548b620083f51c1126ee91689baacf71f24aba93b10d061c9c3299662acf31b4ca065677ab7a4da28a8c23522a208cab3ac11f28112e4e2e48b92ace73024b38c5051809450e0eb9142acdf0d44183566d806e055231ec63d0e51552691f95672a9158ee8dc8154abf713942c0462d8c5a16f2ae4c25504923e1aac4cab30e722beaaabc08108b955262f28a84aa6f1bd4a8b47498e921d345d555358bc656eaa7cc7c30d05533e37d8580a957016411c51fd803a47f2a4fc10f02a15266b3194b4a7731964b0383af0f924ee42c054958e4608e228ac53d0a2952161a890fea3fb00548fe4cf399e61bf42de543d83764c9a4d7c9c713ee0cd44d753798e9a16f22f3c5e707dd1bee37f86fb0b794d2622885268c4f189c2c052e9880a0fe46e852e79dd21c3477650ff8392075c625814e89cf017c27350c1a1821c5438890fea5cb07bc0d352c38f2a1e9c3415263a4c6041a947d4bf0d514306860870d217d496e902879725c10446b1481d1039204440d35233ac521f0c5838682a40b1b343e0876ea3fb007cab751f583a207240d5419b8336064c0ef51c183de215a8d3c14d028a2dfa8c9c14d028a077a8c4d33503bd03ae0758026a30f13e4560517b8eaa1d6c82e445780a2115a8afc3f91d9544fe1d582e916fe009a89ed155232542066ac93c2a0171e3c3cf86869beb))) (q (q (ReplayFast.packedGroup 6 0x2714ad5899487d728cc4b682c714a508261f5820894af40fc719825d1f291b5652b86d4aba33cc412e8de6aaef3acc6e5825d1da906160f18095030939feabb83f9080a39faa92ce092a4a384aa2fc7550b42517c8ba5577a2120fec74e55758bee31eaab3c4a302912e0e5c183d4aaa7109c837552587f63f3a7fecffd07f25a1216ac66d05a945ee3368e948eb31d648bd9090a11342243ab908aa0a7414c1fc9058950b16ac542550d8f221e643b75173adae5492097c12f22e54ace2e492b325bd42ae855950c81eb4eec07a947a8a6714cc5154c578be230625eac87500ee57425c0cbd517020cd462b554596e6302419a8bb8a71f080c0308026950b084c3469567247e2a12911d22305d948961f696a6a3af3df457342bf8fca0afc8eb9544a0cb4a740a9812f0955399e8728f4b02fe3ba26f8ce6724491bf66f894ad0dfa48420d5cb9105de06ac0b1834305d91ade2e186b6884b5b4c2124ffd9c860fec8324e09880a0fe47044f879ffa3e1c7f3823f20313e1e12b824b1f0d399e7f382412031368e733840518cb0fec8784a87950e4e3c27e8c651b463162aa4d55314b950f657b8ad30c6a2beaa01c981131a18d44c85253829a051401b8a4ca49f008c253924e816702cc48589d485734a14a5582b8a40b2efc4ee82c7166944fe9028261ad6a5a8a12dc25b04c25a8212dd07b1f3e096c8234f818f3e0aea616d43d02592a261618b2a93cb0b1cb684425ad363a5220dce911dfa030c83f4197ad02065c5164149884a106c5348a890a762a0a0a1c149007a050c08b8a4c88c7118c4f984671859118e231847d13c9065e2a48afa8227044c0cb4e2581863aa26f0c25704c637825f2c201227d16ee3ab85ba8013092c004474d9f0238921b1ccf306c516dea109576884b10945f2428f8e9a0a3a103c5b72ae903ae10380ea87831eec1e0471d890a1c7289fd4032a912dbe103913e8b77171c2dd4389a4a60e224a7cb6f129d14ce579853315f10b161e282c4896b06ac0b181690969568e11292caaa7b498490ed21d057553de16589b4832f084c346819699e71e3c6794fe5ab461c4438a912294ab07aca7b4a45948a29dc19a8a549fa743a438690e48a33134428c4c7186720cdc4d54be5aa7a31c252fcfd317811b5636a8a5294af2f9452b8a5e9e273c4c7f284bd1e315bbe1ff84011cdd5bb64f18bc505a6309aabfc2d32afd5bae02a93ceadd343d438690f881f3008c07c84a908415b9e0fb80ee80b320cc3bb805897cb14f42a98be49a6745046994a578a76295a3fac42d0fe94c4e0fb93b4843f087c9898afea2db45b476a56e5acbe116a15ac22705695b8e1139354adc34d5411d505da0b21c3482e4315862a11724f5c47708c211e44f556df9a76091468256dd90ae2dfc99a9618aaef581ca2581dcaae70adc66a54d784de2442173c2e72ae50ade94182b687db55dc05c80bd07d90ade15b95bd0b56535a801cfa92006090c72356db839616622f0c5e126655b661bc8ba498e3308c29e8c70adaf092411f8e0cad975b2c15e513ba2763292693cc491fde349c70b42b5856a4d52b6acb0115f2152c51556d384c6095c70856d1942e025454956cf95ae49ec54f56cd945602544c7549f83ee527a28ccb2f0a315b2e62592c6ad9331ec5f882d314295aa69b2848ead4f4a0ca3c87769b933724b538574ad33027c0508026ad13027c05081ef25e65942aaac7e5230233528bbd6992d510ade94195bd22ee555415b564983a207240d34e8d9d1a3e7c83d825d1c7957ee93082ba9c333e8c843825d1c81016694b82331c32016422e5339a6725a22a6dc0b72c914f6e9ed85a0a7271c342d04b8b81de2e2a9c8d68b2725318e28184f518c54dc68fc9370a52711dc23c898c8a334d6c28c95fb25250ede1bd83b68df3176437c5293965e48a26f1d39115fd25d64ba85510a9e2b624baca2d0a9a287a353d29312e90dc66f18a4f06e20dbc35394da94e717d433a442394e6108a34dc3a70d355b1e04a80d0a5274a4c33a56c58f1a1662679c7970f3e1e8c679439d83aa0e72b61c2e32d061e5c1b84beb977e2fac5344195832a15d2132c25904ca3f9a917d22f2c992a9eb60868494830b1c50b4a199482286220ec41d154d5b06b08848cad7f287404a897e948f26045cd848315a5290652083390666291ab5ec7110e2a3c12b5dc9d30a9625aaa7fc54329fe308a627c1f70f9e16625bdcbcf16f60cd46275557984213f46074b07ad76555a39fc73f0edd1a1e3e18b070d0d555e1cc9556ad77045c91756b98df64b12aabc1172c9948be050809f22aa48ba043c083010d50fe87f82be87d720942e29438871f0fac1f685b3071d4dc622581dea0b7417482d875520ad453603d9556a17b3a8c0628f2aa147022c8514e5583424b4a5cdc47908ea262a526cb7f014528365318bb906f22e6a466c5c9287e465a0e3c1c709ee395482180cb217913de8a6937113fa13dc506422f8cb208ba147c28f2b3d071e52688cd0a02071aa1bc305286e0c2ab5bcac9058e2a7ab5ac25304be3832b4ec65926cd56ee2e78c369b0b17246c2820ca6e314042798a0089c74dc410641c789c6071aa8fd2672431545e9338154a99b433c38690d2a74310bc8644853867a214c10642378e4608da92ec1230615139e273845c8c4b08143129662a463) (ReplayFast.packedGroup 6 0x7a42f88331022a2e8c1bb9249244e1ee41de886b10de0d0c47f88c314861b9438b86af054e1dd45f5852b0b1912661aa86be883f04545d183eb8a06243450643e38a0a489a18cc11517461b341bb869d0fc10b563e086cd2a86386ca658682856314145f54221822a2e8c22f83770a560234529896d04420cc41a88a1f059a245453482a7233a019c6a842a7859a0cc422f848914c2019c056876514da49245d4423f89122982110ca53022a2e8c22f808d12da088450f82a714664c3411f8c9f04df29b4b2594588443088413742a7875e512c08a8ba306ee58a4b5282a71caa0c2c18186d70ece1b1c3b4870505da1604a678325051650fa153ca1f075e512ca1081151746005c03f82a714da1f0436683af2be62944a4a8c1c854f25b452982cd03d2292c08a8ba308be14ac3dc8339122a0ef4534886f0b2215942ae8865149a28345338499026a2992137c26f146609cca5d94ae84df25b452981151746117c046930d100623a411f8a6d2cba467462b959c847f117c529808d12da4c348ad886d118207a429587b90b1a570c53483350b22516ca2c8133253a063c0ab422194a625b40f48a4b022a2e8c22f808d04261a3411085910aba299c2bd8161047e0fac519869b024a2dfc72a8152847f04545d18565141a0ddc112823f0a06489a11fc6cd2a1650da110c21314a625b40f481151746117c1bb96290a5602345f587bf0b1a22fc46088c7109e456c438930d14660894521822114da597424a422192da512ca1086e5066a27c418c8a6b05b2550c3b5803d26a9045608a8c7914a504561bf87f082170ebc4f383ed165e08d2063c26f1221025e2638181020501ce186833a80c3172c01782590419000603090b900020ffc8574061a7f2394ca1c8001a08201848028fb5047e42ec00090a700e6208c96f8edf24d202448a340738002429c0398fb500c2401411f882f07c6024484e400180e6581c7da8061200a08fc0638edf24d200fc85c8001104620dc41788f907c60884669902b213a010c729807f1a8e2e0c04b901a800342ec000842b216e3ed42e48061200a08fca5194111e7d00060638edf00e63ed485d85c900c2401411f810b041a000493490b927da4644110410b818e3b7c85d882711b24fb493490b8818f42ec7da85c900c2401411f92df1046209c43a88d90c7501ce7da90bb0b920184802823f00e63b7c00792df1056209c3fb88d9018e429c6e28d6e818f018480282a1205650643f5909c80e7018480282a1205601cc8538293214501ce85d9269217219b403090050bb20a9c7da85c9047e07ec6a58d49079618740398823104e209440d88d90fb64fb431c85fb08561ccc3d686df216e232497594110d3212dc3f68f3e80e73ed485d85c900c2401411f820a80c3107c85c904100c219b485d4061a176107c85c90b3083e42e403084051ca5018606390af2b7a113c03085ef07e2080c9e8826d231a3354ab9811500e6003c6a38ede80e7410403990a70c3a3ed420f90b904ae5102063c073214e3ed4820841f2172095c4a8842711aa524c46f407380c201cc8208203012242bc06380cb1dbe394c01f808103ba16dc5c18097a2b24d2c253810a80e7107c85c90412176506c729805504263ed46a58d49007601bc136909300e63b7cb1392ea80e719b412b85c5006622e400787f30b46200441588270e261c2430c861b0fee211c3c5809705aa210c03982b0a92721d441695bd041e10fc003541b883e101485c441f883e394ca0d83fb2139506e20f8e53283650e620090aea83741049348edf083e394c7da8091214e027485d441f84e24f4420f48c580aa231220fc41f213945f68be81028b474b7c40088250b4650e29cfc43f091d017602e95b4a4c30b1c5984d5185a635444f851b3a73e46cc2e886d924c14e7e1cf829d073e54e4975538dac521f0430086070e7d4c96013822b05d9042e08594a6a4c749a4ab2469d8f1e57c22dec7690ece1a742de526181420f62066c1e9019946be4eb84831809138e2e484e2857f0afc3bb49118b9e2442606c57d0af630328b9c0370fb942a6019941b29493fe6019802f1b953e063e8926489cf075c2734f3ba73e124a581cf3b0e2a52f24f3d365292522968b98ff891170d5436995f28b2f165c2cc87cf091d1bf637e947a8ec31234b19848e8e4b102c94d46e780da4982362c69501be498a34bc6970f76538a34bcaf70f6a2be229ac61f0505143e373931085930b243bf959c840f20a447086bb27aa1a4c85441cda7b63622025c6d9009506b63d98760833b06740d6898e833b0674aa041ad833a1a143e496c0833b081c4c396070f9e1a0c32a8653033a263cb3195a8833b1f3c3418643276254bc4f389790d0a26042448983040e261c22f92c3033a26440d689892ada140c4c241ad8f5a0e9c2bf845f081614ec99287371116223c46588a50dca4ad447b850f12f6056c4b28497271a07cc0e6419d93ce25e44c08983033a4c9434b8988833b2604b0386c5130a19544f389791306222c44288a50d2e262429a840b29ea10e44be808d035a25940ce84972a051a5eb03855d160646ba103cf810f921a0c32982072762581c27a87250d2e26127c0c4fd131d318e8c084ed1f0233521cec55b094655b42cc879729c107561ce81d518c5007e00c801f00dd38ce4e589d3136a)) (q (ReplayFast.packedGroup 6 0x136425b8d1b1e2e384c7f78d111fc64f6407086930b561cf4a0a8fcf09c2127c44e8893107a1f9c477918f1f92514c149807100fa01ec2968f931f4a464c11e8c0305023f045818a01058e0cf239ec4cd28f61bf43ce880109291b7e9a58e128c3350440088f17085e3aec1fd8fcf1a363fbc97584cd1fc61a4c07084c91a22186426f86de8c3300fc5c1805f00b6066ca104181805a1c0c64c40119fae00440c08ef3086e444c2298ef3219e44543888619096e133447d8693222118669a58591a8220552084c4bb16ad00460c08ef3086e444c008814b00764d2c7b18d81099a3f5c88a8901222100460c08ef3086e444ca0881811de61cf4886843722263a147b18fd70b9200ac6be92c7241e114c88a84c911e2240441c882b22220034008800b101613346778109020612c404a817d10ae0d342c8861899df3f5c0fd8f63214a037c98b476d826a2dfcb0c473bac7e46da0c0d2eb0302047c7b141819fae4bac0c081770e764efc88a473b896e45f4478418183023f5a36fc49f1d0e2272141d1b7001642020c0c73d277e44542e492eb096e00fc6bd8d7f014601c403f88f1120240c4411882b1052209c888861f106e202c47088d9099a0a0c140810322260a7c2a98181123618e42d090f30e761b7c33387b50c960e6c1c882e722e11cf622f873d0eda4baa3c1d47d0f05339e26692ea99a720ac01a8cee8edb109c21891131a364454266911109b23d8c4808fd68e7b1cf421a967e8e7b1db477c44598d9a11620b0c73d02c1210e2e48842857f02f415f4beb8032493a273c7c517d510663cf84e6847302dc20c416b82d64e12119c2390b6a080c2d5921d046529560f68a54878307ac1e04531890e14c263cd6072a79315e7588e2a84cb0994b434231840a08c2613c1730e9e567a60ec6cb2b2d2fae3a1958488b30d4c1cd84588de71bcc3964ba9a34a53ea5d1c7110ebd2cbe0dd812c941701b49258a0a9563152c98586ef117a09fc40995e905312a9622f933095470d04b054a87811a4572528c1f72a29286e8d2963c941b195c2464a0b823244f22f5cddb2aee095475d43ef89da13ac2f583ee93cf4fbc8c283d8937700bc01a8df292a325443de87b3184d25465e087af178924465e08c25066a2dda483c29d293a0a6247cc03711930d4403747f1ad220c2a3c5c30729a64fea3b7c343060d001e3b793f91bf623e43b785cf07aa006c00b801507a24fe46fd8007092a527c09a93e5120d1dbe0038cfd1ef21fc46fd876f1d5e1e2c24a848f11921e76b03803b00ae2e0c227813503ee5b723b7c76f0f173dbc1ff8f788edf3c647bc85c51ef61e2c96f8823104e21d446c876f0f3a3d7a421c42f00ee4b7c044861d085e42a429f92b2800f001c6fd8843120f0fec7af48439e6a3dec4218eaf000e37ec78c809d1eca024447cc4011edd210e01f80071bf645843f84007800e3d7c9fc879d87f23de2003cf3527a2210c78c93f91ef21e748168f7b0d0a1aa43b58091091a3d9421f93ed11aa237c43a882d000e083a421d3f90f173de43c58f188f3b4fe47bc8f7b10863abc3ce842f1ede3d9404888c890874f642d685ab00760f4c9fc8f7910865054464c3f91ebd210e7bd88011eea137421584a323963d92400c4cd27651fce0409607006e16dc8aa819a8fe310147bc47eb80aa01ba3cec4351ef51e2e12b8f348ee747f4037476f812218ec7b2476d885e44323b5c7cf2c1d1d6613a87232b351c4e771817f1e890cae0eb832b29551c263aa93c88df7416c3ac9088827704ec193418f83a6063a2ccca5b2afe25aa1d5d42f286a42820e9c1d30e12045c2cc41d387561bec1d783a903a64ab4346941d2dbd1c263ca96da8757499c0e983a9075e1bec9568117075607640e59421279e0bec0ab43ab8f3a0eac3ca83a91a5a1dbc50d45998df60ebc1d481d3255a1e9c96984952bc634ca0e9c35124ce4f84a0486fb24ce07643ce87950396074c3d183af0752135426c84ed0a4a166408c89270eda2a1c69b46fb8f4e1e54934868285ff0bfc69546b98d1a0eac1d683a91a5234b41878aa3154905860b093508d3b08b4b5c4699ac0e5a22343c3992495186e0f7811706aa054c1c5c1ef2c0e0e2c9c1924b0142455230cc9f3253e271a29bc53715f614ec56945378a5e14da2ffc077265517be07786b9264a0c8c5bf44a788a212ca20fc61f234646521f5d2ff0d790f8e4dd90db27423b8a18cd4770df50b567d08a0a85634cec48342a78d26339a08ac11517460a9c18c83eb244d0a9e18c82b1244d09be27e8bba847f4d9458e422192da107c529826f04424674169823f022a2e8c3668377271a2ac415386be847f04545d186cd08be0ddca78869d047e3062110c11517460ddcb14822105aa29b211fc52b2c360cc448a8bea844304545d18377246604545d187c304de0ddc11f877304420a7211fca530f7209bc22f811517460ddcb1485ff15620b3419c80670a0a4ea411f8a6884df04545d183770d0e0ddc08a8ba304de2ac425383e3140e29a2253c6cd06a611669c6925a84df294c08a8ba308b20cc419c833304dd1166529919d149604545d1837708b2107e91383e3083e29a222cc5f7090a27c494c8a610f821b3443688e510de2194ace8a3308b253c4b1c84090a564b2453342a7854e125420f831914d90a9e22f8a53059a) (q (ReplayFast.packedGroup 6 0x3bea1f9c23507e5130e0ce898c8967132435e43f1885e46621f2c0e11b6d0f662e3945e867b2cb456582c313a509961668a4084b30794a2e42518eae171c2c24241a21e44942178efc835705f469641a38e1a001a0cfc9bb1e2200b470641098c960aba057cf331e12067c0578f2f021210c42158f2b03463ca20cfc23d04ba09146f396eb1e3504260848f331e1216ac66b80af033e3cbc33383f9080a3c9c6f38091295a3ca44218ea30f3a12520cfc109033e068ea3883f91e4d067e79985d1000e02bc79787551e1216fc794861d108618dc75188db11ae4bac47087db096e1c3435b85a50bf502be7998f090b5e02bc1e98dc125d600647968ea326fa12cc96f8f290a12208c2178bd4815f02bc084c3ff1e5502be2e88007099a3cb4349870d096e16fc35d8f091e6617c466b88f5105a4b7c75183f91e4e06ac6e38de680e71a4ca21400f809a10dc007807308a64412039c00b009a10d400784370122114c88d400f809a10d421b800b021202bc039819f0122446c93884d926fa3f7488b8693097649b441188291126238448c800f21e9067e0058437086a04240578073220a49c426c937d1f9e440c25d926d0d2610dc88288231052224c470891921e2003e0d182f5001e519c8d8879a815f02bc21b800b0992090404891052206145c266819f1f9d090621a84370016446c88b8517099a3f740cfca4f1072037c0074109a246024488440af8986038421a800b10723f740488fce80e73dac0488f5c809b3aec00580431df210c4780804d1dfe017e9be84cd07b2005c00c85b8809b013475680431df210c4780805f1e0a360401d84bd006a01cc2f58a4880e703846ac405f809a2404756404d80863be421894111e01010e00580431d5a0244778804d24ce3c14a0485c9096e136426a8f011dfe1d54349810911de23d4449882d093e00148cb404d89be138477f84d5245216bc61b404380160244778804326960042021c00b01223bc422f85c9198e332425b805f1e0a23c44118829104e20dc3ec88e111b2334c77f84cd1e021d5448d85a10b4e1694348868f0e221c2c31c8ee91daa19a4465888f009a0fec03980431bb50136204843f257a4c8c07480af05023b0a021c043009a4f3c1368ec080e713f41f2405f8ba24f64008c3fb1bb5002e008842f00b6002c19e861d00be5044756405f80be114c782405f91e2334c411882b1dfe21d440584cd2696376c48f800d01be3b745278509082a10fc1fd88831de1016e00884270016346c02d9123067a4bac26c84cd1ed6240488b405b80160cf42e4805b1a3650449758007099a44ac25e805e80d309649f4405f81c2017c9f48d1b1891017e68d8dbd007e4d2c0c784b7099a001c89580e100be43b40a68145149a064c8b9823d27d1017e9f4823d04825bac80e405b80160cf4034805b26964f6426685af120213246cf88f1104620ac4148837101621540648103001a036406f81772162351ca57903500fa01ec2968535232608f41af90df00e60bb202dc0690016016c02f819f19ce3a4a0cfc3fb25d61334881405f92020cf202dc069067a00fc005917925d616ac266819f07e2007402d805f1202367c128419f80164bac26691790b5e01a401f833d002246044808e93099223c4411882b106e202c48f810301b2037c0bb90b101460bb403f835f241a40d2034c33d0b92002ca088cf5033e45e497585af096e13347b881ab1bee099426f918100d21a4c4118829112623849f1849f12323cf406c8f57070a0bb2132d1790b5633d401f83f1003a016c02f82518336028a0d5d1790b564bac39e9414833f0cf42e4800b282207ec008861d07963d740cf8df7269612dc2668f710d2613840d588231052206c47085dd1e3e5bac13693f51e9506ae34985c903563d5c10887cd123106aea2995eb0a59067e005941107f63d72034c02f1a3e0832005c011085610bc780800b031e3a54008842b00160cf42178f01005e018c933912f007e17241fd917925d644142d585af096e13540349127041a1a4c4118829106e224c470891921f6067c149944b0146508481b807107e214d426f918106be4f8c17690b480d308f42f6825080170044215842f1e0200fc7b9806926960f642e8912f0992002a034c011085610bc7808069277e44ba034c4b70d5e1374008842b1ee601a419e86af006a10bc780803f1b5a172430c90b50d56002c0d5820d105620a440588e1020616840bb87111fa605140a68a4c835708f49e796eb00a60144a108df103de06aa064c0350c9d0126404882911e1002e008842b067a00d403485c90c3242d474a80c90016011c02493e92032441411e91e904c90326008842b067a109c2178f011d2a01a401f80c90b9200d46d58daf0c3a08348db882b1052202c47081030d7a16840bb86910d1e1c2c051807f206e138c619864b059645c2034c33d006a0044217842b1e021d5c3a988f11056202c7248105001a002c06e80df020605dc36f80691d29032612a908680d323c441587ef104620dc87d80351b5636bc1499037186614d484382a306ca095443080690192070a36fc8f1105221546d693d91a8e52bca1085ab279e40dc03e807b047a30cc8c9829f21ca566c039c71100e50cf6008842b067a3f9a30cc0df0d2a4be219ec011084e3f74008842f0c3a3aec30c86df099a) (ReplayFast.packedGroup 6 0x2efc3dd867303de2c1c1cc952b2496018c035806d06520c0c295956f1b9203bc04680a522b91c3e1cd89688cbb3eb4169826f17861c2c0858485048e581c33086630cba598c2479363061653241cd86728e17042c123810d0236047c3738bb90cc6123c27f94c9177d1b9eb7193668dbf5ab49de46b9a96208943cf8273057a04dc373426f8d7207dc1698fad0216091c13784fd17765284362c12f00d601b49aa426f8f3e1984331950904dd1af608b8691960e0e6434846b985a63eb42828bbe8ce72efc5e28b89022a294c339815d0dde49f4950410b82163eb484c438f8b9e4942085d38b071e042c35c85052a751ae61c7810b0a0a2b4a2d4d69102a9076e2a581da871f091c3e7865902161c0c1c7868287bb040417d814305390e3e2e793d923724944118d2c70c81042e1c783dd0d7242642d482470f92042c8da83490919042e30196070bfa1f2432c87a90e8e4a0c9b296a7021608c22d4c1010d72091c84c8659071e0f742fe82b92c0e0a2c2d4862506aa2ae235cc83b07b919ce8bb8bbe87bb2b5c4f082d1059a30949c58bc2875729b45d08c2912be2574987438f848e0e3c56b89e105a20b346128f8117850e3e1c795d3048d0e3e41d9098848f3eb41d59097048e0e3c1ee876b0ce51aae3e78a50848f091c84b93f92a351a46036824a8ce714149024669a76218da1eec38f07b9091e1c782470c9f2f0c2818bb8848f091c93089d6848f0e3c28182468c732a8cab096908c6f04043e196950d05182693e92fe8a431824947422d86a60e14116438fa12e286c1d542518a0a2ea44f04247ab2a2782122c447071d044ea748df68087010c005908c808742347d28097047a5bac1228f312822502470c84370086044ca224245812e08f4b758fa5048a421c02f8453210624045fb42459f4a025c11e96eb1c8600bc2b483a9211a10dc021944522f24bac9df8177096e2fdc3aa86c5207e0c849f3870722a10846080803b27b24d2c29687dd0b5a174421091f90a41025e1228211012e0a5a108c10116ca3df401b8145029a2934080823d16ca3df40a280f300a24f3a04bc247048a084404b82931c45025e08080970c9e2d947be82110e1a091401b8637099205140a6824723fe1d5c2d088f3101618e40814211848e09443a68211211909461498244842318dc1238fa5006a091404b864f099208444158829104e202c47088d9020609440bb944500b505f60be917d11cd091612382451f4a315c31b80970c9e132484686730cd1091631b8c570062025c32784c9048e1c342e18673048a3e54346d3f127a919ce6228f7c8cd331d481f4245848a3fca327c2471f525784847463982ee293204bc6370c7200d404b463996ca091c7d28639047a0a7401b83f92a8e3e6a04bc247075218e43a6863716ca465c415880b012e27a47c3463985fa3df231bcb651efa052c12395c91e6102be0578f308c531a148a043e1823e491218acca50629092eb0396b0848f08f45b28247069a0f84956936504964f4431483f5091e40521f0c247047a2d941a6824b007605140a6801f2d3a3e2c080803b0fba14b49ec90970b5a002c8d4914907c118a68068fce8bdb4cd4aff424b96ca08f49e8825704960fe47c1456f8ade3d5c2d1d269053915be2f6856f07f23d3a2b7c6290be23d642d1856f0cda3c922d1c10101223d449ec85ab282a4d2c7ac842f08563a9c39e8f548adf040431493d90ba2001c9a585ab282a1c342f893d1180608f47ac8f0d0b92168c753873d1eaa1dd42b7462987fe3d4a004c837105e002230cccdd104517b62028dec86531b4c92e422dac521bdc19495cb2a5208b436886c326f1100e035814e86df1ce43d9836f066247221b7d3c51082242407d88592d260c1a0d6c86d11ca21a447686330ce6170c3b141898a7e1cdc0af81e510de21a440b886511da47340c492b50a2606b4070840285630a1c1b781d1056117ae08096e68bbb016c7f643e1820200fc52643af80d601b40b743ad9c9e52bc14e43a98b92171484642ff83de45aa127c2cb015659620ecc659296d074e5068494839720a447082a683570f2c03b83e0820304040e59278820304043d38795075e0ea40d581cb03a604041d783a906ba4b0c7ff41cb83a604043ca81cb0f460ebc1d481d9049e0d749619139124e14149089431169d093e0ec81010f4e1e541d783a9035507660ec81cb27f250920e9c1d90396055c9fc81010d1a084c3d38795075e0ea413a81ab8d064ab2080c68d1a0a040412283ad1a7504061278d2b05fe34fc17e8d2d05fe34fc68281d319ae093c69582f31a5200d42ee8d3b041e20ac40585c501be040404b81ab1a6e346c65b45dd83a607640e593f902a10bfe68281d319ae172c26482ff1a760eb46c48cd31a6a4ff469480df27d10eb69fc8c6c85ff34140e98cd7006a1a34122820f1052334c4708d351a4a4ff469441d385fe074c69f42ff849e0bfa0e9cd0503a6322c69d8cb7049e34ac1788d290d2a1c3447d84c5282234da127c331049e34ec9fc943a849f0cc40ec81cb049e34a40a981d305ea0a72127c3ad28921a3416c824f0be20cc410982750602045c35c43ad8d1a0c3c12785f10662084c1d68d3f0e4e1c3c13a8aac835706ac66b45b980d601b401345858ece1da439145178bca18a2062ced7018a41f2270c0c30196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7bcb03924b2ca10c563bb8314832700dc0c9870485ff1f3c3414119ac0e01b403584da8177069c0f7934b007604642b39381237a0bfc2cb8791028a1a0434c806b0176084422e469983de069c9a58567023200ec17f960711f2593a340d607089e015c26d4119823250220d3c117037e04c490781ef07321a640d345218a062f0a125c11702aa0e64b01803704950bfeb0381ef0ace46f408c8c3525621e440aa8153006e04c490f859717064532100c7dd06aa1f7441d82ff0d021484b558b21152e1f741998801160a08046b1468185fe17c459087cd169a1ecc4cd81e90a425aac54b80670fba581c1de886b10de21a441a880311da09a40908213167a358c32f87190d5e1b0c34087310fc228d430d81ef022e0e6409793428fc31ecc3ee837f0ebe14ac2a595cd168d1c6659085212d561f345a682ff0e321f744cd8ab92756560c5a48b4725b628d238cc7b3133607a42908a970fba1bdc37a8719160a2d0c19983bd10d6213c9af82d92b760c1a17fc521152e1f7490a82ff0f1e1f8217fcb210fba1cb437087cb16920bfc5a347e18dee1fca3e6c7dd0d7f0e6c35f45218fba1f342908b488f9b266c3ee883b164207a46b287e1168e1f2cae6852b0fde28d430d92a725221f345988b4d168a18d464047ef8fba20ec59087ef08b22d323f0c7dd10762c8417fc7dd09f22d0c37a813513361f845a692db05fe28d2400c7dd06662c1437b925f22965a0c3f082d9146a2c442878b4c8fe75a3404b47ef93363794598438987364b64b6183892d05066e2a5819a8fbb2d2c2828b4709fa2d0c09a81f7187903d609a81f7088e112c07a81de8fb30e4418547cd96422c447c4837b254e2d323d3c5f1012d1e9674b917b1c811b5e36b86c727791e8e3d792cc8f43101475d479d86a64b823cdc0ad2536318403b931c8edb25b4530847314d50406080876c8e7b040439e47958202464a3b4c1010f391d9e08087f28bdf04042f747638202469a042c1010109021e08080868b7b04042de405d820201720a1c10102851d360808a4c8a33040428c4195820206523a0c10117151c9e0809370846f040411b462582021892311c1010c4503be08080ee81e7040407940e78202039a2f3c1010bcd1c8e08091c08a37040428d444182021102385c10116fd1c1608087dc8df304048cd46ef8202215a362c1010f491a9608087a08d47040435240f1820203c2350c1010e811a4608086a28d0304043404581820216020efc10103bd19ee9bb84a31f3119ce6238c5517a231a453a465d998a319a102c20500fe4b4c102966d1a41081603f82050142045c89e46438a96079c98591df1a7118f6080808705210bfe08b82fe8c13045cb01448b8c2a3794548446b8202494a1d5c1010f9618f46f44023802e008c37343678b8a1be2159c8590cf5091e4358867109e21641b3831c833722f440988bb10b2182469c410b82160d440cd41b583c607944e1419b833605540da810b0336091c139822705664a141448329ac0e5a42159d607016a322415992f325a90946080808701cd066e085806d00d606d49e38667048e581c63f846b044a09c4932868506521dac3e1845f250602f413f848b22aa0a1c26d82510756190c19a819a8c872e245298bbf0dde2f121d5cb6714862dd43778b7884a327841d58c20833704041239607021601ac03681b518fe11ac1388329017a4994245819b038a039a0cdc101048e581c085806b00da06d463f846b04e20ca405e93c724ca1dac3e1868508be4a0c245915509b60a1c0cd827f0f56077c0f083b910ce21643218667021614141d582508c872e7453492ff1845136e08081ef2311066e080810b06ee045414e819b2a55122e8a7824688d7091cb5781b486531daca76431383ee4d72137c48508d627520dac10b048e1ae4383826f036a0e6c808830306161a8436b943305d906d613781b513be3eb45e081e9048e042c3838b9f0d72581c95196ed0652122c535831317f64a0c9b2827f25fe2164433890512221b4c9db82711805122e0f78b070732282a194c1b5021609bcb038c0706521a445354329848e3eb438381b5173e5bb439c92a312a2277c5e081e90aa20c4c5fd928304fe4bfc99f8859121213243af4313848e1c1c0da8b9f04de10fc1898c3b091e3044a6484fd18490c4e4ef895912b645049878c1e84df091c0858fad0e0e06d45cf86b916ee2f0407d810d0236045c08f86e714d6301c321866317f615fc137895106265bb2137c705048d06d6123810b1f5a1c1c35c826f138626dc4d687bd036a03ec086811b022e047c373811512da275c32187910f32198c0f289d50afe0ca4189960513c50c4e0f283a10e72543c2a8848b24b20c4c26d432982ba091c35787052dda1ce4a7941b5836a0e6c808940d061506d67d6810b048e1c1c13789c30f7a1ae44d689b72dda0dec39c83290d5e19744f086e50be60cd438b88fd120606d4476887104261d7c43993650a56277424795c08cbb091c08586c30da21b7a194c9b70e720dec3de83a1135a042c12393632cde25b416c93fb02ba07949d3885d10c22164431884f10ce557419a89e12baa27642be86ed0256233c0e1831f0c860294ae2426f85a63eb4085824704de2f0c385865d065207dc36293b6865304040858fad05a609bc5e1870b0e1e197424282472c0e) (ReplayFast.packedGroup 6 0x6c00a83d109ae32ac93381c103721e5c67983ef09ce149617e81ae87df149429181cf082e0fba273c57b0af2305c5418095140906e60b38cab242105b60dc816d02ce17440dc83d11956135c8b0801708424ebc14c913b0bca1b2492141b9838206e46978d8302ce499c67284531aee05fc21b93f9192e030c04c87f7105652e468341b982ce499c0dc8cd908a610b467841b982ce15fc22981b9096e134c3978d9b2bb2225c43d84111b6503b62bd8ce51aa6341c0768d74897315ec6868cf11aaa03b46cd442d885a042a24dc78d0cf50f262238057079110362bd946707f6225c670887b0122339421695de87cb10dc08541c182ce07049338cb0838306e425b816709a6174466080e12bb2227440693d918fa00b408241b9a81a059e0dc83e502ce49e49a58cc9080a31f20b3c1b907ca332c0b3840d096e070466084cd1986139c65d809119720fe41fd8cc927f231f20e0c1b907ca126c658840d0af6070224dc1b907ca332c206855f19821a4ca0484b709b2126c66188930eaa23bc35b8c8b19910f9601f95dd007e0f4c1f284cd0972101420683e5099a12e41fc870d0aaa0f942668167081a02442ac8ca1192e139c654455982ce45e42d59269007e15ec2bc954724d650546018769094631ba2aac40d0af615e46498d611ad61d542738d570b6e16840bb855911e512e625c816724d210342bd85791b7233dc6d7875509ce35fc0488d6707f6329c2db8d1302ee179c47843e5897249a4206857b0aaa101467b8da1005a0f922aac4b909ba059c93485551b4232741fc93d91abe16ac39e94148aab12e4934840d0936225444f855519ee344c07080c88aab15f42bc870d0a0d12e60c79269081a155425c85631b72344c25d849b113a20b49004563a4d2063c2aa8405097310343498ca7195212ec386849b112623bca0884b9194115562af8167031e49a42068c9d1b4a36841fe8d5f01225044a048d751b3612dc273c42b115d12762db87670176112c24641c18f0632ca0b3c1b9197e059c25b92ea82cf07040dc8cbf081a12746c5849b113a20b497584d902ce23c4684449d838206e46738cbe838336343f78d95081a06e465f803f0382059c1e9857b22f216ac2d685cf1b22342424e842b0f0635c46c591cb09460fe42028d5b282a326a24ec7550aaa22d44799392838306e465f8d8d0fde365420687550b8e070426a8d8b2c1a126a0e0d1370b9e3644202934b193506e60dc840d1b2a07046c68d09098a139a0e0c1b9081a36540e08d8b00be35c43f98d08838312ec24d889d105a49b468441b98372202430c87e1081a07042af849d19a233c4273c7cd284e22da24ec40d0fc2186440481b90382157c24e84e7012235841fc8daf27f20fec65044e78c321f84206857d0af21d5421b87cd116e22cc41688db11e2245c6819479107a139c41c449d9a0e35dc67287cd093a23c22afc4d52811070602f84cd24f24d2c6bf8405192d06e640486190fc210340dc8d750936227444b882d11621f346bb941119ca23c468341b98fc215f42bc809110861df40dc947b181e10dc2af8d6109ba322c0e0455f8afa15e42b18840837302442af81b88efb49e49a58dc11b42200464e455fa7121e3c1ce41b989ce18643f0808d081a06e428e41c187f236ba0dcc57d0912157c0dc89d9140618d44ff41b98f1206e40e0877d0afa215c60a8c0118221d542ad92771b36343468e92de90af0254540863514fd157e2af81f32d8a522a421c57f0af615f42bc8843181a3164618848918b627ec31a809518be46cc53d4843812251ea420ca7d012a27f241ecc0b0946305241cc8391809202630c840d10121f8241cc57b0afa15e460784a3182d20262bf841110fa1f7c24d8881105a20249368d0b099a49e49a58d13080a321a404c42f0afe104443e88b30aaa34343f9c57f1011186620684b70c325024a1546198fc210343f994110c31202620894271101186625b84c90afe49e402f8cd1269657f467295ed0c32371a3f9c4b7282213243f9480187fa357a3f9cdc119d91fbe262840c8e5f01dc2bf857b085a575c39747e18fde1f846b587f319520fe49fc8db88fe71fbc3f083fb1ad51fbe20684c9098a33eca088db28fc302446c1840d0fc232a49ec85cf1b72345464a882310ea224caef849b085a36949a584cd1b651f8603b840d0afe15ec2028db90b9e1fbc207887d0fbe22cc24d8da50fba1f8467d47ef880a36e42e7802b081a15ec21683d1237236cc67d84cd07ca36923f0c72f2bde36ca3eec4d5186d1f3621b85548e5f15ec2bc842d2bb5155e2bd8579192e328421685568bcf20ac2acc8b50ab1127641688b6882b598456282c3164d10362068dc2879312341e4858f0bcd103668b87cd005e17243ee8ccf24d236fc12e872f1b3249a46df857f0af615f443a889307fa35b40488d8725d618742068415096e10ac0068db5093a13346d347dd8f9a1f741fd8d6c8fbb1f346cc80911b0e02746a047cd995a36649fc8dbf0f9a1f746c347cd8f9a333c21787ee8f9b1f846c387cd1b6a10ac3f747cd9b324d2c9ec85ab24d236fc39e94150f991fbe0858d408fc336649348dbf0fbb02443e6c3f91ad916f6adc8cc52c52319c2e68b3f0b79146e908933303ee1f2cae6851b29911c667318e5b086a373234cd2c708b51a06005912089b7)) (q (ReplayFast.packedGroup 6 0x16bc01d849d28a606942f0807b060e0e6c1c285ef03ee12542b8952f0a51027618596571cca43bc04e90e9007641441f290d326964f6408585ad0b625a3c8ea91cb010216dc07981dd089611448aa81ef01de4d821f2c42b021502760dc8fc5013a43b42e296571cca4d2c25b84cd21c603849f481fb847a5bac04b409da1de4fe473292691dda3f14828809d07f6434c04890c683730f940dc8453000d06e67a68f0b1e4612946f581b924d2126c75241b99e9a0f940fd8f451e96161c7528ce7037112967a683e503f63d149fc934b0b0e3d2c26681b91d490f9679184a51d4a3d241f28f4c894b3d242528f431e9a10ac28c44a583f63d140488f4124d20fe47a541fb83f612949348ea483f707ec7a544a59e463d341e6c435021507ee22f84a483731abc2f88f4d037237ac2c093d90b564d2ca0a873d09b906e600383fd1e823c2cae78f0b03f602447a1861d25d612dc7a38693079a00fc2e088931036176478e94c70fca137c24f80d903711646b0385ab0b661a722c3cf4b0a3210bc21a8f431e8a02442c0c3f91e8114660858f22894b0ffc7a2449b813a0fec7a18f410122042c21a8f44863b085448587850639044e6f08112827708ac09d44458ac609e220cd34709350f062b1868485930bdc90c41ad8592299427e81ac859306b4252841914a506b60d6835514d908863a49214835b29b40d6883b14a506b60d68a6d09f2088453241ad94da29a4090c1212a46294a090c121035a287c1e082c914c2111434d42c982424e7ca644121835a287ca64845f12da248c53080672a46294c09087fb22b6222443682c9088b0ccc35b42c992da07a4056810b077a1a643bd929514c906b6ae681ad0ac6114c60141ad86ba1464529822103ee06b45378c3f088a47bc1644445891e53220d6c51914a653240d681150e0e11120d6c51914a629ac3de8c7714860d741108a650dda25b40f483a52b9a14ac3e5810b0776219c43488ed035a0fbc3af864b0c921abc5198a6118061ca405e86070de24ef20d6c96d0a32294c0f48a6b0f7a042c1dd886d11ca21bc447835d2992117cae6852b125a24c43c087330e721cdc39a8679035a292c2f8879b297e298416480bd259d14660fb9394894b0d341e384a488331064252c50514d108861d8896d0216581c09a86f52b2257541e087c90e521b8434f95bf0ac654d430186530d42161c06b8581044207dc3a38a690292120c94f441992da04d40fb8419124629842cb84a50d32018ca088150894b0cc419a96771485106620c8c3b0a06047c531441994d607dc3dc896d026a042c19889f110d621bc43688ff10ca239420c84a5090a26e42f98ca30f0a1e0433a87171466140c05e8a630dde2434621815b14de299c3aa8513092e0d4411a82bc883325b4535833113e221b4472810b14c21db49468351143d0f0653583c129921064222c2c9091d0f061aa8a690a32231c438896d2b220f6c2228a61125e575487b83b10f7a042cab5811506ee24bc49689310cbe0f049678a328a3325b453486f5240613fc53192ed275a0522222c48703d21ef408580ad0c92486c33b8913088a22442f8887113e255ac198875b2d2e29ba20cd4c9091e57343e581f72baa5644331851928590b264b68a6b1466323c50f94c908be1ef40f4892f02161064ab582c910de200c20288aa883307dc1ae812f0f960ec41bb81150b22018c035806d075e481c01394db03be17c4396921528e610622c8c5912b991a6ea64845f14d625b44f8886f10da200c472869b2ca628ca34dc96d14d627c4435884f0f96299433180bd0d3616043d48a430256571a35bc34914851a6e53284f51116298a34cc1e9021602b423693a9238a1d943bd87fb14da222499795908bc30714afc4363ac0e0d8c2f185e0882b10546cb898a8cf7030c48e42778ac609da314c055012d08ce119809681af581c09a91dd2422054c02b852d01ad18661b986228c0b151c57740f3a842014c07945ff891a14b405d94ae8bcf0d542bfd60724d259ea2bec6f72d19004697480111de10fd62be8dd507ea37422bec40107f63bba2bdc05108b915e6b7286988ac74fe430291b92a391566aab84f90a0a304a270c47510cd0946128829886d73d1486e890121a905d61b5817486d30da414c40c589c20312065d0bd019638921b4d2430c560da435640f380a203ca2abd57f2b191556b5b82cd1511092612a82491e0d149e5eb850517b5149638990d68233046498d451ba47648e48fa81188037006c34d44e980364782273c01b22e112fe00d93ca8973006c9a9449b803620720e1c01b038511d600d87e8881b006c46743ef803620821cec45f0c5106a60f781a9280e074408c923e848b17fc8ba41f1a35e11d423c89f2838305a40f8418d8bc6063425f41b9aaaa4dac9c741678a4e1e6411c848e8037059c2e89179003505b637a851a81db0e743c7849a8037059c2e8926727b205540e0816d02ce17441e884d724ce006c29281670ba24f640768c9b080a3642076c1670ba20f4426b84b727b232ac93381b905e603b43c7923c81db059c26b84b709d2024417e84b901da1cbc6418ced081a336a0dcc57d0372329c6d78cf707f64ae46b382451afd06e620283f91906324c12285568037059c2e883d109ae499c0e0857d0af2006c60785251081006e0b385d107aa) (ReplayFast.packedGroup 6 0x4f5c83f40bf80c201dc795804920fe134c83b80e1096e08f483d93eb1f3d018603b8f2b27f238f40168061009241fc7cf913f278620ac4058ceb195641da030d3f91c7a012483f87210ba20fec29b40498092018405f93f904b502fe03b8f2b1f3e00d402490470b961c4464c90770d5e0c1c16c84c91a62362442993e9104620ac414800d01ba036c41b880b11c2215408185a10d760cec28781e52622169c347830d10d621bc3c5884f0386408c18f82a90509018603b8f2b0092411c3888f9f0b9600d42648d311c7a44fc202828300c201a4429907b105620a406e80db03d249a440588e11d9e040c2d080bf09c24c42024c0771e563e7c024823d1b1220ac40581911c7a05f448f905501be14620c8cf9f0b9601dc7958049047a362441488e1006a13249fc907b0e1a148c2d090550eae41f2024c04920760bbc82a817d1c7a4fe49e8819082fb01dc7958f9f0992101483d926902fa3b3a024cf9f00ee3cac06f804900ee3cac7cf84c927fd0656284841280ef322c04480771f3e41ec2e2926720fe1c340ca903b27aa23d44168bae832b322c83d926720fe1c3483e808900ee3e7c17a90550eae4f6c5fa40899d1a052c12d4077896e010403b9079098a4bf483f40778b0241dc645854d04b6010425b8f9f00be57942d7935b2b02142403b81a1026a1d340f081c903ee0e6c0ca4077a0d641f4767842925be01dc04445818976499c83f454d8a9a052c71e454d9916101483d453789ee417a294c5cb0e224f740304523841e20a447093d50a330bbc81d44f78bc60822274c675239e5b1a272ca552af62962252d423013509c6149830a84571794104413798a62f44b03833106725344570813304e231340fb849b045602c492681370f3e0b8c139806d00d64d9c013863d0e160a62115c1332c0e08941158be52d2203ce38580f284e353446298bd102660ce4570833113ea07a43dc84a5188253ac38095a325962e9410095a7042609c4055931b14ea0de40ae838f23ce219c3c084b8894b13ec629449d989a11f4603405b80b63dda004c009104503b62ad80ec893716cc2d68208885b04d498c43e584fe455a1c7c2c72ad50d9e1b3836d8b9e4f64b1d43678b9e0f5400b926906ce082495d85b306da5aa48d4436d8b46173c1b382090cfe1a942ef92bb07aa005c9ec926905325b2c1b643678b9e0f5400b9269053a0a641b386910cfa0d4c8f5436786da059ca6b96a886674fe48af8ed4865b10d4026432ba0f61a0408542b98a46522ca2242a38a6e2b443028af48543002c896428ba68a2bec2a68ade808f2e6474f8ff12262424481c901f005e011c1508366848b2c0457c8ac92cca2b5a10ec95709ca46ea064cf3718e20322104c6110ac6182a0f0c03f1a45031e06392bb289e535434841dd905e2124a2b9374838f449477e94e70216090421b911f00be446477e80332246083c415880b282233ac0034139806e0a7200cc1dd0ac600643c787d1038e5abc2f285d70f861f3c0b38659129e588c09c8833263629540aa827f050e4ccc50c80fb023e107428084f30a8a2eb499f8c6a838f00643e187d10f9e19fc3c7856302ce19640ee9623242e05549058641250a4b3c02e883303de4ccc0f0811f038d07861498b41023e13da00cc5630cb200640f080390ee507862b18167242e0e3c320401980320c1c2b181670cb2173492891430579006632c81dd03c200648b041e18d461c1c17641dd8ac6059c32c96072b72077415e81d70b9e0cb20eec563071e059e1aa95d30bfa158c0b386f71572189494291ab288e0caa0b3d5d30c0617f42b1865905721894af9828b277103de12b820881df0dfcb1740c9931e274419989b0813b13349a5409b8136502c04e409b8372032404d809101ed032635780ee81371abc06481b9269613349ec85bf0136059c01a91971046209c669887511b23b94870863b2195059e7e18fbb085e3ad207bd3d9269613342df93f901ee3ee41fc8fc081ef00d48cb8cd3218a0fe486f409b813a06e404d93d901de042c7cb937d01ed026e04d810b209d026e04e81b901364d2c266810b1f2e03de4809048813702742e380c90372026c763904b208a00c40bf80f68137026c77390cd006218747df88cd0cda4fe4872409b82ce3b8404d87f911be167c33693f9219d026e0bf80310996026c00694911f75059e3aa84cb0b8e45d446e88db0fee23840b3817f00624f4a0b3c75527f24b9c2d040f78eaa0912077c0c926964fe404e84dd0e5603ba079c087053103be9ec85b1269612dc9fc803b01e645549228153091a074c0e480f701de117411e93d081ef4fe424a93b127b216c42d6934b0076024421093330952009c02a806b23ad03ce9a584b727f214b411e80ef01160a62077c1b901de03cc8738eeb0fea4342079c1b9006a29244158829104a202c47087db0206399c386821d0b421d543c9866d209503be7df8eb51f7610b47cb40c980760274934917925d616bc2d8830b01e64f3c11e827501de0c1c25b81b909ba178407b81dd004e01ec03f81670fca128c39186ef1876078424a8aa729de199c3d581491a9a3f4c82590e71f7e43348178d19006a032461984e327be036c06e82a3054a1d4c34784e882cf0c1c07b80270bc2059c8f693690955059e0b3952f269103be934830b01e64f3c13a91790b62))) (q (q (ReplayFast.packedGroup 6 0xc5c4c7414f95ae053c54f81c516020444515898f24f602ac57e937b271615520a7c1c516021ec408885892daa28ac49c83c5050e2b2429b837f131e4a0c9428add0392075c05c80b508e2076c94f833100ba043c0a78ad700c630b20e2c111145616241928afd0d2e09141c6898f29360b1419f8ac90a8a15b4a4b815b038a073c57985331b3a245445e88c10662204c8ad8ad72d8e061403191f08a8b0c9457e898f02225b3c515433f931e09141928afd022228ac1e296ce858b0b148b1424595ae0444515824515c6151455b832515fa079c3c388bd10265b346ff926f1591091655b8ad70b120c9457e854d1592526c4c78111145649ec2a48a9f255e22ec61588a3067e091457992c925c6102456e857b80b24d922a6c111145605742c483250d2e2bf41bc8ad708f6152492a91c701f60cc41cd9010864b0444515898f27162b243df8325291e1b64b09439582be04b2192cab706f20c921c4c6ff07110c960ae8317825a2b5a122c7430ac20e52088c98f1f5a2b2418b91b31602091454f81112cb62b5a122cfad159207b418b824515fa46cc580864b250e2b5a18bc2451f5a458a174c547248d0916122824a85631a1c03b411192720ddc98a82b1260a0ba405c969902210a563d88316848b4c844c791b316022b5c23e858906622b24122966b06ee4c542aa82b1050e196414a82e9014257ea02ecae30a9a28ac2a8898f017a2b7423680b5017207240e880a502165b3428a8af327162b241bf87b3131e078c32c8667127624e449b9691190a2adc39c930f2bce06f40ae915715f22044357827f05fe46ac02e83430ede0c9425c454d817653f229bcb0114562bf4564898f1bca2b5a291cab7190a2bca28fc6c30da24ef2094d31110de2194634815f256a4bdc04981290355033603180cc8a33220c7fe44d9891e012226ac49500910fde26a83f688b707dca048a8507a1014e3e7934b279e014c92284d924790fde1fb8361821601241b383608167042c05943f788be58dc06085cf08be146423483d50cae116c00a83f68a330db426a89db018113562b180c087ef4f3c90b40c182160d840248685274603049a584d481830d8450395c1017606b41e3810b00920db426c84d70ab6491490c8c1b024a27845e18c2925ee03046344361acea0db408584d527b24d2c2d585d124320c1c18589e106ee0b64031845f0216450c28f8bc303d214644378867100621648e280d511562ff40dd8b390cc647f415e928307ee09fc1b08ba08a3f0f1c9c584948a33042cab592a50f6630844868c2889ab0db408581552a3e09f42b48ad6884753fc211436d86da1352270cc8b02a91356b3c872a8307042c0c181af035912862e585c92249124e31a87a288c700d467f445787fe436a13dc29f2581042632587fb10064794474810904f619e2224cbc1090a270a207c49322820122128c97d155e0b4c55a40b78ac609f2015c01924c900a6956827d04e6179411d400586aa4612001c4490052459405b8003000a3af40178dde800b0014015802f00060d9c3d0402b816e112400283670006376ca90802b1bae12ec974843f088e374ca088ddd1bb210ac128402b80521354015844728221f742d785b1245248dc1f4934880574ba46ed4003816e112421f800506ce502401580331c2e50447088e15086e12dc26a8e0f0006382c048952484a3377c6e98dd91bae000e3498002800b02dc0148251005e00cc6ea916108ad000e00280030a1612848b4840e88af00cc01783ff1bb5094605b84571c1a09441ff8e1288af00ac2008eb684a300a48b040b788ae0d54b03865f089200a406b9691016e051c0a0825088af0d54b03865f08920214b48829923fa35ca22ac7c92c211136226803500663aaa226ceb900623c52224c3550052279c9fc8ea08827042c71a439d88c65aca137c26f17f611b44ef431f88be4e8cad68468857312dc97e8c728553158c3b542858f66147c6dd428381d218ac3934021a81600840a5819080434d2c141802127020eb2010d34b00421d841d6428380424fe49a584b7073a12342b790ab1f8e43e487a96e9009200d407b85a527bd06469a5811f00760f542e8830a80434d2c08f93d90ba20c2c01083510a5900869ec85d1061616b40108191007658a4141814d0076112c10884210f2a01ac228428381ae23220e5c10b20b100869ec86630cb60644224844d0f224d2c01d802100de14b40e9923d0ace5084ac340218ba2173ca5a802120a5064601d829d0322072c3cf87910f32198c8bc85cf296a0a0c142806f004201241ff9058850b007402884570c461d9c15c4283a6960a740c881cb22f2173c33186570f221e7c01d84cd09aa0c2c141806f0ec611ac30c8456850752d4a8680212156417437d8c7a83970a74af1819126964f642d681cb00764f449b180a2839711548e583730b6d06469df829c82fb042c02440dd8396362206bc0570af502fe09a80d709dd01de0aa96292c0600dc89e4061acbe450a024c06120f6012483f80771e563e7c2e280bf032212dc269907701c20bcc12d93e8817f018483d817d2076037403b8f2b1f3e037c05f804920fe12dc269907705064f4482f8db1291a4ffa141cf9f00c241ec03b8f2b1d1a462a0c8c06120f6012483f840527ae38f205fc06120f602fc0bec4051c7902fe05f80dd8092) (ReplayFast.packedGroup 6 0x1352084c9af2c0e107419881c1160e0fb452294d102124b6c0ec948517020e6c36b830a838326bc0f59607083a018c0368483080622f4460881322b64c3406880cf04020b4c1d980a50376534494281c105122e048aa939b02322912201c9af083a120c3df81eb06621634282838714ee1524aa243ed8ac654fa084c9af040202ac20e833129a2569c2438108849f26bc10080ab083a0cc4aa283ed16f611f4208840329a2569c084c7bb0212093a208c9af2c0e0cc404a8b071489100e198841d088a33542b1801087db551420e833107ca534422d844487cb26bc05d8a45012a078c10080ab083a0cc46b2847f01a604243da87bd17a50f7e4d782d30f7a1074198808d07be0804055954508fe042498643dfac0e0cc45838a45135e1074333948504fa55143838de517020e6c1e2c6d707be50da0ecc117148a043408d89af05a626bc2438589083a551493d82010dce076402443bba4560ede19a8b68870f581c35e43738de21ab2192c5990aae4aa218dd145162e0b1c4de42db9c9e58d205cc5cd0cb2059c95d864101720a7447c96ca857b46cc159c1e105390a8eb03871b195d03c60ef80f1094d0a2e3c59572846b1ce41db42338a865a7c21141f983c6025424941c18ac63ce433441bf801644a2091c3390bea4a241de878528c1012e0cb91b3032e012c05d828a809714ac02581f9032e012c29581c10545012e0df8547032e14ac11982a30246012c1aa857f2c61048e0918ac513162bdc169943d29021ecc0f481ef2c620dcc1c3808d06ee562455991db25a255ac3108a9b0566219a119c0bb032d06fe0cb80bb032e14ac1518afb05b613e45764197857a08d40cb852b037e28b429d8232837f0af411a85530a7a06fc57a42bd846a25d4510855315c906fe11a81970a5606fc2848233857a08ca0dfc2350aa6065c28481bf0a560af6ae684fd00b908d61cd82bd046a0c6c295854f24422b7a18dc235144e0af62959240846b14acb459533046a012e025805c846b1d0c60e404b846a1c0c2828ae7057a4e44b4092ed15f61e3c02542bd846a1c0c573852b05b646cc15142358a56573448680bb00ba13f411a82bd0a7a14ec51642bd81762b6429f81ac846b06fc119855315a203b45674233944603b451241bf95ea03b457641ab90f24ada094c7b1165e4dea015c7b30e6e057c0f283a10a5600ac499810b07764bec9b69469050a21bc433886d0126200c432888f11ca49cc95b869301c206fc20881ab10fa02a43ef8129093d06fe0df864908e6486c33c83fd238906fe34985c7197a466432688d507de224c374849e8057057c0f2852b1bca02549e08c69071220441638331114649cc95b88f7092e10240df8adb152a1f3c01541bf92462a7405e86630eee0af411a83ec82cb045c9174077817607bc08b816517d201dc5628351186a13f45eb409f847a08ca03bc0bb177e273423c8325047a02ec18d8049082a1964b038077013e02848aa81170ee606fa18dc077014208f405d816503de074c24683c50e0a01bc46280d7063645221e2d60700ee027c05091552c890c9605d8bbf139a2f9c7d0847f09a9059605d89cd02ca2f9c24282e3158a3e8426a42e38732045c1ae816f83de0ac20b2c5e700ef0e6408b92e502ca01dc08b92e5241e0d0c08b81af02de07bc26b93390b5e4f620b7c0bb0c120d54192413b814a2a1cb24403d870a0b8c5519561027600f40b78b8518a10e262a98d0106fe4d021a5ccdf04c6095c70a421592fe08544ca431b8936025a16dc1690859049e16d812706350cfe41980968333045c0f7815109b602840cc432783da07ac4e84325a90e51fa18cc0d927d10c5e3df9372858b0e24b4141218176048208cc35102310afe1a587d8849f121c127424986a61c3a098c131080500960128bea848b0d1c2c841d783fe107a0e7c2cd13c9072663184ea838b07ac2984185ac520c620a7c24923c504461718326816b2e6c523404d809a3c0a02ec11115f2548c02e9163016a2b2402e8afd0f7a044457c81c5254e28ac0f28185077621bc56b814f0a56544c4c7414f838a053c0e4940d0ee906160888af9038a4a9c515814f15920de455b9329038a044457c92a714562b241bc8ab715ae1d1405a805d15fa14ac2b2855d15e6057c4c796cd039e061407d81d722b621b44f8833118762baa0ebd30d01a22a7c031920f1bf9073e05a811115f207149538a2b15920de455b8ad70a56157457996cd131e017457e8811102a204c444915b110e21a4392930d01a210e44f88add153e018c2048331050e528415f414f80ba044457c839b029d0726088890d15f1071602e811115f2053e05d8536816b017457e8485131d01760888af900ba02ec515405d931e2b240bb814f16020dfc56b96cd038a19640e481cf016a02e40eb80a50f66263c0888af9127211e402e810f293e491403183312ab1073e96782bb07ca2ada0e4c55302ee5b343d98c69137e148a0e2c14f16022b5c0bb96cd15920dfc3d9898f153e11e496b414f95ae05dc564898f02222be4b66814f038a2b7405681c90aba145457941c98222313c57c41c5931e053c0bb96cd02222be43e784892b324c0c54f930d0ffa204c2ca811115f214ac2b28dff156e0e342de9612829f263c0888af908ce248c56e4111822228ac0a78ab702ba0714580837d0f62)) (q (ReplayFast.packedGroup 6 0x55ac4378867102e200c8f28859019a30bc0c2821305560abc13f8781053612e4046932d0a5637fa0c2c245258a4b2c92686c104f2061416c94150e96470c62340cd815659a4b0a827f04260a6c13c808d019907762878ba4839f1bdc3ce41aba622219c0f283a10a1e0574188847482df0e64198816e833b1de43c08678833720ec85641758336216c2858c8082a33c2412e8f308277109470c4123a952295a090c5cf09ed042608b81ef026259340368954805700ac1a88109180e275c24283608213042450d802a8213042401589530275042601593c71772275c2b1810b181604840d6931110de230c0918109035a042c01593c717724c4443788c30246200c4eb802b278e2ee40f48563021656645f991c500c61462091cc0503e24c2a090cc09017659c2084c46d2b322fca015cacd0056019c4eb402b8056042460281210f920544015883b1772275c56684f902ce3004100959111564a5c64f8d6316e50486602810b180e120426a410980562b3408594c9107604844eb8bb903c60424603848f0bee323c3de820126ca084c671834925150426015883b1772275c56681672c2e08045f98ccd06922dca015cacd0216302409189d7005601240338505180a12245f980ad27162ee408487648057275c015846d17e500ae01581231246054622f868b0739048e09181750246117c01594c0824700ac09194e51771048e4eb81ab017606b40f1810b1812301c3da9511159a042494492990c962fcc10093650426019c671402b82a206740158122833b05440ba87d3024505d66038481180905463e79672824730240918c0b0f8a59c2091cc07177204244eb951118121ee408581e9077a21b44728acd0ea21f5424287b90092048c539858f0eaa184c843402b82160124a918494802f00ac00b868480571a141a88174802f123417f86530caa1f3c93281f7017648f4a088453241e0544220957d012e09dc00b81e106ee06743e7923d0a560bfc32992652a5e02ec9c58e1b070a005c97584b70d563ff40858abd058e0994550802b1531005e14c91a9002e54bc342848d05fe07dc3e780bb2716581c1e986ab247a14aca0884cd241e59444d48237051a025c0ce80111ffa073c55e810a82eb12340fb80bb0a5a007c2ff803b26961c1435581748107020c045845c83a3074498f416f822e05ba0e0c30f03ba22620d5c10b09a905ae0d58ae902d613d457041ab835607dc0e086f503b30d5405f41c180ba05ac2818ae083572bdc0b584ff15c105ae0d58af702d606c6282805c82d706c457f898d03562bdc0f58ad52746012c14a88bd118e204c43881c11452579c55a883b158e05ac9888af1190a4ab20e0c1ab15ee06c457f8ad527460d3c563811703de186c55a837b2cca0cc41cc82b0836306ac57b8289158e1efc4c681b106ee0e7c1c681d9145106c60d58af705122b1c3df824f038226340d887430e8a46cc5788b1315aa0e545144289872e0d6c0e0424f83562bdc0e086cb0ad628a42b08af102be093c1cb835a849f28a456a898d158e1efc0968377283e2c4a0eccab502ba04b456a41c180ba06ac2828af6835706ac05d890d1452548c0b58af10ab62bfca91816b03822bc20b5c98d15aa2b1c57f837f02ee057c0b593c11022216445188f715b602f43319283259e09fc98041c195aa548c563837f131a07040ec8ab5190a4ab482b41d9812a078c5c741c1931a2b5404a8ac706fe1ecc0f18385156a0574af381bd07122044357833110b24e9c16c96268357012c56a419b83564c420b5d2ad158e2b543d9804b124904265668339181103464fb89c70672261203fc0d100fe26bc0848b7b017629140f1841d0662551404a816b29a2066c3838b8d09262e041cd81c1290a0f14a9f41c182122dec0b594d1135e02ec52281e32a8a0254068807f03361c1c5c6849317020e6c1d6419b82d65344aa280d100fe2f4c4d7810916f602ec52281e30402569c1f280ab0c96018c38e416b82122dec05d8a45135e551404a816b135e0804055810916f61f3c20e856301a201fc5b683a517a61b9405d8a4503c6581c198959907da04ec5e3875900c62e043288731019e1eb4402840c82d704245bd87cf083a04662b1926481a326bc23c954480ff01fc4d7810916f6107416982a929a101fe03f806302122dec20e83ed29a20f7c05d8a45135e55146f29565170101fe20e807f26960fb203fc07f29a226bc0848b7b017629140f195451bca5b1c5c087fb22b647944368d4325560eec1cd94d1135e581c20e87450e0e3afc100824f0b7202ac32582ad04fe05aa03fc41d135e04245bd80bb148a581c198808d01a2456c436931117020e6c09d94d107be063ca57944b06160c0c03e807f0d8e488a084c119290e04242089544823310742c489af2c0e0cc40358119073604eca68819b0382008c3f886d7017a103c169850517a5070620e9607023204eca6889af0906018c0f582012b4e02ac32580d50e3a456c5e988c10805066e08c957907ad04ee2b195430cd104664d7841d090601b403580630b12581c18b81c103b2196401191550652066c1cc81192a5614ac09d419b83b22e044d78483148a4c2c4d781eb0e0e066c5c683b7174d076620e81c10ac6162418b89af00c60cc4100959b015659f49b18a45264e55120e0d4d1135e120c2c4948705a6) (ReplayFast.packedGroup 6 0x8f491a82571ed616d42d582572242172401a919710560d544058105096e132426394e72236161436d41d7847a01240ed81dd27f21a140eb809683bb012412a823d1d1a44fc4528df3017245bc748830d064223c4a368e4a83b708f478881db1fba4fe489f88a5033e02e48b78fe1061a0c848a98fae83b708f402485f10f4e1a1474681d784b64f341a2815882cf183c0b3820881d7046c07541cf8f920a8c8df41c388ce4cf20d5c1ab086a10cc87341ab9dd610c477341a99faa3fa42178eb883370c1c19184aa83270c6c58594f706362e520c2c1170351039e3958fe5227102160a380390296581c042844b01cd05d620083fb218502e6ad88175017249a4ab440b98e420bf4179818502ea173495d85630cba126c1b182090bc6064c14b8e4f01720a420c9c49b0ac65804a37842106ce58dc0a4831f1fb6404c573824327f23a2a0bac5630e420bf40ba418b834e064caaf418585fa0af20bac4d70b7905be0f481e512e505a6056864923b24af20adca1d058625aa0abd2ad009104ae20983671cb6398c38c84311a36397a088d1ad232d04060fb810081e70e3499440cd82b605bc620812b0222314c066816b066e055c62a8185215a05a453a8bd1262221ac42789f510ce479418e8201273a08649af886911da2164437881701e60dfc3d6896302ea32145d287392bce4bfc7d882dd233e075a0bac0cd02d6056c0888c53066e05bc620815718aa0614856816914ea2f44988886b109e4e7410c886f10ca03cc1bf89f503c625846238673256e216c0ba8285012a32f20c2d523045a05be7d6816914ea055c62a816f189a152c0888c53019a05ac0ad833717a242b4113891482df044462980cd02ae31543d6816914ea27d40fb952317a242b4079837f262221bc40b81ab28d2062c0dd80fb257e018c9da415b9f5a2df40888c5302ae31543d680cd02d229d45e890ad01e6056c4df86730f8e2e920adc15718aa03cc0b48a7517a20dfc066816b0222314c19c90ad16fa0d0c3d689f503c602540ad8ba5070a410a0add31110d223b4433885910de205c1bf87390a1e08d497f92572b5e467ca54884b232903ce0b480f314e9055e08880cd24de2f448568c5302ae05a453a80cd02d60ce412c886f100627d403396c70055055e22f81f1140e3132088c02b02d229d40888c4d0a9227d423e80cd02d6066c0f180672d8e456c460858d052a1efc10d8c54822303340b589f500ce066cae694c90a56117c09b8c55005605a453a89f5012a5b1c3fe915b102621b4088413786aa1afa088c9f502d229d40f18d3926222e949048bd081e7154c01540cd830a05a453a89f501e603340888c412b22055c62a837f0f6604dc430886f071e080415b827f050e4bfc5d2413782ae3154aea849702d229d4461886510b6311c0b6816914ea3134113930a8223044427c8c4c822303cc0668331074227d40b48a7503c631dc5be812b026e542c08881c310de056c0ed860727dd056e07980cd06620ec40b48a7513ea569c98886bf18a9044607980cd066205a453a960702b605740af8ba5188e0a3c6428bab022103ce0b78c5301e62e1a0b7c35d02de044430383d082df581c0e786070c02076c626816f0f820e6c366873e83b70d74a8586de839f0d7435c8b7d01e631040b48a751832569462a8213298a3402079c16914ea03ccaea849702ae31540b79641189a05b4623416f98aa05a453a81f103b5055e1ae953681e727d40b48a7503c6314c3dc816f10de230c07981f7189a089c2c68549005503ce0e781352c0e0d44086815701e616e20e7c135291105be3dc83b113ea05a453a81e304b234041dc8ff503ba31520b4c9f5039e46cc62a839317a207a43d980bb02d23134295858d118e21c40b783bd07723fd41bd8707174908b662684f91881073e0e789f482d305a41c98bd082d327d405d8c4d022e0ec4015847d02d2311c29791b318aa08b48568237238e0cc41cc851a846f0ec405d8c4d005646cc62a822d215a0ddca95422d93ea11f40b7966a82d3045c0f781691a9d089e24e89f4843749bc5e841f193ea11f401541dd90be5b620e7c479005506de04a8388835702540154137826e06167d68bd0826f06dc0dd89f5015608040568c2f269a2e949b28213250609fc09b8a75044e198c01180a5061a581c1bc81850662033428f9691060e1e2c12482d92baa31549d28c41128a21720c2c247120a556c62a845918a504de0b791b31f5631545e887b306f6091c1dc411193ea08f43818c3918322f447fa8c5503d2044409b87b3174a0ef41bd886f10ce205c0d58399030a29d20d5d0bf1f6e2ebc2e288250fb617ec2ea85d3097d04de08883b11fea27d460c8c550e060804055823d045a0e145be861b14ea0dfc85f8fb7175e171441281370fb6401c10d85fa82230cc40b780cd14ea306462a89f5040202ac1d88ff5066203340888b7d03562e9409b934b04f104de988886723ca08045be821319aa0aacac8827f1882309c09592f7188d04464fa83b12b42358c0e782011fea07c2066c16f14ea0ec41988c53026e53443dc94df026627d41d882011fea033462a81f1249a044416c81dc83e33154988886723ca21bc40b80ab04260aac13f8237070a07c211bcc55262221bc40b96c303e32e940c2d5e70055033605581e907360b145d2837902ba)))) (q (q (q (ReplayFast.packedGroup 6 0x581c1894149ac0e0eba09fd60729b50446b03949e821f581c89e4103ac0e4cd207cd6072b1d03deb03935c81cf581c8aa40db8cae1b3a06cc1112791032e5a98b2881874fe40604099abee089a045ce71013200842e080cb1b9e022c71b866d1c0e22e441388d907e2030a065c0cb1cda39c404c80211c6e19b4703825703c2346c0d08e730ade1324386803501ee169406340cb9ce2026471b808b021610ac061ce690122368a04dc04102d502661b3808b9ce239ac04592692dde39aa045cdcf086a042c71b40838f921b8490a92650af901b622f868480c34e8c26a4021a1fa01b40108e6f00c20244632407d897a00aa036c00b0395018601096ef21e9009e03080832c0e158c9d883c10006074c31b80332a5e0184036806b047a092c2ba8571096e1424228823922aa009c08780d90bb6426c20b80f900fa4f641d685bf01160c6410580071046224c3ae8f7107f23d6a045cb0301160fe47268fe3031a3c5a045cfd11e1e06347e640859f360fe47d2407d85ee0eb2030c0610fca0212030c00300660f9c03e806d27b21744019960707a6018409a85632762566c27692850abe1e2a03ec0030066158cb03961f0d0a113c17285b900fa1b1404d902d0ac65874a7c824b000600cc34284472c3e54bcb03844f05ca16e4119936f00fa4b748c69555149e12dc0a481330dd604fc3628245061a022c6a3862d0b7e158c11e866707ee4efc1508715067621543f3882911a623d45d785fb0b3a3faa045c30d0ac608f422683f7054206a4107882910aa1c5419d407d80fa3e3a042c56304e9020e00180330cae0f04b03806b0106021422e80612695020e03683d3000600cc32b914308ba581c036808b0b6e4f6414c85d1010651e426e84a90b71022e0c2914d2279014e01b86570782553a019c469091a0002001d6370f9e014c08c83670d0609d40fb8c4f2afa50440a940018002168c34240018d0a199c0198241046e08c4000808b1fbe07747ed8e0d1fc2167c46e87f7000619ec024408b8d0a09040008231046e0f042508089294a20ac3fb808b0096000c0bf80990836132c6fa408b848208dc044868500021284a52882711b200cc333911d07e2442c12080e7128d000e34293f90006067c04480330cce3da47888f6d1b0a001a019c24101b608c406186850cce08dc07380010066128404480030b9e08347b68df3000e209c46c83f11ec2017c7b384bb0d2614a41b582990782329404580e928f2535480580cb06d2195c49181cf12de589206dc0c300063c42061c2310185011602280db0fad030e0be868501863a3c120823700023f7c89284a111e20224415880b0992040c04a873a8187030c120d2690d09060626693f681871a1411b800101863f84706851100be3f641fd8fcb03020482061c685046e022421791350002199c2e4820d1052238412380c309c6169c30b861f09661a1400080e7078240cc20d82410116241c4c842479d223a0402f89011d11030e2e48237011244d41068827108e1a142e7800101ce03ec1bb83c12c0e199c02480c305ae0ec40aa83312cca105493c87cf099a0bbc6ae4231a7f21a12073c68519164fe4940801981ce08c2000c29d27f20bdc02480b904c2158c00c900b0a2e00040aa4237846e3bf412387030e1a3be49fc812107e9091e77d96751d5208dc77e80891d6e3624415880b09924ffc06f8edb020605dc41488e11142334c77a85a10ea21d5477b84cd0962137ca418506846f3adcb3a8ea9048e59d4754940f046d091e0708ef50fc6375407d84051df202e40aa4237811242020e1c095038502fe1a180be846b1ce429c42338ac64d3c932422d8a962e8a115d6070c7108a62b18688827f4bc409f832f2301089e3f28274844b0d541b640dd8b960372111c14d0421086e1aa821b0e56499c26b85d107ae055210dc5cf24e205549fc89e90e5507c60f882748433581c189914f298504261a88399021108261cd8351060a0c0c62586d6840f0d1c35c420382ba4e9443088172bce042a0f8d3f904e5077675b8fdf086e3f6a0edd1b314b9075e3bf8674838355345f8418d854e34f43ae4175aace08ca0b3c34b273101062f985f700b9000e044800300821c0c17d926701ce3f92020c2fb02ce039c02e804104f9039e2e7822a8083010402a8141028e039c114822504060434b4896e10e1657d2073c04924ce4fe47d6868501cd059e933804105f6458439540e584fa0172063c5c327ba2eba001c08924ce000417d872b1fca09d402e400185f60c0417a926927f2173c2f8800101ca048438195bb0fba12dc0c6800302ce3ef47c28faf018e3f620b3c5cb040e0832072c0e51cb638747258e751c1a37541878033044620c4a0b40e581ca21fc916816707f6403a0b3c5cb041a20a442a817507f6519484a40e58e2205d472d4001a7f2173c86e8e91202e0004072870302420fec88040e5838203943ee9118818f0c3c38882df10a20cea044c16701120bec0eb408982ce076c04481d72c520bc405c85cf0fba031a0edc16701124fe445241d78092096c9fc826083033f7c2e3818082cf075c11e81db1d1a22942e785e502cd076e0eb804927f2096c0ed8fdd012e08f402a814d0d0a00ecb038fad06aa458c38694e705fa0a742f681e083b701249fc825b012e08f402a803b068648d4330935501b2) (ReplayFast.packedGroup 6 0x49435a812387c20802068c031044a06c203ac3910166038c0688075058e0e6c19e40e380620e441cc80e281670e440188385016503460188075059605ac112805d27160344282841481a300c403a82cb02d64e2c1af81e302ee089402e87ad058e0ddc491810b00962af4b5f86ab037a1ad4b554075844a00c402e837707220e641c2839b01c625fc05980d90f721ce4068898b00ea07943dc8867121208b4aad40d180620e641c880e312fe0794112805d0f720e6c06c838501664ab41bb807510ce2424aad823506620344001950480eb089402e885902464e9c36e86e505b254044bd4031872208940ac8399070a0e6c09d8031059a1554518833d1616141420a8923163e02b423681e302160254af3806724e900c609d839b070a0e640ac8377044a259c4ca89a71326269449087b9067234040f2873902ba21ac437886710d220d4461881710ca216447692ff274e08d4100815102b610542a59309273638bc25782eb233e1c340188bff00ea037c8fd861f0d62454c10b826682b7248c0768999133e23dc0854151844a26940a7c4fd133904ee1cd838507320ddc11282c105860cf40ad89b513a21eb409d846f0dc6048c4848235213e053c27d8414829f0b0c160815912462714355963702162a944e5413b8582089416189d107360cf43d68385136a0e640ad83770276053cb5582351212048c37295b31355053e09a822507c2047c20a8a71027a0554b5d80c913564f4410a96550ae2402209dc3990582056c1c282c3136a05741cd833d0e7208944e887ad02b20ddc1a189ab0dca048c4088909046a427c09d957b082a2ac49cd83cd095d04ee49180ed2c6e042c22f8e32824f498ca7c41238e720e9c42c83ef054a4bfa071ca17143a0b1c4b240d995962a84163899081672abc54782c712f9027e23289c480f72b04169898680b7016c0b54079a7e6262a038d3f9276d016e4b282d31439011e02d8047078e0d34023405b808e2854507850109f627e4501834d03ea3dfa023ca15008e1414507404780b6240c47588ad1366011c50a81f706ee0e144e0807114261f3c2cd80790a0627e203cc48913de278c3e786ab247a282429592e280e3274c05d897703ca590c435884f024e219c42c88350f721b9449589290cce17cc27e85030e2e280c4fc8079026a03b408f83e114124c4c1a891c300c6264410f82dd04d6172c038407988ee278a038c5f302be07944dc819d0d4e191c32291a1101e14f444d849f0a25016e4d98047142a0ddc438839113a6556c43981e5141e02ec4bb4047942a0cd44e98a15066214141e38a0e808b07a44b8402f8db235a200dc2d51f424bd2004c1a31e61001e1cc835124d2006c085802f000e11ac17d8009288a4bac8bc84cd0b7e0114704840507f237bc2318e76808b002ca6c8e9a8013006c085802f03420bec004804500b602447b5404585f611ac00d8009005e001ca1084051bf24bac01f8b83099a0112004c293003600bc003846b0011011633693b302d5002615b92970216511401f8d8125d645e426685bf001201142ee84050e1a385402e866d293205aa022d4a319a6011420281be808b38b474195711c3d0026023800b080a38c470b8e270012528a017c01b000e11ac17d8293012e044c2f4952504aa095c01f8d811d3a025c0b3810b2842511438f800b00f6098c12b809f061a0c846468e02803700bc93483a90036001c23582fb25d645e426680af294601146698e3e808b10146699082805f49a42358e01080a3e9200dc01b005e0bf47d4402f85f6006c7848293284249a438f8fa5012e01ec04f830d064232347ca401b800e11ac17d82932896508468d871f008a006c6f3814f005e0542022cd27200600be0c0802e803701ec47888231092006c0c0802f19a63fec1218e3e805f173c01f92c101c656d49b5822f18f21e641b9860c8037025c04f830d0642048a003c46b05f60a4ca1083770352001ca22871f007e01c415c801b05fa00bc022825d048601e40598f3280f3002c1b380490862554a022d5311c8900be5c981ad005e39047228de7006a0112017cb93005e090c03c8f33008a3cba03ccb9301660114812813b1c4241bc03c908a81674244813816720e6400403cc27b186501168cb882310ea01143aa853f2052504c83a4045a32e209c46c8cb5095a408200dcfa71f4638047c68f091f3a3e440ff802d079610ac0d6802b02f605e400d8fa90b8e1d54468863f0a1a235441b8875008a14d41408079087e5014328884510c202cc0fe8364803702e426980971f4a0fcc1fe8f9a800f06a423582fb0526511438f81cb032e06b417e80071f4e38047d48f091f22171c3aa802d0036459a003cb93000e391c7228e291bce1d5401a80d8800f2e4c017820d1046209c46c801b1e66001c3848f20803726040f18933126a01ec038808d02f201140e7804900362a4c941936b250a12443c8923c839f117c2c595c115a5072e17d81a9007e0ae47978fa328c60bbc81e41a988d6042c0d482fd288a072c93482a1039e05aca4c805d0e1a101474c41cf880a1e920e5d269027506a6085819708d651149348167001610ac13182571c1506865cd929308c211e44918982833f581c2d4418dac0e16e2078d60701e100f6b03803c830b581c110417fac0e5a620bed6070af10596b03816482a7)) (q (ReplayFast.packedGroup 6 0x206573805d26d22aa2036c0a300060044013959900da020c04092650f1e15a491840818146000c00880270106566409e950503a901b605184470d0900460518657017e00443e48682802302fc03680a300a6000422380bf2b32000c0088559026a13bca3d87971956017c70d8175016202048824011814659d40008447017e000c01b80c1002254940618e7b1d3637dc21b808108a6017c5d88e7e81870fe46f78e7d086e02c4229805f1cfe240473b40c1817e022601b840507f6003c04440bf86ce028c05f87c90d1502fe05180030cae49e4090817c814700dc28e4055a53e28740948aca8067289c4c58afb22ae2aca001c03b0005007e05480d48007009c0378055003e5a7401893f90d0a025c1e780030066074c22a80d700ba48640a5822280071a140018489002d00de01380bf006e14b40518053049502fe05f800700a6078205fc5e702aa49a416d8301017e009c06c40bf804e00c432c820521fe0aea05bc077146102c620283f91cf1009e1a88026811310041fd80010122441a013c027016d02061fd8e94801b022c05f80b1001a0224061808100764fe40738d8103560302061c0c727f2030c2188427219a346ca6640e781ce10d406040c787c6030a044c08b017e02249fc80c707fe433a063c08b017e00ec9fc80e901ea0ffc1e7832d0e56031a07ad3f90cd619bc82640e9811602062db803b0102043a063c3f71849022621380c2801b0224074967527f20034a058fe4801b4fe486c8fbd037200d4864820f104a1f6c41188750c3a170407b940b21ba0c1c9f4890101ea031c1ec800d21aa1e4c86b84cd149e18d40ca40f7807612dc26492fd21b903a69fc90d90b823ef4044803b01d243746c090d701ee06e401a84c70222528c8bf80e10fc64352088c177288a149207bd3f901d2499c86e40e9a1b217047de80890e1a03a486b8755098a3fda07acfbd039a06e2074c08900be435406e9675037102fe04593f921d6115c058c4a50117398c702808b1cb60d9c2b480b11b9a00fc1e780e91cc23994395870d01c902c60748e610b92022c72d92df1046209c43a88d9016202fa074c08b06ce396a058c08b0162396a05fc63b1cb102c604883f91cad022e2098e6308be10c421387191cbe396468d805f288a58847328e5d02ee06940dc808b0eae33e4702402b86a20172011c023177600ac27e8bc28057029410d95cc804b18043794023814a008c1a4802b00461c0405289c302162f0c9b480b12962009410995bd163a248c055883f178100ae0118701014a07dc05f4025814a270c22481632b15008e05280bb024e02940118bc10ac613c417f40238cce112401180e9004a00aa074c90d0149009601181370a41008e05280230f96009407486f5014a546409340e98ae648f2012c16d0149008e0528bc300462ef407680f480472dac372866712a22f140118b1d0c960e9408587370be6139a011c127014a03a43c7879101ee009401186e7031a047498940f7814a1f2c32740f58a0600aa074c0f5177a03dc052812702322f044e1810b089206040748bc30f6a17cc0b4923d176e14ac9a692831712045413f816081d3029408c844902160124074848e81eb029407a9291035903d609380a5298203b408c816d091e2f0c33180bd01ea05c43bb40f7814a049c08c80f714be042c26c40f7830206b420480a5024e198c05e877707d203a45e181f7026a05c40a49365004603dc13681108293029409381f70dde48f42b9817b0292541a0bdc0a503ee049c3a0820882e3029491e852b03ee03b410e8171187e00ac5c48817178a243c0bd40e9814a198c9b2928306a603a20c0c0bb014904663e7811882e302940fb8c3f178a04d40da86ef0df205cc0b8818d171258249894127814a049c0fb811f2626460c0c093d12775060655d80a503022f0c989890d178a1eb405d81ad036a07dc4e184cd0dfa4c1c5e09357047d0606ae695d50dea134426793f92625049e015812706aa193a093c0a529424fe46f48520814b042c03089c326b204dc5e28bbf090607ac08580330cae06040d6930b1182456c3548abb00ce035405280ab024e2c720c0d35906aa092a093c6671386120c4a4894b259e049c5c4930f178901e67d0807882ff078c0e1417b86fa08d20bcc351070d00f61a0803c821f045c0874163891208a2080c0bb020104ae05c812a82b7045c1c54159844a458a0abc37f031105461bf836e827700fc15c413988f60ba2074c6f50755026e1a8834d06aa0d0c02995b1017612549d181570732018414b954b0216458c07486810bf2026a029c05303de0d440c5405382720e64ac98163022e06bc05d8053000205fc0cc803303a6088c06b40538732117cac98117035e02ec0198053241d04e61cc952a824b4bac11b4045aaf6295402284e481d727ac13740e7ad7a4b9a06cd2190ad20172028ce4f01d500c6028839300620aca028c0d900620a7401f8e4f052e4ab407392690d0a04949e7818f03c24f440a68051042217fc5c88314824b00c414e80e3807e393c073964503c10366018829d01c603640f040e38062064206cc0310331034628289a4816704e43f54075a8420a72018c22506ee00c402e80b301c605dc0ae8075074625e40f1839107364ab454880d90f72034454d8923152a02b408596d1009606dc20c81bd0662) (ReplayFast.packedGroup 6 0x5fc067843b08864f0412f82630f0a1d5c38b409f828611fc04f407780ee029c56580ab29b9029e053814700ee1c0c08c8033157618d427e8ac1020202ecb5f8f02814f2b14282807780ee029c8c3407780ba2b14a6480ab159625fc03b8a1d03c607dc0a3813f157602542458493017a198c9678aae814f017437a80ff028e25fc243805d2baa125c09a86f5014e04dc27f806315962afcb229377143a343c56140ff958a07dc0ec40a792fe017409b8acb01ee051c8c395d5092e071456184a309fe2afa032c703014d007e032801e81f70e0c6a240f380b60492069c05b26fd02ae953839b056502a600581ad0206189a053c5f9019502366d484dc8027004c5f889d1017e023452e80a71656185401140a780262fc44e880bf0156023452e80a503f232145cb408d817e02ac05289d100262fc45f483270ee222f444285470382121caaf808d0879004e0ed80bf01562fa405280f317a615043dd89d1090e05dc04a927b16560e6c6428b9702ba44cc07d801301ee0a5cab28351040e0824138944b2aa1004e0558be90a82274404a80bf064e1e1c45e815d0f76121c89980ff01fa23048ad88850a122534069817f014e02a40b18631002610e20b1c787117a22145da8645002610ea079c5612c8d02ae05d8a5d178602ac5cb80bf13a207e45f8855d248102ae0b9874f015637f407340ab817e03cc5f88bc302e61d3c4e88c851656192c05586151922297447191e5055a09fc1ba40f38aba03ca0a1c0d708ce031201bc0371da104a69d3925705b2199207cc1290bf2050a035c155023603e200ec1851d7d005600a801d00d603e20b0c63500310016b3393f90009032e0208146800300040654159800208620a5c00102dd05260008192819b00040664147800205aa0a1c0012ae905060008250827f000479d4029800200a209ec0012ac504a60008de281d70004075412780020c92090c001043d006e000801a823b00042c14119800235e208ac0012805044600082e6821f0004b64410d80022dc2081c001151903de000815881eb0004ad840f180022d3a074c001266d039e000913881cb000455540e180024e8a06ec0011379036e0008bb281b3000459440d780022f2a063c00116a1031600089ce818700044b940c18002296a05fc00117d902c60008be6815f00045e040a380022f8204ec00116bd02660008a108117000450940898002268a043c001162d020e0008b588103000451d407d80022c22036c001128501a6000894080c300045ec405f80022a2a02dc0010929015e0008b36809b00045f7404380022d8201fced50032170476c916d09923acc01a803f0d1a3b1201fc03f1d66002c76c84c90032010c04b85bb05de3b22021c26d2dd500fe76a84051b9500de2e893d9007e3b4c26080e11b96006475985c900d23b1c05c8ed507fe00dc024403f89ae002c03e4037a4ce4efc22f800b06c20bf40c1400b8032010c01b803f001e01340058eb3001e45b476c84051b96000c04e806d01ba3b42026c037007e003c0058405086a01242178037007e003c005804d00ae027402f8e3a809b013421a8049085e010c01f803700b60184480806d1c76024471c406da7b2504405740619c8e41a41e4907480b700dc01f800f07f2002a02bd06d01220fe4830404d886a0124217803f006e003c00583f91f3a02447cd40438ba2500401b400f9a360152005c00b007e00dc00789e907f6390a005c03f1daa3e94196804900864b7c4118893006e003c005805f2106014c847890109763cc46d882f1207d00fe9fc8367009210d493484011b9500de01b8367009210d421892691da500de01b803f079e015201bc0371da610c4024842b1d9a0244765804d06660ff46e5405580a6000401f806107a60f540a180070b5a16bc0f0856723ea48e40f991bd09ba165c0ef84b50f22040c1f481d080a7000490c872b00aa00ec02b80fb060e450c001805d04ea01841ea80532489015e02a942300aa02bc9ec40558e56486401c40538b5e17ac0cd40398ad2039201bc019086e10d4adb9087009202441fc906280670004309402b80020182013c027000200ac52d82cd12e500ae16882cf12d5009e000805a803300640138e4500724fe4015906700ae4f440a58141028e09d404c95bd023e043419483d7027e021c2d780f1039100ae0138e4527f20fe484640199f4e005c7228019080a423200cc001003202e45c985cf002e39141b394d724d240040628b0e804f1014846840106ce012200cc155002f3e9c9fc908d1e66005c8278ce910522154415880b000600d438a8ceb07f20cec8429067061a1f8c9e8828b04e9005e00193f9211a089400b90910e1a00aa00bc00327f23e9c1d493d70fc612dc3f6908480074fe40fd4001800600640408027006e0a740368053002e195ca7c80010062248c342845f27160ddc14c827f0cce0d0c1c29151012e012c2618055006500060368001004e0d0c2bd40198102000401b802706ce322c2148031044a0062040c001006e199c0858081271600dc14e8377053209fc011810b00da0cc4013955f2aca0e140d681b5076a219c42c938700ce278c97f89b68103391471d8e010c3a3fe4466406d80060046b3a81548003000c00884e10022028c00180272b32036c1fb8089011601b412680b50002111c04095170e55))) (q (q (ReplayFast.packedGroup 6 0x6c2818b2a8037005400280a30046007c0558b2d01b226542c480b703f20072000c015000208945954001802a265400f8589016e078c06c80ab165a1ebc00280a3004a2c940008023012a07e40d9801b06ee0d440a9828d052d009600a801f01da54b200fc025007a007c1c28056804b00f400a8025132a03643dd801f06ee46cc1c68a310036057409680a4804b01341c0801f807a00140518025003e0d64012803d000a028c00f829d06a61d4402b8205000a028c00a806904020dc4aea84f31645009601e8015008600945964043800a028c1ac803d00b2018201ec0050146005459380fb0099005600280a3044a01b41a8801500d60e6ca3a822500da01f4030401580da089403085051342005401e804280db01b403e80ab000a028c05d8351023e30ec041808109fa2d52041c4fd146d0206036807d023e001405183511876053c036807d023e00140518351187600546f284fd166501b605d806c80fb140c100406d8156089400a89a5147a2d8c6f28b3880c32d6c030809280d7024c5ae406986a61b4ca59401d803607dc00e40439472379459a4015802a010c0558083004b0e6c282808e802b0014051801500fa1d4401280930106027409983470a06048a012c0050146005403e83470ea20d2437b8083272e08ac02b40158ea20054049809d0106140c100800501460d441f0813509fa031a00ac30d000a028c1ae80690f9607dc0128015047607c200ec35d025e00740c6806a80d31d4400280a306ba020c02b8385052e081414e4057809a015c5968111003601a401e8a3e80d3010c4d3848706f258ac59d40578126006c0408087011201a40368056810f013452a801b0e7200140518097090e021c518837d0a964c2c45d88bd06ba216440988ed02521abc90940878e720dec96d8086812f013452a801b0e72207c09c89968103024c00282e30145013641d804d0102024e282809281030014051801b25de0e4c0268b5d1342020c0408a38810f04e40d6408183f22cd202bc08100ae4c3a00dc01b1632141458a80a71326021c0508b1b015a025c58540ad80362c642828b15000a4bbc05140a180362c6405585051629006e00d81371635006e586808701422c544c980050146006c0bc8a2e814302ac58d95270142029e05d8a2e81432c2c0438993012f37945864093803e2d8a047c49900c30344055809d00c246cc51e8b39090e02540794061800a028c0308a3d073e15aca954061800a028c030837706a251d2030c04d01ce2cac04e962d1671015e23e848700ad016600f804d072628fc00280a301f62c6c0ae80d10f6e0d5c1df8377025a2cea026c0050786028a00fc01f00b201344cb405983ce07b44b383931329013600f80890ee2231c438804d12ce3eb400f899500524c42026c0050146007c0448771117a23b431a854707323eac4ca8fb1132601340f781170212056c098830301422dba026c00506a2028a00fc01f007b00140bc80a2803f007c2828a3c803f013400f810a80531414073401f88fa0254321801f00520b4c00280a31f5a2c2c1a883851c9e0eb414e9421033d00a6043800501460e141d6829d284200f47d683510051007e23e80ef00363eb406c401b88fa02542a581eb052a22f444286350879001611e8fad014e02ec018808f0146007c05380ab002607a401884850bee018449e8b3b127e06b4988837f10d6075c41a801b04020014051801f00ce004c018803300b22ce2030c0a30bee007c2428067014e02ac0098031003218d451f80951aa20ce41128060811f002c02b401f8062265c044802b015605844d3401b8bee121403381e90f7a4c441bf86330c5e1544437886913da474440b880311da1e04323808f0126007c06a875f03761acc00d818680b3025c1098058814702b454d80ab1542051c01880a2815b1624053c0310055028e0b08a928117030c06e808b28aa0312038c0a3191601c2051c5cf27f203d409e409f859a0b4c0a34061934a28f45b1806700c101de055899109fa140c4c38157130a03b44c4405986722f7a026c5890055004e1128012803703f48fb401380b204640268077013e011400d80f717d202fc0098a5d09061eec9ab8bf917c655240338b2b179a36746c98663017a22fc3c0887718ba102422e83db080d006e026803300ee141400d80a3014e0d0c27e85030a4e2f3c8c692cb2a0a0b2405940a780660cfc03b40a3809a141403b809f008a016407480b117f22f249ab80d3164d027e04d824a80b3274402685051399013603b804d00b2019c4e382250a06274202cc04d00c6599c026807700ce07dc03189d12cea4ed427e89c8809b089402680ab0232016407b8bf113a2008c03080bb14b9018623b863509d1016602c806080df18a40374061823200cc0268e9b09fa008c055863517ba07dcb3a93b480b3000c03b404d813e0164066804d014605b427a8060813f016405380cc80b3013405180ed00c2016427e80be80b30134051855b2b99013606280af08f2089408c80bf03ee02ec28480c500ee019c05580af2cea027c02680312d4e48949e893b4809b0304062804d00ee5b1c3ff87fb106a228c95b929d0812039402c826926ca0432053c503017d027e04f86d5018a030402680d7014602fc04a81e30f5a02b447b815f0816229c45488ad11fe456c443888d1032) (ReplayFast.packedGroup 5 0x17448bc8453008a363c01b4011805e006400b801128520052018c29f006100160028084809b0014789400182b20002025c0051605011e9128000808b001453c4043a9be000201ec707000100ee14f80e6806b0014338402f800a3e92014c0051f65007e0028fc0803700147f64019800a3c2200bc0051f2900560028e00802300147d4400f800a384a004c0051e2d001e7f78005800a00240084005800a0cc400b800907ba005412a8007001e04ac184401580760014018870707ba0cc40048343069a050400a82fd28d60a5c017827f034e007a00ac03b0026027c085804b044a005c93f8309004e0e6c02381e5022a0542007c00507ba005c004825504ae059c0898e510b9200d406f91971056202c003829d061207844268d68800f00140038391053209fc00d400580321724002801700120f7400a829d061202e452b8029006a037c8cb882b1016078400781770276041a00ac3dd003217240028331007600241bb800705fa0e641c88ff90532004c8cb827f002a208c41488671092238442c8071002e00246938a570d2a002c0d6802905c213241f5402980125742002c005053a0024071400580760d340098019028e0cc41bb800707360e141cc91d305320454437886704fe21649c38635000900960098027013e0b3c1bc80dc803f004c090802728aa050200bcfad002e007c01e8025002601c40048055006203dc38380430ad200a4860814106f2009a021c03d003e00fe04d81e0802f0be41798016807b007c14e403b80e20024a9f402b8a1e036a012c351004a007c014c00902c9009600b801f00ea014200fc2f505de005a00ec06501ed005e0aa8009acea00741a8834d00060d5402e8145029a0cc49fc809b003e008c1d48017041611ac0548823104e0a64a35828310ea2364004803f019618ec8384023802601740188027013e1c1c0f2897d06f21414aad80771315007e9fc801d06aa0d441a680030a5a004c03180cb2dd6007c9b291f301d60caa00ec03b003a07dc9ec83cf0b5e419200fc147000200c4903800b130100769fc803b27b20f3c2d7830b060e51341c28391003a279ca2596a5003e537c176401d80064f642df820b1052238401d83cf06160e6c1c88385289a0c1c9a584b700c60034070805b27f200ac14c81c70046007413a94df056a4fec18c8f6b00e63d9a00fc01f00a9008e0228147016a01e401381411562048200fc02901e1007618580f1289a0e141cd8a55024e05245588110803708f40098253059a0b3caaf829d070a55940454015876a474c0a54005945a051c025847f2a25000600280a3003e000402683810b25000600a80010402)) (q (ReplayFast.packedGroup 3 0x9c0048029000e003c00d86b50eaa340401680df10de219c40b8859009e04146ff92ff28a2201a006c225000200cc008400387220e6419882250002002c0018022801708940008033005e000c0654005844a000401980050236012c02e806f00710016000822500660c1c18582d907320e6c7d683850026012c07b8225000200cc017811d01f20104032802a800359d41a8815527f254fca058351057e018c0028225001a0c2c183944d00960ddc1c2839b05b200ec087804327f6013403f808d000200d402f80db04060262000c05b0b1e30ec5288047000100161a8827d005e006402983ff000a0124048800b0fc6) (q (ReplayFast.packedGroup 2 0x25f2004c225000200cc00380050006007c7d6801301ee0ecc04f8339004203240a3857709fa01ea003c001000a3eb400e4005844a0004019802f044a0004065806500820264033800b0029000e00283dd0006001401f829c800700141988225000200cc177839907360e440098003001a00c407b801d0242) (ReplayFast.packedGroup 1 0x7000200140188003044a00cc00482fd007a00847d680130136027c012802706f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29039 : (runProg 6 (evenMask 217) (s29039,get4 s29039 0) p29039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h44 h72 h76 h82 h86 h88 h90 h98 h100 h102 h108 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R (R Z7318 u88 88) u118 118),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4892 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5796 u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2682,(R (R Z6750 u82 82) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z227 65),Z3670,(R Z7553 u88 88),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),Z5182,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2047 36),Z5957,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2906 u118 118),Z6856,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3861,Z7781,(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1333 90),Z5312,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2254 44),(R Z6170 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3063 127),Z7031,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,(R (R Z4775 u72 72) u102 102),Z690,Z690⟩,⟨(R u90 Z1527 90),Z5637,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6620,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7177 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7403 u88 88),(R u65 Z26 65)⟩,⟨Z940,Z5066,Z940,Z940⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5812 u102 102),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2719 49),Z6775,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3730,Z7606,(R u86 Z290 86)⟩,⟨Z1130,Z5221,Z1130,Z1130⟩,⟨Z2108,Z6015,Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z6884 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3991 u72 72),(R Z7830 u118 118),(R u90 Z502 90)⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨Z2339,Z6280,Z2339,Z2339⟩,⟨Z3112,(R Z7068 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z715,(R Z4809 u72 72),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5678 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6663,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3538,(R Z7500 u88 88),(R u98 (R u65 Z70 65) 98)⟩,⟨Z972,Z5116,Z972,Z972⟩,⟨Z1978,Z5840,Z1978,Z1978⟩,⟨(R Z2779 u22 22),(R Z6802 u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z357,Z3761,Z7642,Z357⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨Z2143,Z6079,Z2143,Z2143⟩,⟨Z2994,Z6929,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z593 76),Z4357,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 Z1422 90),Z5486,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2359,(R Z6399 u88 88),Z2359,Z2359⟩,⟨(R u127 Z3152 127),Z7109,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4848 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1654 u88 88),(R Z5722 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2542 49),Z6708,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R Z7235 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R Z7533 u88 88),(R u65 Z130 65)⟩,⟨Z988,(R Z5157 u102 102),Z988,Z988⟩,⟨(R u36 Z2031 36),Z5857,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2850 127),Z6826,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R Z7676 u118 118),(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),Z5295,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2191 44),Z6135,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3023 63),Z6974,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4661,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,Z5507,Z1468,Z1468⟩,⟨Z2380,Z6587,Z2380,Z2380⟩,⟨Z3201,Z7145,Z3201,Z3201⟩⟩,⟨⟨Z758,(R (R Z4874 u72 72) u102 102),Z758,Z758⟩,⟨Z1782,Z5744,Z1782,Z1782⟩,⟨(R u113 Z2622 113),(R Z6731 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,(R Z7277 u82 82),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7339,(R u1 Z8 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4897 u72 72),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1871,(R Z5800 u102 102),Z1871,Z1871⟩,⟨Z2691,(R Z6755 u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z238 65),Z3680,(R (R Z7562 u88 88) u118 118),(R u65 Z238 65)⟩,⟨(R u86 Z1052 86),Z5189,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2064,(R Z5964 u82 82),Z2064,Z2064⟩,⟨(R Z2910 u88 88),Z6863,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3873,Z7795,(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5440,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2295,(R Z6207 u82 82),Z2295,Z2295⟩,⟨Z3080,(R (R Z7039 u82 82) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z695,(R Z4779 u72 72),Z695,Z695⟩,⟨(R u90 Z1533 90),(R Z5654 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2454,Z6628,Z2454,Z2454⟩,⟨(R u63 Z3244 63),(R Z7185 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R Z7410 u88 88),Z35⟩,⟨Z950,Z5070,Z950,Z950⟩,⟨Z1928,(R Z5816 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2744 113),(R Z6779 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3738,Z7612,(R u15 Z305 15)⟩,⟨Z1141,Z5243,Z1141,Z1141⟩,⟨Z2116,(R Z6023 u118 118),Z2116,Z2116⟩,⟨(R u113 Z2956 113),Z6894,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4045 u72 72),(R Z7840 u118 118),(R u15 Z530 15)⟩,⟨Z1389,Z5461,Z1389,Z1389⟩,⟨Z2347,(R Z6350 u88 88),Z2347,Z2347⟩,⟨(R Z3120 u108 108),(R Z7087 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z719,(R Z4826 u72 72),Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5692,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6672,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,(R Z7506 u88 88),(R u1 Z92 1)⟩,⟨Z976,Z5127,Z976,Z976⟩,⟨Z2006,Z5845,Z2006,Z2006⟩,⟨(R u63 Z2814 63),Z6810,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z370,Z3765,Z7660,Z370⟩,⟨Z1191,Z5266,Z1191,Z1191⟩,⟨(R u44 Z2152 44),Z6091,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3001 90),(R Z6948 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4517 u102 102),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1430 76),Z5491,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2363,Z6445,Z2363,Z2363⟩,⟨(R u127 Z3163 127),Z7114,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4853 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5728,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6714 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R Z7245 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3615,(R Z7538 u88 88),(R Z162 u12 12)⟩,⟨Z995,(R Z5161 u102 102),Z995,Z995⟩,⟨(R u36 Z2035 36),Z5861,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2863,Z6831,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z437 65),Z3831,Z7684,(R u65 Z437 65)⟩,⟨(R u90 Z1267 90),Z5300,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2236 u108 108),Z6143,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3035 63),Z6979,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4756 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,Z5591,Z1478,Z1478⟩,⟨Z2390,Z6592,Z2390,Z2390⟩,⟨Z3215,Z7154,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z766 15),(R Z4879 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,Z5748,Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z6735,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3342,(R (R Z7288 u82 82) u118 118),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3451,Z7367,(R u1 Z16 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4901 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1894,(R Z5804 u102 102),Z1894,Z1894⟩,⟨(R Z2697 u100 100),(R Z6760 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z256,Z3688,(R (R Z7566 u88 88) u118 118),Z256⟩,⟨Z1075,Z5211,Z1075,Z1075⟩,⟨(R (R Z2080 u72 72) u102 102),Z5994,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u49 Z2917 49),Z6868,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3879,Z7805,(R u90 Z491 90)⟩,⟨Z1344,Z5447,Z1344,Z1344⟩,⟨Z2317,(R Z6222 u82 82),Z2317,Z2317⟩,⟨(R u44 Z3087 44),(R Z7046 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z705,(R Z4783 u72 72),Z705,Z705⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5658,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2495,Z6643,Z2495,Z2495⟩,⟨(R u127 Z3250 127),(R Z7194 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,Z7465,(R u1 Z40 1)⟩,⟨Z961,Z5091,Z961,Z961⟩,⟨Z1938,Z5823,Z1938,Z1938⟩,⟨Z2756,Z6792,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z317 15),Z3745,Z7620,(R u15 Z317 15)⟩,⟨Z1155,(R Z5249 u102 102),Z1155,Z1155⟩,⟨(R Z2133 u97 97),Z6031,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2966,(R Z6901 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4155 u102 102),(R Z7852 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1394,(R Z5474 u102 102),Z1394,Z1394⟩,⟨Z2351,(R Z6373 u88 88),Z2351,Z2351⟩,⟨Z3124,(R Z7092 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z723,(R Z4836 u72 72),Z723,Z723⟩,⟨Z1606,Z5704,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6692,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z7221 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R Z7511 u88 88),(R u65 Z115 65)⟩,⟨Z980,Z5136,Z980,Z980⟩,⟨Z2015,Z5849,Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6815,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z376,Z3794,(R Z7665 u118 118),Z376⟩,⟨Z1201,(R Z5280 u102 102),Z1201,Z1201⟩,⟨Z2169,(R Z6103 u82 82),Z2169,Z2169⟩,⟨(R u90 Z3006 90),(R Z6953 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4593 u102 102),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5496,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2367,Z6483,Z2367,Z2367⟩,⟨Z3177,Z7120,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),(R Z4857 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z5735,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6722,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u127 Z3299 127),(R Z7264 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z194,Z3619,(R Z7543 u88 88),Z194⟩,⟨Z1006,Z5173,Z1006,Z1006⟩,⟨Z2039,Z5865,Z2039,Z2039⟩,⟨Z2878,(R Z6837 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),Z3847,Z7702,(R u65 Z447 65)⟩,⟨(R u90 Z1317 90),Z5304,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2241,Z6155,Z2241,Z2241⟩,⟨(R u127 Z3045 127),Z7006,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4764 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z5605,Z1495,Z1495⟩,⟨(R Z2398 u102 102),Z6603,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3226,Z7160,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z787 79),(R Z4883 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5752,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2647,Z6740,Z2647,Z2647⟩,⟨Z3372,(R (R Z7292 u82 82) u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7392,(R u65 Z21 65)⟩,⟨Z926,Z5060,Z926,Z926⟩,⟨Z1912,(R Z5808 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2701 49),(R Z6765 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3703,Z7601,(R Z271 u22 22)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5217,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2084,Z6000,Z2084,Z2084⟩,⟨Z2935,Z6880,Z2935,Z2935⟩⟩,⟨⟨(R u76 Z498 76),Z3883,Z7822,(R u76 Z498 76)⟩,⟨Z1363,Z5452,Z1363,Z1363⟩,⟨Z2327,(R Z6238 u88 88),Z2327,Z2327⟩,⟨Z3099,(R Z7052 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z711,(R Z4805 u72 72),Z711,Z711⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5662,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2503 u108 108),Z6651,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R Z7488 u118 118),(R u65 Z63 65)⟩,⟨Z967,Z5098,Z967,Z967⟩,⟨(R Z1946 u34 34),Z5827,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2775 u22 22),(R Z6797 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,Z7631,(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5257,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2137 44),Z6067,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2988 u26 26),(R Z6913 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4246,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,(R Z5479 u102 102),Z1412,Z1412⟩,⟨Z2355,(R Z6388 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3128 63),Z7099,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4841 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,(R Z5718 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z6703 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R Z7229 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7519 u88 88),(R u65 Z126 65)⟩,⟨Z984,Z5144,Z984,Z984⟩,⟨Z2027,Z5853,Z2027,Z2027⟩,⟨(R u127 Z2841 127),Z6821,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3813,Z7670,Z406⟩,⟨Z1235,(R Z5284 u102 102),Z1235,Z1235⟩,⟨(R u98 Z2180 98),(R Z6115 u88 88),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u90 Z3010 90),(R Z6958 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4609 u102 102),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1438,Z5503,Z1438,Z1438⟩,⟨Z2371,Z6572,Z2371,Z2371⟩,⟨Z3196,(R Z7126 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4870 u72 72) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5740,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u49 Z2598 49),Z6727,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R Z7272 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3661,(R Z7548 u88 88),(R u1 Z213 1)⟩,⟨(R Z1020 u82 82),Z5177,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u36 Z2043 36),Z5871,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2884,Z6852,Z2884,Z2884⟩⟩,⟨⟨Z455,Z3856,Z7717,Z455⟩,⟨(R u90 Z1324 90),Z5308,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6160,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3056 127),Z7019,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z678,(R Z4769 u72 72),Z678,Z678⟩,⟨Z1503,(R Z5624 u102 102),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6616,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z7171,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4888 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5792 u102 102),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u36 Z2667 36),(R Z6746 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3380,(R Z7313 u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,(R Z7319 u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4893 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1837 36),(R Z5797 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2684,(R Z6751 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z232 65),Z3671,(R Z7554 u88 88),(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z5183,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2048 36),Z5959,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6857,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3864,Z7784,(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5431,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6175 u82 82),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3071,(R Z7034 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z691,(R Z4776 u72 72),Z691,Z691⟩,⟨(R u86 Z1528 86),Z5639,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7179 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R Z7404 u88 88),(R u65 Z28 65)⟩,⟨Z941,Z5067,Z941,Z941⟩,⟨(R Z1923 u97 97),(R Z5813 u102 102),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2738 113),Z6776,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3733,Z7608,(R (R Z295 u72 72) u102 102)⟩,⟨Z1132,Z5235,Z1132,Z1132⟩,⟨Z2110,Z6016,Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R Z6887 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4030 u72 72),Z7831,(R u90 Z504 90)⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨Z2342,Z6282,Z2342,Z2342⟩,⟨Z3115,(R Z7083 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z716,(R Z4810 u72 72),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5679 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6664,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R Z7501 u88 88),Z88⟩,⟨Z973,(R Z5118 u102 102),Z973,Z973⟩,⟨Z2001,Z5841,Z2001,Z2001⟩,⟨Z2806,(R Z6803 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z365,Z3762,Z7653,Z365⟩,⟨Z1188,Z5263,Z1188,Z1188⟩,⟨Z2146,Z6087,Z2146,Z2146⟩,⟨(R u90 Z2995 90),Z6943,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u76 Z594 76),Z4359,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5488,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2360,Z6435,Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z7110,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4850 u72 72) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R Z5723 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2543 49),(R Z6711 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R Z7535 u88 88),Z141⟩,⟨Z989,(R Z5158 u102 102),Z989,Z989⟩,⟨Z2032,Z5858,Z2032,Z2032⟩,⟨(R u127 Z2852 127),(R Z6827 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3826,Z7677,(R u1 Z424 1)⟩,⟨(R u90 Z1262 90),Z5296,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2199 44),Z6136,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 Z3024 63),Z6975,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4663,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1469,Z5508,Z1469,Z1469⟩,⟨Z2381,Z6588,Z2381,Z2381⟩,⟨Z3202,Z7149,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4875 u72 72) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1785,Z5745,Z1785,Z1785⟩,⟨(R u113 Z2623 113),Z6732,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,(R Z7280 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z7340,(R u1 Z9 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4898 u72 72),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1873,(R Z5801 u102 102),Z1873,Z1873⟩,⟨(R Z2694 u100 100),(R Z6756 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R Z7563 u88 88),(R u65 Z239 65)⟩,⟨(R u86 Z1053 86),Z5190,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5966,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6865,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u76 Z486 76),Z3874,Z7799,(R u76 Z486 76)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5443,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2300,(R Z6211 u82 82),Z2300,Z2300⟩,⟨(R u44 Z3083 44),(R Z7041 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z696,(R Z4780 u72 72),Z696,Z696⟩,⟨(R u86 Z1534 86),Z5655,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u44 Z2465 44),Z6631,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3247 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z7422,(R u1 Z36 1)⟩,⟨Z951,Z5071,Z951,Z951⟩,⟨Z1932,Z5817,Z1932,Z1932⟩,⟨(R u113 Z2745 113),Z6784,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,Z7614,(R u15 Z308 15)⟩,⟨Z1150,Z5244,Z1150,Z1150⟩,⟨Z2121,(R Z6024 u118 118),Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6897,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4047 u72 72),Z7841,(R u15 Z531 15)⟩,⟨Z1390,Z5462,Z1390,Z1390⟩,⟨Z2348,(R Z6354 u88 88),Z2348,Z2348⟩,⟨(R Z3121 u108 108),(R Z7088 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z720,(R Z4827 u72 72),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5694,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6689,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z7218 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3561,(R Z7508 u88 88),(R u1 Z102 1)⟩,⟨Z977,(R Z5129 u102 102),Z977,Z977⟩,⟨Z2007,Z5846,Z2007,Z2007⟩,⟨(R u63 Z2815 63),Z6811,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z372,Z3769,Z7661,Z372⟩,⟨Z1192,Z5267,Z1192,Z1192⟩,⟨Z2155,(R Z6095 u118 118),Z2155,Z2155⟩,⟨Z3003,(R Z6950 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z605 76),(R Z4519 u102 102),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u90 Z1431 90),Z5492,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2364,Z6447,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z7115,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4854 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5729,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6717 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3296 127),(R Z7258 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3616,(R Z7539 u88 88),(R u76 Z175 76)⟩,⟨Z996,(R Z5162 u102 102),Z996,Z996⟩,⟨(R u36 Z2036 36),Z5862,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2871,Z6832,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3832,(R Z7685 u118 118),(R u65 Z440 65)⟩,⟨(R u90 Z1268 90),Z5301,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2237 u108 108),Z6144,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),(R Z6980 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4757 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R Z5599 u102 102),Z1481,Z1481⟩,⟨Z2393,(R Z6595 u118 118),Z2393,Z2393⟩,⟨Z3222,Z7155,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z767 15),(R Z4880 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5749,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2634 113),Z6736,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3345,(R Z7289 u82 82),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7379,(R u1 Z18 1)⟩,⟨Z917,(R Z4902 u72 72),Z917,Z917⟩,⟨Z1896,(R Z5805 u102 102),Z1896,Z1896⟩,⟨(R Z2698 u100 100),(R Z6761 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z258,Z3697,Z7577,Z258⟩,⟨(R u86 Z1110 86),(R Z5213 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5995,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u49 Z2920 49),Z6871,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z492,Z3880,Z7812,Z492⟩,⟨Z1345,Z5448,Z1345,Z1345⟩,⟨Z2318,(R Z6223 u82 82),Z2318,Z2318⟩,⟨Z3089,(R Z7047 u82 82),Z3089,Z3089⟩⟩,⟨⟨Z706,(R Z4801 u72 72),Z706,Z706⟩,⟨(R u90 Z1538 90),Z5659,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2496,Z6644,Z2496,Z2496⟩,⟨(R u127 Z3251 127),(R Z7199 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,Z7473,(R u1 Z41 1)⟩,⟨Z964,(R Z5093 u102 102),Z964,Z964⟩,⟨Z1939,Z5824,Z1939,Z1939⟩,⟨Z2764,(R Z6793 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3746,Z7622,(R u15 Z320 15)⟩,⟨Z1167,Z5254,Z1167,Z1167⟩,⟨(R Z2134 u97 97),(R Z6035 u82 82),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2971,(R (R Z6903 u82 82) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4217 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R Z5475 u102 102),Z1399,Z1399⟩,⟨Z2352,(R Z6374 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3125 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4837 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1617,Z5705,Z1617,Z1617⟩,⟨(R u113 Z2530 113),(R Z6695 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z7224 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R Z7513 u88 88),(R u65 Z116 65)⟩,⟨Z981,(R Z5139 u102 102),Z981,Z981⟩,⟨Z2016,Z5850,Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6817,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z377,Z3797,Z7666,Z377⟩,⟨Z1202,(R Z5281 u102 102),Z1202,Z1202⟩,⟨(R u98 Z2170 98),(R Z6104 u82 82),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u90 Z3007 90),(R Z6955 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4594 u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u90 Z1435 90),Z5497,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2368,Z6503,Z2368,Z2368⟩,⟨Z3182,Z7121,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z749 79),(R Z4858 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z5736,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2595 49),Z6723,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3300 127),(R Z7265 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3620,(R (R Z7544 u88 88) u118 118),(R u1 Z195 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5174,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2040,Z5866,Z2040,Z2040⟩,⟨Z2881,Z6838,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z449 65),Z3848,Z7709,(R u65 Z449 65)⟩,⟨(R u90 Z1318 90),Z5305,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2243 44),Z6156,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3049 127),Z7013,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4765 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R Z5618 u102 102),Z1496,Z1496⟩,⟨(R Z2399 u102 102),Z6604,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3227 u118 118),Z7167,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4885 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1817 u97 97),(R Z5789 u102 102),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u36 Z2664 36),Z6741,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3375,(R Z7307 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7395 u118 118),(R u65 Z22 65)⟩,⟨Z935,Z5061,Z935,Z935⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z5809 u102 102),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2705 49),Z6767,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3704,Z7602,(R Z272 u22 22)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5218,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2104,Z6003,Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R Z6881 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3884,Z7827,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1364,Z5453,Z1364,Z1364⟩,⟨Z2328,Z6242,Z2328,Z2328⟩,⟨Z3106,(R Z7054 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z712,(R Z4806 u72 72),Z712,Z712⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5673 u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2505 u108 108),Z6659,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3524,(R Z7494 u88 88),(R u98 (R u65 Z65 65) 98)⟩,⟨Z969,Z5099,Z969,Z969⟩,⟨Z1948,Z5833,Z1948,Z1948⟩,⟨(R Z2776 u22 22),(R Z6798 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R Z7632 u118 118),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R Z5259 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2139 44),Z6071,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2989 u26 26),(R Z6914 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4247,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5480 u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2356,(R Z6390 u88 88),Z2356,Z2356⟩,⟨(R u63 Z3137 63),Z7100,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4845 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1630,(R Z5719 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2536 113),(R Z6704 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R Z7230 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R (R Z7520 u88 88) u118 118),(R u65 Z127 65)⟩,⟨Z985,Z5145,Z985,Z985⟩,⟨Z2028,Z5854,Z2028,Z2028⟩,⟨(R u127 Z2846 127),Z6822,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3814,(R Z7671 u118 118),(R u1 Z408 1)⟩,⟨Z1247,Z5289,Z1247,Z1247⟩,⟨(R u98 Z2182 98),Z6119,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3012,Z6964,Z3012,Z3012⟩⟩,⟨⟨Z618,(R Z4611 u102 102),Z618,Z618⟩,⟨(R u76 Z1439 76),Z5504,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2375,Z6575,Z2375,Z2375⟩,⟨Z3197,Z7139,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4871 u72 72) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R u49 Z2609 49),Z6728,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,(R Z7274 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3665,(R Z7549 u88 88),(R u65 Z221 65)⟩,⟨(R Z1021 u88 88),Z5178,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2044,Z5872,Z2044,Z2044⟩,⟨Z2885,Z6853,Z2885,Z2885⟩⟩,⟨⟨Z459,Z3858,Z7727,Z459⟩,⟨(R u90 Z1326 90),Z5309,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2248 44),(R Z6163 u118 118),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3057 127),(R Z7020 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z684,(R Z4771 u72 72),Z684,Z684⟩,⟨Z1504,Z5634,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6617,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7172 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4889 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5793 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2669,Z6747,Z2669,Z2669⟩,⟨Z3392,(R Z7314 u88 88),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z7331,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4894 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5798 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2686,(R Z6752 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R (R Z7555 u88 88) u118 118),(R u65 Z233 65)⟩,⟨Z1049,Z5186,Z1049,Z1049⟩,⟨(R u36 Z2049 36),(R Z5962 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6860,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3866,Z7791,(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5436,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z6178 u82 82) u88 88),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u44 Z3074 44),Z7035,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z693,(R Z4777 u72 72),Z693,Z693⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5643,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7181 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R Z7407 u88 88),(R u65 Z31 65)⟩,⟨Z948,Z5068,Z948,Z948⟩,⟨Z1926,(R Z5814 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2739 113),(R Z6777 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3735,Z7609,Z300⟩,⟨Z1133,Z5236,Z1133,Z1133⟩,⟨Z2112,Z6018,Z2112,Z2112⟩,⟨(R u113 Z2953 113),Z6889,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,(R Z4034 u72 72),(R Z7832 u118 118),Z512⟩,⟨Z1382,Z5459,Z1382,Z1382⟩,⟨Z2344,(R Z6286 u118 118),Z2344,Z2344⟩,⟨(R Z3118 u108 108),(R Z7084 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z717,(R Z4811 u72 72),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5690,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6667 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R Z7504 u88 88),(R u1 Z90 1)⟩,⟨Z974,Z5120,Z974,Z974⟩,⟨Z2002,Z5843,Z2002,Z2002⟩,⟨(R u63 Z2808 63),(R (R Z6804 u88 88) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z366,Z3763,Z7654,Z366⟩,⟨Z1189,Z5264,Z1189,Z1189⟩,⟨(R u44 Z2148 44),Z6088,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2997,(R Z6946 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z599 76),Z4361,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1426 76),Z5489,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2361,Z6436,Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z7111,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4851 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R Z5724 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2545 49),(R Z6712 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),(R Z7237 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z147,Z3613,(R Z7536 u88 88),Z147⟩,⟨Z990,(R Z5159 u102 102),Z990,Z990⟩,⟨Z2033,Z5859,Z2033,Z2033⟩,⟨Z2855,Z6828,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3829,Z7682,(R u1 Z426 1)⟩,⟨(R u90 Z1264 90),Z5297,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,Z6139,Z2229,Z2229⟩,⟨(R u63 Z3025 63),Z6976,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4751 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,Z5587,Z1470,Z1470⟩,⟨Z2386,Z6590,Z2386,Z2386⟩,⟨Z3203,Z7151,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z761 15),(R Z4876 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,Z5746,Z1791,Z1791⟩,⟨(R u113 Z2624 113),Z6733,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z7282 u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,Z7350,(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R Z4899 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1892,(R Z5802 u102 102),Z1892,Z1892⟩,⟨Z2695,(R Z6757 u82 82),Z2695,Z2695⟩⟩,⟨⟨Z247,Z3684,(R (R Z7564 u88 88) u118 118),Z247⟩,⟨(R u86 Z1057 86),Z5192,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5968,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2912,Z6866,Z2912,Z2912⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3875,Z7800,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1341,(R Z5445 u102 102),Z1341,Z1341⟩,⟨Z2303,(R Z6219 u82 82),Z2303,Z2303⟩,⟨(R u44 Z3085 44),(R Z7042 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z697,(R Z4781 u72 72),Z697,Z697⟩,⟨(R u86 Z1535 86),Z5656,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2478,Z6639,Z2478,Z2478⟩,⟨(R u127 Z3248 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,Z7426,(R u1 Z37 1)⟩,⟨Z952,Z5072,Z952,Z952⟩,⟨Z1933,Z5819,Z1933,Z1933⟩,⟨(R Z2750 u118 118),Z6787,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3741,Z7615,(R u15 Z309 15)⟩,⟨Z1153,Z5245,Z1153,Z1153⟩,⟨(R Z2130 u97 97),Z6027,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2961,Z6898,Z2961,Z2961⟩⟩,⟨⟨(R Z536 u12 12),(R Z4153 u102 102),(R Z7849 u118 118),(R Z536 u12 12)⟩,⟨Z1392,Z5463,Z1392,Z1392⟩,⟨Z2349,(R Z6358 u88 88),Z2349,Z2349⟩,⟨(R Z3122 u108 108),(R Z7089 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z721,(R (R Z4829 u72 72) u102 102),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5696,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6690,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z7219 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z7509 u88 88),(R u1 Z104 1)⟩,⟨Z978,Z5131,Z978,Z978⟩,⟨Z2009,Z5847,Z2009,Z2009⟩,⟨(R u63 Z2823 63),Z6812,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z374,Z3771,Z7663,Z374⟩,⟨Z1199,(R Z5278 u102 102),Z1199,Z1199⟩,⟨(R u98 Z2167 98),(R Z6096 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u90 Z3004 90),(R Z6951 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u76 Z608 76),Z4545,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5493,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2365,Z6477,Z2365,Z2365⟩,⟨(R u127 Z3165 127),(R Z7116 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4855 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5730,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6719,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R Z7259 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3617,(R Z7540 u88 88),(R u76 Z181 76)⟩,⟨Z1004,(R Z5163 u102 102),Z1004,Z1004⟩,⟨(R u36 Z2037 36),Z5863,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2872,Z6835,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z441 65),Z3837,Z7686,(R u65 Z441 65)⟩,⟨Z1287,Z5302,Z1287,Z1287⟩,⟨(R Z2238 u108 108),Z6147,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),Z6981,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4759 u72 72) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,Z5601,Z1482,Z1482⟩,⟨(R Z2395 u102 102),Z6599,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3224 u118 118),(R Z7156 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4881 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5750,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2635 113),Z6737,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,(R (R Z7290 u82 82) u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7380,(R u65 Z19 65)⟩,⟨Z922,(R Z4903 u72 72),Z922,Z922⟩,⟨Z1897,(R Z5806 u102 102),Z1897,Z1897⟩,⟨(R Z2699 u100 100),(R (R Z6762 u82 82) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z262,Z3699,Z7598,Z262⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5214,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5996,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z6878,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3881,Z7816,(R u76 Z496 76)⟩,⟨Z1355,Z5450,Z1355,Z1355⟩,⟨Z2319,(R (R Z6227 u82 82) u118 118),Z2319,Z2319⟩,⟨(R u44 Z3091 44),(R Z7049 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z707,(R Z4802 u72 72),Z707,Z707⟩,⟨(R u90 Z1539 90),Z5660,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2501 u108 108),(R Z6647 u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3252 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,Z7476,(R u1 Z43 1)⟩,⟨Z965,Z5095,Z965,Z965⟩,⟨Z1940,Z5825,Z1940,Z1940⟩,⟨Z2767,(R Z6794 u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z340 79),Z3747,Z7627,(R u79 Z340 79)⟩,⟨Z1168,Z5255,Z1168,Z1168⟩,⟨(R Z2135 u97 97),Z6038,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2977,(R Z6905 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4219 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,(R Z5477 u102 102),Z1401,Z1401⟩,⟨Z2353,(R Z6378 u88 88),Z2353,Z2353⟩,⟨(R u63 Z3126 63),(R Z7094 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4838 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1627,Z5707,Z1627,Z1627⟩,⟨(R u113 Z2531 113),Z6699,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z7226 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R Z7515 u88 88),(R u65 Z117 65)⟩,⟨Z982,Z5141,Z982,Z982⟩,⟨Z2024,Z5851,Z2024,Z2024⟩,⟨(R u127 Z2837 127),Z6818,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z378,Z3810,Z7667,Z378⟩,⟨(R Z1205 u22 22),(R Z5282 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u98 Z2171 98),Z6106,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3008,(R Z6956 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4602 u102 102),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5498,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2369,Z6519,Z2369,Z2369⟩,⟨Z3194,Z7124,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4868 u72 72) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z5737,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2596 49),Z6724,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3316,(R Z7268 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3642,(R Z7545 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5175,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u36 Z2041 36),Z5868,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2882,Z6849,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z450 65),Z3849,Z7715,(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),Z5306,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6158,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3050 127),Z7016,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,(R Z4766 u72 72),Z669,Z669⟩,⟨Z1497,(R Z5621 u102 102),Z1497,Z1497⟩,⟨(R Z2400 u102 102),Z6607,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3228 u118 118),Z7169,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4886 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5790 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3376,(R Z7308 u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,Z7396,(R u65 Z24 65)⟩,⟨Z936,Z5062,Z936,Z936⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5810 u102 102),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2706 49),Z6772,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3706,Z7604,(R Z273 u22 22)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5219,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2105,Z6007,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6882,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3885,(R Z7828 u118 118),(R u76 Z500 76)⟩,⟨Z1366,(R Z5455 u102 102),Z1366,Z1366⟩,⟨Z2329,Z6270,Z2329,Z2329⟩,⟨Z3108,Z7056,Z3108,Z3108⟩⟩,⟨⟨Z713,(R Z4807 u72 72),Z713,Z713⟩,⟨(R u90 Z1545 90),(R Z5676 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2509 49),Z6660,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R Z7497 u88 88),(R u65 Z66 65)⟩,⟨Z970,Z5100,Z970,Z970⟩,⟨(R Z1950 u34 34),Z5835,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2777 u22 22),(R Z6799 u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3759,Z7636,(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5260,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2140 44),Z6072,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2990 u26 26),(R Z6916 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4333 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5481,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2357,(R (R Z6395 u88 88) u118 118),Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z7104,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4846 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1631,(R Z5720 u102 102),Z1631,Z1631⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6706,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3273 63),(R Z7231 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R Z7521 u88 88),(R u65 Z128 65)⟩,⟨Z986,Z5146,Z986,Z986⟩,⟨Z2029,Z5855,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6823,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3816,Z7672,(R u1 Z411 1)⟩,⟨Z1248,Z5290,Z1248,Z1248⟩,⟨(R Z2185 u108 108),Z6120,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z6968,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),(R Z4613 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),Z5505,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2377,Z6576,Z2377,Z2377⟩,⟨Z3199,Z7142,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4872 u72 72) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),Z5742,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2610 49),(R Z6729 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z7275 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3666,(R (R Z7550 u88 88) u118 118),(R u65 Z225 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5179,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2045,Z5955,Z2045,Z2045⟩,⟨Z2891,(R Z6854 u118 118),Z2891,Z2891⟩⟩,⟨⟨Z466,Z3859,(R Z7730 u118 118),Z466⟩,⟨(R u90 Z1327 90),Z5310,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6166,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3061 127),Z7021,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,(R Z4772 u72 72),Z688,Z688⟩,⟨Z1510,Z5635,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6618,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4890 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1828 36),(R Z5794 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2678,(R Z6748 u82 82),Z2678,Z2678⟩,⟨Z3393,(R Z7316 u88 88),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3412,Z7332,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4895 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z5799 u102 102),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨Z2688,(R Z6753 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z237 65),Z3675,(R Z7561 u88 88),(R u65 Z237 65)⟩,⟨(R u86 Z1051 86),Z5188,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2050,(R Z5963 u82 82),Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u118 118),Z6862,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z484 u26 26),Z3868,(R Z7794 u118 118),(R Z484 u26 26)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5439,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6203 u82 82),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3075,(R Z7037 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z694,(R Z4778 u72 72),Z694,Z694⟩,⟨(R u90 Z1532 90),Z5648,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6627,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7184 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3491,(R (R Z7409 u88 88) u118 118),(R (R u65 Z34 65) u97 97)⟩,⟨Z949,Z5069,Z949,Z949⟩,⟨Z1927,(R Z5815 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2743 113),Z6778,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3737,Z7611,(R u15 Z302 15)⟩,⟨Z1136,Z5240,Z1136,Z1136⟩,⟨Z2113,Z6019,Z2113,Z2113⟩,⟨(R u113 Z2955 113),Z6890,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4042 u72 72),Z7837,(R u15 Z524 15)⟩,⟨Z1388,Z5460,Z1388,Z1388⟩,⟨Z2345,Z6290,Z2345,Z2345⟩,⟨Z3119,(R Z7086 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z718,(R Z4812 u72 72),Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5691,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6671,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R Z7505 u88 88),(R u1 Z91 1)⟩,⟨Z975,Z5125,Z975,Z975⟩,⟨Z2004,Z5844,Z2004,Z2004⟩,⟨(R u63 Z2811 63),(R Z6805 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z369,Z3764,Z7659,Z369⟩,⟨Z1190,Z5265,Z1190,Z1190⟩,⟨(R u44 Z2149 44),Z6089,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z2998 90),(R Z6947 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z602 76),Z4363,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1428 76),Z5490,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2362,Z6440,Z2362,Z2362⟩,⟨(R u127 Z3162 127),Z7112,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4852 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z5725,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),Z6713,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R Z7241 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3614,(R (R Z7537 u88 88) u118 118),(R u36 Z160 36)⟩,⟨Z994,(R Z5160 u102 102),Z994,Z994⟩,⟨Z2034,Z5860,Z2034,Z2034⟩,⟨Z2859,Z6830,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R Z7683 u118 118),(R u65 Z434 65)⟩,⟨(R u90 Z1265 90),Z5299,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2235,Z6140,Z2235,Z2235⟩,⟨(R u63 Z3031 63),Z6978,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4753 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,(R Z5589 u102 102),Z1471,Z1471⟩,⟨Z2387,Z6591,Z2387,Z2387⟩,⟨Z3209,Z7152,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z762 15),(R Z4878 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5747,Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R Z6734 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3328,(R Z7287 u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,Z7363,(R u1 Z15 1)⟩,⟨(R Z888 u26 26),(R Z4900 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1893,(R Z5803 u102 102),Z1893,Z1893⟩,⟨(R Z2696 u100 100),(R Z6758 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z249,Z3686,(R Z7565 u88 88),Z249⟩,⟨(R u86 Z1058 86),Z5210,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5974 u88 88),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2914 49),(R Z6867 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3878,Z7802,(R u76 Z489 76)⟩,⟨Z1343,Z5446,Z1343,Z1343⟩,⟨Z2316,(R Z6220 u82 82),Z2316,Z2316⟩,⟨Z3086,(R Z7044 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z702,(R Z4782 u72 72),Z702,Z702⟩,⟨Z1536,Z5657,Z1536,Z1536⟩,⟨Z2494,Z6640,Z2494,Z2494⟩,⟨(R u127 Z3249 127),(R Z7189 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,Z7430,(R u1 Z38 1)⟩,⟨Z960,Z5090,Z960,Z960⟩,⟨Z1934,Z5820,Z1934,Z1934⟩,⟨Z2755,(R Z6791 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z315 15),Z3742,Z7617,(R u15 Z315 15)⟩,⟨Z1154,Z5247,Z1154,Z1154⟩,⟨(R Z2131 u97 97),Z6028,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2965,Z6900,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4154 u102 102),Z7850,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,(R Z5473 u102 102),Z1393,Z1393⟩,⟨Z2350,(R Z6371 u88 88),Z2350,Z2350⟩,⟨(R Z3123 u108 108),(R Z7091 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z722,(R Z4831 u72 72),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5698,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6691,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z7220 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z113,Z3575,(R (R Z7510 u88 88) u118 118),Z113⟩,⟨Z979,Z5134,Z979,Z979⟩,⟨Z2010,Z5848,Z2010,Z2010⟩,⟨(R u63 Z2824 63),Z6814,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z375,Z3773,Z7664,Z375⟩,⟨Z1200,(R Z5279 u102 102),Z1200,Z1200⟩,⟨Z2168,Z6099,Z2168,Z2168⟩,⟨Z3005,(R Z6952 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z612 76),Z4547,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u90 Z1433 90),Z5495,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2366,Z6479,Z2366,Z2366⟩,⟨(R u127 Z3166 127),Z7119,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4856 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u98 Z1758 98),Z5734,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6720,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u127 Z3298 127),(R Z7262 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3618,(R Z7542 u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨Z1005,(R Z5164 u102 102),Z1005,Z1005⟩,⟨Z2038,Z5864,Z2038,Z2038⟩,⟨Z2875,Z6836,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R Z7687 u118 118),(R u65 Z446 65)⟩,⟨(R u90 Z1315 90),Z5303,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2240 u108 108),Z6148,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3042,Z7002,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z658 79),(R Z4762 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z5604,Z1494,Z1494⟩,⟨(R Z2396 u102 102),Z6600,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3225 u118 118),Z7157,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4882 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5751,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2636 113),Z6739,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,(R Z7291 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7382,(R u65 Z20 65)⟩,⟨Z925,Z5058,Z925,Z925⟩,⟨Z1911,(R Z5807 u102 102),Z1911,Z1911⟩,⟨Z2700,(R Z6763 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R Z270 u22 22),Z3701,Z7599,(R Z270 u22 22)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5215,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2083,Z5999,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6879 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3882,Z7820,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1361,Z5451,Z1361,Z1361⟩,⟨Z2326,(R Z6231 u82 82),Z2326,Z2326⟩,⟨Z3093,(R Z7050 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z708,(R (R Z4804 u72 72) u102 102),Z708,Z708⟩,⟨(R u86 Z1541 86),Z5661,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2502 u108 108),(R Z6648 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3253 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7483,(R u65 Z62 65)⟩,⟨Z966,Z5096,Z966,Z966⟩,⟨Z1944,Z5826,Z1944,Z1944⟩,⟨Z2774,(R Z6795 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z341 79),Z3749,Z7629,(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),Z5256,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R Z6046 u88 88),Z2136,Z2136⟩,⟨Z2986,(R Z6910 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),Z4245,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1403,(R Z5478 u102 102),Z1403,Z1403⟩,⟨Z2354,(R Z6386 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3127 63),Z7098,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4840 u72 72) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1628,(R Z5717 u102 102),Z1628,Z1628⟩,⟨(R u113 Z2533 113),Z6700,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),(R Z7227 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3587,(R Z7518 u88 88),(R u65 Z118 65)⟩,⟨Z983,Z5143,Z983,Z983⟩,⟨Z2025,Z5852,Z2025,Z2025⟩,⟨(R u127 Z2840 127),Z6820,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z379,Z3811,Z7669,Z379⟩,⟨(R Z1208 u22 22),(R Z5283 u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u98 Z2179 98),(R Z6114 u88 88),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u90 Z3009 90),(R (R Z6957 u88 88) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4606 u102 102),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1437 76),Z5499,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2370,Z6571,Z2370,Z2370⟩,⟨Z3195,Z7125,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4869 u72 72) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5739,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u49 Z2597 49),Z6725,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z7269 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3654,(R Z7546 u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5176,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u36 Z2042 36),Z5869,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2883,Z6850,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R Z7716 u118 118),(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),Z5307,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2245 44),Z6159,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3051 127),Z7018,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,(R Z4767 u72 72),Z671,Z671⟩,⟨Z1500,(R Z5622 u102 102),Z1500,Z1500⟩,⟨Z2401,Z6615,Z2401,Z2401⟩,⟨(R Z3229 u118 118),(R Z7170 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4887 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1824 36),(R Z5791 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2666 36),Z6745,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3378,(R Z7309 u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7397 u118 118),(R u65 Z25 65)⟩,⟨Z937,(R Z5064 u102 102),Z937,Z937⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z5811 u102 102),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),Z6773,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3726,Z7605,(R u86 Z281 86)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2107,Z6008,Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R Z6883 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3886,Z7829,(R u90 (R u76 Z501 76) 90)⟩,⟨Z1367,Z5456,Z1367,Z1367⟩,⟨Z2330,Z6278,Z2330,Z2330⟩,⟨Z3110,Z7065,Z3110,Z3110⟩⟩,⟨⟨Z714,(R Z4808 u72 72),Z714,Z714⟩,⟨(R u86 Z1546 86),(R Z5677 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2510 49),Z6662,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3536,(R Z7498 u88 88),(R u98 (R u65 Z68 65) 98)⟩,⟨Z971,Z5101,Z971,Z971⟩,⟨Z1977,Z5839,Z1977,Z1977⟩,⟨(R Z2778 u22 22),(R Z6800 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z354,Z3760,Z7640,Z354⟩,⟨Z1181,Z5261,Z1181,Z1181⟩,⟨Z2142,Z6075,Z2142,Z2142⟩,⟨(R Z2991 u26 26),(R Z6918 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4335 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1421 90),Z5484,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2358,(R Z6398 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z7106,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4847 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),(R Z5721 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2541,Z6707,Z2541,Z2541⟩,⟨(R u63 Z3274 63),(R Z7234 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,(R Z7532 u88 88),(R u65 Z129 65)⟩,⟨Z987,Z5147,Z987,Z987⟩,⟨Z2030,Z5856,Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z6825,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,Z7675,(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),Z5294,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u63 Z3019 63),Z6970,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4615 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨Z2378,Z6579,Z2378,Z2378⟩,⟨Z3200,Z7144,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4873 u72 72) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1774 36),Z5743,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2621 113),Z6730,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R (R Z7276 u82 82) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3668,(R Z7551 u88 88),(R u65 Z226 65)⟩,⟨Z1023,Z5180,Z1023,Z1023⟩,⟨Z2046,Z5956,Z2046,Z2046⟩,⟨Z2902,Z6855,Z2902,Z2902⟩⟩,⟨⟨Z477,Z3860,Z7731,Z477⟩,⟨(R u90 Z1330 90),Z5311,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6168,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3062 127),Z7024,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,(R Z4773 u72 72),Z689,Z689⟩,⟨Z1516,Z5636,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6619,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7176 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4891 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5795 u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2680,(R Z6749 u82 82),Z2680,Z2680⟩,⟨Z3394,(R Z7317 u88 88),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29039 ok29039)
