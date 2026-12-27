import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s33576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 936823496532164616) (lf 90117)) (node (lf 1315106069256880132) (lf 138546787188803) (lf 945853785531105330) (lf 1315106069256880132)) (node (lf 7315480645) (lf 9298275991627431346204) (lf 7315480645) (lf 7315480645)) (node (lf 16040943787) (lf 76972189581324) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368171745412) (lf 3342675) (lf 8560226075896518934540) (lf 92368171745412)) (node (lf 91277957943850287122169870) (lf 954855485616750608) (lf 9002956978249003581520) (lf 91277957943850287122169870)) (node (lf 102157552558725185994768402) (lf 9298239969427482083368) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 134153237332004) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 13086425104) (lf 936839987327189028) (lf 10403094675)) (node (lf 136352328237224) (lf 1135024762163740688) (lf 136352328237224) (lf 136352328237224)) (node (lf 138003407855771) (lf 1080963973643829302) (lf 138003407855771) (lf 138003407855771)) (node (lf 2040053) (lf 1044942872669577284) (lf 2040053) (lf 2040053))) (node (node (lf 1946378261) (lf 107213658587176) (lf 9002947947960004640806) (lf 1946378261)) (node (lf 1597507) (lf 1117009263874179096) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1080983764853276744) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 9002677715489687502856) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3162419) (lf 7748299120674179547148) (lf 1335435)) (node (lf 8486285992611741450374) (lf 981902379597906006) (lf 7748569363040101335100) (lf 8486285992611741450374)) (node (lf 61028197523471) (lf 837761894499958824) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 1044940126306500620) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624270987) (lf 3162467) (lf 945837291111481364) (lf 13624270987)) (node (lf 62126769446953) (lf 1080959575597105168) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933445) (lf 9150422825756193669166) (lf 5704933445) (lf 5704933445)) (node (lf 139104664576213) (lf 860285396771553322) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981044251920580612) (lf 117660831105040) (lf 134148203610148) (lf 10182981044251920580612)) (node (lf 7010609527555859234970) (lf 1116978477548142616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389353501) (lf 8855392020763685584954) (lf 8389353501) (lf 8389353501)) (node (lf 16846315707) (lf 945866977925742655) (lf 16846315707) (lf 16846315707))) (node (node (lf 846763051944411276) (lf 954870335063883822) (lf 1044928579286925354) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 8264898035527627112476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 8855446078252865290324) (lf 7986815079) (lf 7986815079)) (node (lf 17249018097) (lf 7674593206973476683784) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 9002758782482003574796) (lf 13221568645)) (node (lf 15637749927) (lf 85763786211344) (lf 7748569367438147846212) (lf 15637749927)) (node (lf 1712209) (lf 9298023796645367906344) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 882786897200971796) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301723147) (lf 3375473) (lf 7305757411287486660628) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 1008908577555300368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443416725) (lf 1135002771931070510) (lf 16443416725) (lf 16443416725)) (node (lf 8121147495) (lf 115455096930352) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 107215269134360) (lf 1098986069003108388) (lf 5838921751)) (node (lf 1548475) (lf 954858784151683096) (lf 1548475) (lf 1548475)) (node (lf 778319) (lf 7896134310629814681664) (lf 778319) (lf 778319)) (node (lf 8389566525) (lf 115455969452114) (lf 8389566525) (lf 8389566525))) (node (node (lf 1564827) (lf 1008913531129298998) (lf 1044942872669356080) (lf 1564827)) (node (lf 1035945575395639430) (lf 8855256896282189807644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 12818571312) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 1098953083654111240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 7453367388276404027404) (lf 13355901063)) (node (lf 102816082649227) (lf 819740897712504848) (lf 9002947965552190685254) (lf 102816082649227)) (node (lf 62128917192777) (lf 8855392010868080934952) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 105015306240036) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 3449251) (lf 7748542319452104507412) (lf 44533509398537)) (node (lf 11437512784544503480342) (lf 119852807815184) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950549) (lf 9298167915131978907694) (lf 16711950549) (lf 16711950549)) (node (lf 66528440393833) (lf 882810542942093372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107127819) (lf 878301993364799516) (lf 127550597431332) (lf 6107127819)) (node (lf 516155) (lf 963875879145439256) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 9298239982621621616704) (lf 1892581) (lf 1892581)) (node (lf 1007711) (lf 7748263089678137262088) (lf 1007711) (lf 1007711))) (node (node (lf 6510092321) (lf 1008913531800387648) (lf 1099005860212703280) (lf 6510092321)) (node (lf 7181295691) (lf 981870486714122268) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388457) (lf 860290892048072712) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490073) (lf 8560172030501967134728) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 9002956938666584981512) (lf 155659)) (node (lf 56628540203047) (lf 981897981551394894) (lf 1098976173398786098) (lf 56628540203047)) (node (lf 7315480589) (lf 7822203205952626606120) (lf 7315480589) (lf 7315480589)) (node (lf 1126030764498567338) (lf 860285394758287372) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1138699) (lf 3490135) (lf 945832894810177548) (lf 1138699)) (node (lf 855780147877691534) (lf 1080956277062172688) (lf 1044950569519480914) (lf 855780147877691534)) (node (lf 120410953392339) (lf 819750794525327406) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 860290894061338662) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161207443) (lf 95668450738192) (lf 882798990016725028) (lf 14161207443)) (node (lf 32439015923739) (lf 1080987063388209168) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868826) (lf 8265123229802647207990) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056315) (lf 1098986074036666436) (lf 2056315) (lf 2056315))) (node (node (lf 1946329101) (lf 981891932425502760) (lf 882798990016774186) (lf 1946329101)) (node (lf 680003) (lf 1117024657037197336) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1117015860944044104) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 846751500763168776) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3506487) (lf 747674506507878412) (lf 1089541)) (node (lf 26940786663461) (lf 1135024766928781398) (lf 1044938474891575356) (lf 26940786663461)) (node (lf 131405666967755) (lf 8264979106917989695528) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 122604942622732) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 3309923) (lf 7231871355800711905300) (lf 1155085)) (node (lf 11216124826914795094032) (lf 864791188308672528) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 7822284274044454305838) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 945860936517435434) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 131954482479120) (lf 1098976173398310948) (lf 117108525670547)) (node (lf 1548349) (lf 864783491727163416) (lf 1548349) (lf 1548349)) (node (lf 1024097) (lf 9298167921729048674362) (lf 1024097) (lf 1024097)) (node (lf 9298289549712696230074) (lf 111057922941002) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221207) (lf 1080971124630487086) (lf 97863783039024) (lf 221207)) (node (lf 56630687883271) (lf 6715398554930970476572) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798663) (lf 9298276022413756923988) (lf 7986798663) (lf 7986798663)) (node (lf 17248821441) (lf 7231889363602151653384) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3178821) (lf 891789696731316236) (lf 1105927)) (node (lf 1400875) (lf 102258473893904) (lf 8560235113882099269700) (lf 1400875)) (node (lf 5436465169) (lf 1008898681950765096) (lf 5436465169) (lf 5436465169)) (node (lf 111225344864161882050265136) (lf 909808494965243924) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13892706443) (lf 3506545) (lf 846758101054357524) (lf 13892706443)) (node (lf 12685041813) (lf 105557948629008) (lf 12685041813) (lf 12685041813)) (node (lf 65426780905495) (lf 9150512897748741242926) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 7248535600) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429905047) (lf 113262784528408) (lf 1098987168514752548) (lf 14429905047)) (node (lf 16980091067) (lf 1116988373152940056) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 8855392024062220468288) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 1099005865245966440) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564815) (lf 981891933633462330) (lf 1044943972181000240) (lf 1564815)) (node (lf 40136939708425) (lf 8264979100320919928860) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 630578720997998600) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375377) (lf 801715507710803976) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3244363) (lf 9002893890470824935436) (lf 13745036271623)) (node (lf 1540266) (lf 927827290380009488) (lf 9003056051943247773766) (lf 1540266)) (node (lf 101553901350691461298454544) (lf 8265105207707556298792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852679219) (lf 107758515421220) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 7748569341049868779540) (lf 82209907429036952849072140)) (node (lf 16577388711) (lf 138546787188752) (lf 16577388711) (lf 16577388711)) (node (lf 16644751572) (lf 7084387493895012302902) (lf 16644751572) (lf 16644751572)) (node (lf 1693423836756623476) (lf 103361341546556) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 936839987327270950) (lf 10537361547)) (node (lf 1564859) (lf 1116998268757737496) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 1080977167783411784) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 666607514057605128) (lf 2105595) (lf 2105595))) (node (node (lf 123158188531868) (lf 1135012670153392192) (lf 7674728338052042227762) (lf 123158188531868)) (node (lf 129207314800843) (lf 1134992876326420508) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 909832137216704520) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440925) (lf 7674737322161552801800) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 666609713080860684) (lf 1204357)) (node (lf 100617059377319) (lf 1135020368882270286) (lf 8560172059089269456956) (lf 100617059377319)) (node (lf 893009) (lf 9150368779262130241576) (lf 893009) (lf 893009)) (node (lf 1957999) (lf 891817738975625228) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3342685) (lf 1098955282677858316) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 837765192095219728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 8855256906177794457646) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 891803992060379174) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7748434236364146507923) (lf 105564055535632) (lf 103358119936036) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1135039055815114768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794715) (lf 7822284280641524072506) (lf 794715) (lf 794715)) (node (lf 8389615675) (lf 945864786217418822) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 1116985074618228776) (lf 7453367404769078444074) (lf 103914386186381)) (node (lf 1728707) (lf 6715371533333206204444) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1135043453861691464) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 936823494652755976) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 909804095509135372) (lf 4630585349)) (node (lf 57727649128487) (lf 1135026965952036954) (lf 8560181070686570725444) (lf 57727649128487)) (node (lf 131405532717255) (lf 864783492264230952) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 81370236092436) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246859) (lf 3309929) (lf 882786895388868628) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 963870381587218448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852433429) (lf 8855301942174068244526) (lf 7852433429) (lf 7852433429)) (node (lf 16712114389) (lf 105015977410608) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295474325) (lf 138549404860432) (lf 103361341259812) (lf 14295474325)) (node (lf 68723839311901) (lf 981877083783626776) (lf 68723839311901) (lf 68723839311901)) (node (lf 696349) (lf 954868679756546112) (lf 696349) (lf 696349)) (node (lf 8389615725) (lf 945870276460675135) (lf 8389615725) (lf 8389615725))) (node (node (lf 516111) (lf 878304194132918326) (lf 936852081955274800) (lf 516111)) (node (lf 98531217821732469624815622) (lf 7600842270470639566876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 9150593986731289870426) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 9002776794681489833992) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 76973062094860) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 116553869885456) (lf 9003056050843736145988) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 7896134297435675148328) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074449) (lf 1044940126843371540) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927837190347636870) (lf 3277173) (lf 7748515297854340235284) (lf 927837190347636870)) (node (lf 2007229) (lf 981890277923356688) (lf 2007229) (lf 2007229)) (node (lf 16577650899) (lf 8855392014166615818286) (lf 16577650899) (lf 16577650899)) (node (lf 16712130775) (lf 882810542271004722) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 119859854393368) (lf 111057922768932) (lf 10330320810210796666888)) (node (lf 12953559197) (lf 1080963973643681816) (lf 12953559197) (lf 12953559197)) (node (lf 15101206689) (lf 9150548936441364922432) (lf 15101206689) (lf 15101206689)) (node (lf 140754468946108) (lf 5460866824533992112136) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 2214830097) (lf 105564055601216) (lf 111057922768944) (lf 2214830097)) (node (lf 57729796874309) (lf 7600923335263932383260) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 105012487553032) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522833) (lf 7674692286165279014920) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 891789699281633292) (lf 40133852274697)) (node (lf 1433647) (lf 1116978477548142608) (lf 8560235117180634153034) (lf 1433647)) (node (lf 16107839694) (lf 8265123222106065813544) (lf 16107839694) (lf 16107839694)) (node (lf 16577896691) (lf 111057050353700) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 3359103) (lf 945837292856688660) (lf 1543675923)) (node (lf 1499305) (lf 1117005965339246608) (lf 1499305) (lf 1499305)) (node (lf 6107586635) (lf 7822284278442500816950) (lf 6107586635) (lf 6107586635)) (node (lf 136905775554793) (lf 909834883244310596) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 1008895937198424092) (lf 7305757421183091310630) (lf 14698111123)) (node (lf 70922862567473) (lf 119852807815192) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892515) (lf 1008922871206674504) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 6936642379230459625480) (lf 2105535) (lf 2105535))) (node (node (lf 417827) (lf 117660831105096) (lf 9002893911361545863218) (lf 417827)) (node (lf 1053955576127045770) (lf 9150539909450900865052) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 1044909887320743944) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 9002902895471056437256) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 7231790286609372577804) (lf 1204359)) (node (lf 100617059360903) (lf 1008922877850550356) (lf 8560181066288524214332) (lf 100617059360903)) (node (lf 565261) (lf 8264961092519480180776) (lf 565261) (lf 565261)) (node (lf 7584210991) (lf 936853735249412108) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3473761) (lf 882786895388770324) (lf 10403029131)) (node (lf 35737416622097) (lf 954858784151683088) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 7822257252446690033710) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 105014501408806) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 46731190542357) (lf 113260637044752) (lf 114354578391076) (lf 46731190542357)) (node (lf 138001394393259) (lf 837755296490422296) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389353557) (lf 9298023806540972556346) (lf 8389353557) (lf 8389353557)) (node (lf 16980599019) (lf 108858899685446) (lf 16980599019) (lf 16980599019))) (node (node (lf 6936696433977169445004) (lf 878304193596047406) (lf 9002893906963499352106) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 7600815248872875294748) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 8855401038958056620110) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 747672308155727880) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 76973061996556) (lf 4630683653)) (node (lf 57727112224777) (lf 1135030264486920288) (lf 7748542345840383574084) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 8043645199630836695080) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 860285395295158292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973579) (lf 3260781) (lf 81371108605972) (lf 1140973579)) (node (lf 16308953267) (lf 1135007169977434128) (lf 16308953267) (lf 16308953267)) (node (lf 14295916693) (lf 981880382318772270) (lf 14295916693) (lf 14295916693)) (node (lf 16443547861) (lf 108858027065392) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910035) (lf 107213658325016) (lf 936856480001851428) (lf 1677910035)) (node (lf 1423205656265465884) (lf 1134999473395925016) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1826911) (lf 1080969471201968192) (lf 1826911) (lf 1826911)) (node (lf 70926889558077) (lf 1098992666073096272) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1319055) (lf 927848737836482614) (lf 891820483057057840) (lf 1319055)) (node (lf 127007486173319) (lf 8855220867485170778140) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911015) (lf 9298276029010826690656) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 909801896485978120) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 801717706734059532) (lf 13355786375)) (node (lf 15772016811) (lf 136347495104528) (lf 909835983628353606) (lf 15772016811)) (node (lf 5436416017) (lf 9150512894450206359592) (lf 5436416017) (lf 5436416017)) (node (lf 132507124957392) (lf 1098983322371915796) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 26939175837705) (lf 3342711) (lf 7674737328758622568468) (lf 26939175837705)) (node (lf 30239992635415) (lf 1135012667535654928) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 8855419035764380090414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 945860937054306354) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 136350381572120) (lf 114356457701412) (lf 3959660571)) (node (lf 2072765) (lf 1135009369000722456) (lf 2072765) (lf 2072765)) (node (lf 876647) (lf 8855446067257749012544) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 7231754255613330292744) (lf 1056879) (lf 1056879))) (node (node (lf 4362346521) (lf 954870336271843392) (lf 1098992666072973360) (lf 4362346521)) (node (lf 12101532530700077023300) (lf 8855301932278463594524) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751488355205353373736) (lf 860280996443275272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293461) (lf 7305793433487435923464) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605864921497911300) (lf 3195219) (lf 8560199054298754662412) (lf 79791760605864921497911300)) (node (lf 61026184060967) (lf 837761893560287248) (lf 9003056054142271029322) (lf 61026184060967)) (node (lf 1728595) (lf 8855446054063609479208) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 127556167467044) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 3506559) (lf 1098959680724369428) (lf 3422773267)) (node (lf 1581225) (lf 1080980466318344208) (lf 1581225) (lf 1581225)) (node (lf 67626072694811) (lf 9150449851752004452406) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956283625) (lf 936856481008582724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618171440365453450) (lf 1135014318951071772) (lf 882796793678037030) (lf 8043618171440365453450)) (node (lf 96718788228421268288176160) (lf 138546787188760) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990851) (lf 981902372551442504) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 7674512142180183867400) (lf 2023663) (lf 2023663))) (node (node (lf 1315073083908046852) (lf 131948912115747) (lf 9002920932959310135346) (lf 1315073083908046852)) (node (lf 663627) (lf 9150593952646429409308) (lf 663627) (lf 663627)) (node (lf 8255266891) (lf 1098953083654496264) (lf 8255266891) (lf 8255266891)) (node (lf 3178789) (lf 909801898767892488) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 9002947931467330224136) (lf 155653)) (node (lf 1368103) (lf 138551552344136) (lf 9002956961756329164850) (lf 1368103)) (node (lf 5033730061) (lf 7084333443002902364200) (lf 5033730061) (lf 5033730061)) (node (lf 16846250187) (lf 860280996711710732) (lf 16846250187) (lf 16846250187))) (node (node (lf 92368171745412) (lf 3359063) (lf 936825695555420172) (lf 92368171745412)) (node (lf 91277957943850287122137102) (lf 963862685005709328) (lf 1044949470007853136) (lf 91277957943850287122137102)) (node (lf 102158438002440724053245970) (lf 9298275998224501112872) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 134148203995172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 89620666875920) (lf 1044926379994693668) (lf 12013707411)) (node (lf 1531963) (lf 1008926169741606928) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 1116992771199664182) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018089) (lf 107764958199876) (lf 17249018089) (lf 17249018089))) (node (node (lf 4093878299) (lf 927848736896958504) (lf 945847188461338662) (lf 4093878299)) (node (lf 565315) (lf 1008926169741606936) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1117012562409111624) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 747672307484622856) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3326259) (lf 8559955859918876213260) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1008923977362178134) (lf 8560226102284798001212) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 7822257249148155150376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 1044912086343999500) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3195235) (lf 1044916484390027284) (lf 11476885643)) (node (lf 62125695639569) (lf 1116988373152940048) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852433491) (lf 9297996778346138517550) (lf 7852433491) (lf 7852433491)) (node (lf 16980549875) (lf 882810541734133802) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046450943836164) (lf 119859854393360) (lf 891810587452260388) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 1134992876326060056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794709) (lf 9298113878533520130106) (lf 794709) (lf 794709)) (node (lf 16846250203) (lf 945866985240674378) (lf 16846250203) (lf 16846250203))) (node (node (lf 846764701413179532) (lf 963877534318641198) (lf 1098971775352274986) (lf 846764701413179532)) (node (lf 1026937276495052932) (lf 8855193845887406506012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 9150593983432754987092) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 8560036922513145774088) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 9002776796880513089548) (lf 10000375941)) (node (lf 128104447402121) (lf 92361661284368) (lf 8560226106682844512324) (lf 128104447402121)) (node (lf 5436465225) (lf 927833887450136616) (lf 5436465225) (lf 5436465225)) (node (lf 62129722499121) (lf 891817739512496148) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301723143) (lf 3441009) (lf 7453331363877431509012) (lf 5301723143)) (node (lf 1548467) (lf 1080966172666970128) (lf 1548467) (lf 1548467)) (node (lf 134704470204565) (lf 7822347324439237607470) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 127556167467056) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 10939334680) (lf 936857579513495588) (lf 12282159251)) (node (lf 12685107357) (lf 963865983540641816) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 9150512907644345892928) (lf 1843423) (lf 1843423)) (node (lf 8389500989) (lf 1098993770618060882) (lf 8389500989) (lf 8389500989))) (node (node (lf 1826971) (lf 107214866546746) (lf 107759387836464) (lf 1826971)) (node (lf 8486466157489704943750) (lf 7084387479601361141788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 107764958093380) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 7231925392399170682888) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 7674728317161321299980) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 837755296490422288) (lf 8560235114981610897478) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 9150539916047970631720) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 97862910623780) (lf 7986913395) (lf 7986913395))) (node (node (lf 82208726765350394861289480) (lf 3473785) (lf 8560199058696801173524) (lf 82208726765350394861289480)) (node (lf 12282388647) (lf 123151745351696) (lf 12282388647) (lf 12282388647)) (node (lf 136354475983060) (lf 9150666020136072118318) (lf 136354475983060) (lf 136354475983060)) (node (lf 70926621122665) (lf 945860937725395004) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 878304192388087836) (lf 1099005860212703268) (lf 6107389979)) (node (lf 516151) (lf 981890277923356696) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 9298276011418640646208) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 8559919828922833928200) (lf 974959) (lf 974959))) (node (node (lf 12953329821) (lf 1080971125838446656) (lf 134148204101680) (lf 12953329821)) (node (lf 7181393995) (lf 1008892084880998428) (lf 7181393995) (lf 7181393995)) (node (lf 136905372803241) (lf 882810539452432392) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522841) (lf 882780301003620360) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 1044909887589253128) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1008919579315667022) (lf 7305793462074738245692) (lf 88858040197222780681601030)) (node (lf 663621) (lf 7895990182247599030312) (lf 663621) (lf 663621)) (node (lf 8389533805) (lf 882810539720867852) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 3539287) (lf 9002956940865608237068) (lf 2885787659)) (node (lf 1071961176664260774) (lf 1116985074618007568) (lf 9003056058540317540434) (lf 1071961176664260774)) (node (lf 133605092925651) (lf 7822239238048180518958) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 882810541465698342) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 107214061027344) (lf 936842186350477348) (lf 12013756563)) (node (lf 67623924949035) (lf 1117015860944044048) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967331803290) (lf 9298167919530025418806) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389615731) (lf 1098986069003329604) (lf 8389615731) (lf 8389615731))) (node (node (lf 4093878293) (lf 1008913530189774888) (lf 936842186350526506) (lf 4093878293)) (node (lf 1614019) (lf 1135039055815114776) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1135030259721961544) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 882780298319003656) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3522871) (lf 76969035464716) (lf 872488965)) (node (lf 22542605918217) (lf 1008926176385433690) (lf 1098981670956924988) (lf 22542605918217)) (node (lf 114912858300559) (lf 8855274917277769089064) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 1098983321835044876) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946263563) (lf 3342691) (lf 9002758786880050085908) (lf 1946263563)) (node (lf 11216124835161333628944) (lf 100060390408208) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327135158293) (lf 7896071250339426730030) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980582645) (lf 105014769844266) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295408787) (lf 136350381572112) (lf 909830483788398628) (lf 14295408787)) (node (lf 35738222026781) (lf 92363808899096) (lf 35738222026781) (lf 35738222026781)) (node (lf 794653) (lf 9298239979323086733370) (lf 794653) (lf 794653)) (node (lf 2072701) (lf 122609103372362) (lf 2072701) (lf 2072701))) (node (node (lf 221199) (lf 1116988376039227438) (lf 1098976173398310960) (lf 221199)) (node (lf 98531217821735768226848834) (lf 6862972507520915324956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 8265123247394833252438) (lf 7986798631) (lf 7986798631)) (node (lf 9482761497348356702400) (lf 7305676339897124077576) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 909804095509233676) (lf 1006706695)) (node (lf 58827831894059) (lf 105557411430416) (lf 945863681135755332) (lf 58827831894059)) (node (lf 53331750412361) (lf 1080956277062434856) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225898279995991998988336) (lf 936830092729516052) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745222791) (lf 3539313) (lf 7305793440084505690132) (lf 11745222791)) (node (lf 16443220147) (lf 927847081589604368) (lf 16443220147) (lf 16443220147)) (node (lf 12618104422856248672278) (lf 9298086850338686091310) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 134153237332016) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 116561319460888) (lf 936859778536783908) (lf 963870385950048390)) (node (lf 1581245) (lf 1135002771930857496) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 9150539929242110165056) (lf 1843297) (lf 1843297)) (node (lf 140754468946164) (lf 1099005860212703327) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 8191210140627507527822) (lf 1008913531397734458) (lf 108858899480624) (lf 8191210140627507527822)) (node (lf 57729796874311) (lf 8855274910680699322396) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 666607515869544456) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440913) (lf 9002812823478508863496) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666164743) (lf 3359055) (lf 7453376395475658784780) (lf 22541666164743)) (node (lf 1392780) (lf 954848888546885648) (lf 1098987168515063878) (lf 1392780)) (node (lf 132506252353743) (lf 8855401018067335692328) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986896947) (lf 108864469516324) (lf 7986896947) (lf 7986896947))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 8560226080294565445652) (lf 82209907429036952849072136)) (node (lf 100617327796375) (lf 963883575726948368) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644833494) (lf 837769591081353270) (lf 16644833494) (lf 16644833494)) (node (lf 1693419988264583272) (lf 891820491177246788) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12550643867) (lf 954870333855924252) (lf 1044926379994775590) (lf 12550643867)) (node (lf 1564855) (lf 1135012667535654936) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1117005965339246664) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 6124985639985762959368) (lf 2105591) (lf 2105591))) (node (node (lf 303139) (lf 1135014321366990912) (lf 7748515314347014651954) (lf 303139)) (node (lf 129207314768011) (lf 8855364982673246896156) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117020816129425576) (lf 945860934235734024) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490077) (lf 7748524298456525225992) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 666609713886167052) (lf 1335429)) (node (lf 96218610196615) (lf 963886881576763476) (lf 882808888305942588) (lf 96218610196615)) (node (lf 663565) (lf 9297942731852075089960) (lf 663565) (lf 663565)) (node (lf 7584211051) (lf 891789698409218060) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033385995) (lf 3318163) (lf 747678904554389524) (lf 5033385995)) (node (lf 35737416622121) (lf 864786790262095888) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410953375891) (lf 9150404811357684154414) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681428) (lf 945860936248999974) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1220629) (lf 107215269134352) (lf 107756703318052) (lf 1220629)) (node (lf 103916399648939) (lf 1135043453861691408) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402715) (lf 8265006138411358617658) (lf 8389402715) (lf 8389402715)) (node (lf 8255266875) (lf 945864779774967878) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521223348365) (lf 1116999921246863400) (lf 7674728333653995716650) (lf 88521223348365)) (node (lf 1613893) (lf 6862945485923151052828) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8855392031758801862734) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 1044909887320260616) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 936825693676011532) (lf 1409392645)) (node (lf 57727112241161) (lf 1080987068958376032) (lf 891820485607211076) (lf 57727112241161)) (node (lf 113813078204559) (lf 7600923341861002149928) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 860278798225293332) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246853) (lf 3342697) (lf 936830091722620948) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 1008906378532012048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 9150449847353957941294) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 107764957872176) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408773) (lf 138546787147792) (lf 1098981670956531748) (lf 14295408773)) (node (lf 1423172670715281436) (lf 1008898681950502936) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8389304349) (lf 963875879145504832) (lf 8389304349) (lf 8389304349)) (node (lf 68727732019261) (lf 945870277333106768) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614215221262) (lf 878307492667850806) (lf 1044938474622779440) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 7822203199355556839452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 9298167939321234718810) (lf 15638257863) (lf 15638257863)) (node (lf 3260675) (lf 846751500763267080) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 1098955282677366796) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 119852807421968) (lf 1098986069003436100) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 8043708250025619996712) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 1044916484390510612) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 26939175854093) (lf 3309941) (lf 8560172037099036901396) (lf 26939175854093)) (node (lf 2007189) (lf 1008911876090232848) (lf 2007189) (lf 2007189)) (node (lf 14430134423) (lf 9150539919346505515054) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 882803389875388466) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261025489527685140) (lf 123156241842200) (lf 1098989367538040868) (lf 1261025489527685140)) (node (lf 16980123837) (lf 864793387331960856) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564843680) (lf 9298122889031309770816) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 139105000128700) (lf 630578717038575624) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 4362346525) (lf 107215269199936) (lf 945870276460675120) (lf 4362346525)) (node (lf 44535120437257) (lf 7822284264148849655836) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 74773166325768) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178773) (lf 8560136001704948105224) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3539279) (lf 9002902897670079692812) (lf 40134926016521)) (node (lf 26941189349415) (lf 1134992876326060048) (lf 945866979670638666) (lf 26941189349415)) (node (lf 131956429430990) (lf 8855419032465845207080) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846332147) (lf 114355585286180) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 3383707) (lf 9002956945263654748180) (lf 1812111379)) (node (lf 2039991) (lf 1135020364117164048) (lf 2039991) (lf 2039991)) (node (lf 8255135819) (lf 7896071254737473241142) (lf 8255135819) (lf 8255135819)) (node (lf 16712130805) (lf 1004413780731969604) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 8560136018197622521894) (lf 12550627467)) (node (lf 11806208975238779502624) (lf 123151745351704) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990891) (lf 1080980466318344264) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 7231790284410349322248) (lf 2056439) (lf 2056439))) (node (node (lf 1368227) (lf 119859854393416) (lf 891810590002561074) (lf 1368227)) (node (lf 1053962173196812426) (lf 9298113862040845713436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 105012488142856) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 7674755336560062316552) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 7305577262904345001996) (lf 1335431)) (node (lf 127005875364007) (lf 1080980471888609364) (lf 7748542341442337062972) (lf 127005875364007)) (node (lf 7315431437) (lf 9150404808059149271080) (lf 7315431437) (lf 7315431437)) (node (lf 7449960527) (lf 936825694683004940) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 3490145) (lf 891794094777729044) (lf 11476770955)) (node (lf 62126769446959) (lf 963865983540641808) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206032956583854226) (lf 7896044228741662457902) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 91266713640998) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182728842672787832836) (lf 113262784528400) (lf 115454224236580) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 864776894657298456) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107602973) (lf 1008908577555415098) (lf 6107602973) (lf 6107602973)) (node (lf 16980599003) (lf 1098987173548294214) (lf 16980599003) (lf 16980599003))) (node (node (lf 720662262378037388) (lf 878307492130979886) (lf 8560181056392919564330) (lf 720662262378037388)) (node (lf 125358554259650) (lf 7822176177757792567324) (lf 125358554259650) (lf 125358554259650)) (node (lf 134155989721284) (lf 9150666037728258162766) (lf 134155989721284) (lf 134155989721284)) (node (lf 17249050865) (lf 6936723444023752441864) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 1098955282677268492) (lf 4630814725)) (node (lf 57727649128457) (lf 1117024662070427760) (lf 8560199085085080240196) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 8265006128515753967656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 801722103908155412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3154255887) (lf 3309933) (lf 1098959680723877908) (lf 3154255887)) (node (lf 12550824083) (lf 864793387331960848) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1008901980485648430) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 111063492804656) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691192343) (lf 107214061027352) (lf 945863679390810148) (lf 3691192343)) (node (lf 12953559227) (lf 819750793317302296) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 1116998268757803072) (lf 794719) (lf 794719)) (node (lf 70926889492541) (lf 1044950575089516626) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1564833) (lf 954870335600754742) (lf 909834881834975280) (lf 1564833)) (node (lf 1035945575865442498) (lf 9150368772665060474908) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 9298276037806919712880) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 936823494652854280) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 9002812825677532119052) (lf 11208351879)) (node (lf 12550758539) (lf 138546786795536) (lf 7748569368537659473990) (lf 12550758539)) (node (lf 7584096337) (lf 9298086847040151207976) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541456) (lf 105014500835364) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 44531361882121) (lf 3375481) (lf 8560181044298291658772) (lf 44531361882121)) (node (lf 65424633258023) (lf 113254932742160) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101255893) (lf 9150566940944269787182) (lf 15101255893) (lf 15101255893)) (node (lf 16577650871) (lf 1044940128856637490) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 136352529055768) (lf 1098992666072973348) (lf 6107144219)) (node (lf 16980091037) (lf 105557948629016) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 9150593972437638709312) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 7305541231908302716936) (lf 1056863) (lf 1056863))) (node (node (lf 6509830169) (lf 963877535526600768) (lf 115455969345584) (lf 6509830169)) (node (lf 12101532530700077023240) (lf 9150449837458353291292) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136905372803303) (lf 105012487651336) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 7453367386077380771848) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869319544422404) (lf 3227987) (lf 909804097791148044) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 864783491727163408) (lf 1098989367538319434) (lf 25841409253391)) (node (lf 50033618231379) (lf 9150593959243499175976) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 127550328922148) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 3539327) (lf 91262686642212) (lf 5570256915)) (node (lf 2040001) (lf 1117009263874179088) (lf 2040001) (lf 2040001)) (node (lf 67626072629275) (lf 9298023804341949300790) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249018101) (lf 945863686705791044) (lf 17249018101) (lf 17249018101))) (node (node (lf 1286173) (lf 878297596123529256) (lf 7674737338654227218470) (lf 1286173)) (node (lf 11806492703664705503264) (lf 1080977167783411736) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990819) (lf 1080981565829988424) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 7748299118475156291592) (lf 2023615) (lf 2023615))) (node (node (lf 1315106069458231330) (lf 131948912115779) (lf 7748569357542543196210) (lf 1315106069458231330)) (node (lf 7315529803) (lf 9298167905236374257692) (lf 7315529803) (lf 7315529803)) (node (lf 8255266859) (lf 860268902083624972) (lf 8255266859) (lf 8255266859)) (node (lf 3195173) (lf 9002920909869565952008) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 8560235080896750436360) (lf 90119)) (node (lf 30239724216359) (lf 954876383787122766) (lf 1044932977333436466) (lf 30239724216359)) (node (lf 893003) (lf 783718698971414568) (lf 893003) (lf 893003)) (node (lf 16846250155) (lf 76970042195980) (lf 16846250155) (lf 16846250155))) (node (node (lf 11275411590) (lf 3424599) (lf 9002947933666353479692) (lf 11275411590)) (node (lf 96218744414351) (lf 981877083783626768) (lf 9003056057440805912656) (lf 96218744414351)) (node (lf 102158438020455122562727954) (lf 6863008546213539004462) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 105014500917286) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 107212852920336) (lf 91266713174052) (lf 14161191059)) (node (lf 33539064487979) (lf 1117012562409111568) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126021967331868874) (lf 1135007169977581622) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105593) (lf 107759388057668) (lf 2105593) (lf 2105593))) (node (node (lf 33537319477269) (lf 954870334661230632) (lf 1044926380263669798) (lf 33537319477269)) (node (lf 581699) (lf 1080983764853276696) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1135026961187029064) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 74770012209160) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3359031) (lf 666609717912698892) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 9002947960054632546364) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 7896044225443127574568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 105012756578316) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3228003) (lf 81371108507668) (lf 13624369291)) (node (lf 62126769446929) (lf 1135002771930857488) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933397) (lf 864786790799114286) (lf 5704933397) (lf 5704933397)) (node (lf 16443662549) (lf 882798991828877354) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046451145187332) (lf 123156241842192) (lf 1044932977064558628) (lf 10182981046451145187332)) (node (lf 9224227824150620029082) (lf 783718697226534936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402709) (lf 8265123232001670463546) (lf 8389402709) (lf 8389402709)) (node (lf 16846250171) (lf 945866978798223434) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 981891932828155950) (lf 882803388063301680) (lf 270351)) (node (lf 1630279) (lf 9150341751067296202780) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 9150666041026793046100) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 747672312182259720) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 801717702841729036) (lf 13221601413)) (node (lf 15637749897) (lf 95660598820880) (lf 936856481880997956) (lf 15637749897)) (node (lf 6510223439) (lf 954855485617012776) (lf 6510223439) (lf 6510223439)) (node (lf 62129454063665) (lf 891794096455729172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 3457393) (lf 7674692292762348781588) (lf 5301985295)) (node (lf 1466517) (lf 1116994970222805008) (lf 1466517) (lf 1466517)) (node (lf 1098995421161226388) (lf 8265069182209072152622) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 127550328922160) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 13086818328) (lf 1044943972181000228) (lf 14429642899)) (node (lf 16980091067) (lf 1008901980485435416) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 9298086860234290741312) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 127556167499880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 927848738104918074) (lf 1098986069003108400) (lf 1237135)) (node (lf 44535120453701) (lf 837755297430192156) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642343) (lf 134153237332063) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 7748434226463977652232) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3539273) (lf 8560172032700990390284) (lf 7305658333200028598407)) (node (lf 12684976269) (lf 864776894657298448) (lf 945864780647383110) (lf 12684976269)) (node (lf 62127843385361) (lf 9298113868637915480104) (lf 62127843385361) (lf 62127843385361)) (node (lf 8255348851) (lf 105015977410596) (lf 8255348851) (lf 8255348851))) (node (node (lf 82209907356971112272592904) (lf 3506553) (lf 909808495837659156) (lf 82209907356971112272592904)) (node (lf 16577388723) (lf 131948912115728) (lf 16577388723) (lf 16577388723)) (node (lf 15034138836) (lf 9298239972726016966702) (lf 15034138836) (lf 15034138836)) (node (lf 13872528070710259515496) (lf 1044940129527726140) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85232590957988797898440714) (lf 878307490923020316) (lf 134148204101668) (lf 85232590957988797898440714)) (node (lf 516143) (lf 1008911876090232856) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 981897974504865864) (lf 1990885) (lf 1990885)) (node (lf 974943) (lf 630578721870413832) (lf 974943) (lf 974943))) (node (node (lf 15100813469) (lf 1116998271643877440) (lf 846774593728774194) (lf 15100813469)) (node (lf 6107521035) (lf 1080949679992668188) (lf 6107521035) (lf 6107521035)) (node (lf 1117024664621465828) (lf 882780300131205128) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277083) (lf 9002893888271801679880) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 9003056017858387312648) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1080977173353726030) (lf 7453367414664683094076) (lf 88859811084653856798556166)) (node (lf 7315529797) (lf 8264925063722461151272) (lf 7315529797) (lf 7315529797)) (node (lf 8389501029) (lf 882782499154460684) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033271307) (lf 3178845) (lf 1044912086612508684) (lf 5033271307)) (node (lf 1071961176664260750) (lf 1134999473395925008) (lf 1098993765584830546) (lf 1071961176664260750)) (node (lf 118211795902611) (lf 7896026214343152943150) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306045013) (lf 882796792805621798) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161240211) (lf 107214597963792) (lf 93465736462372) (lf 14161240211)) (node (lf 67623924949019) (lf 1135030259721961488) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956382669815962) (lf 9298239977124063477814) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615723) (lf 909835989198389318) (lf 8389615723) (lf 8389615723))) (node (node (lf 85835946946058649289785356) (lf 1080971124227833896) (lf 9002812842170206535722) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1135043453861691416) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1117024657037197384) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 891787497707962376) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 882782497342259212) (lf 1409359877)) (node (lf 57727112241189) (lf 1080983770423492698) (lf 7453376426261984362564) (lf 57727112241189)) (node (lf 131405666967751) (lf 9150422822457658785832) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 1098955282677751820) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946296333) (lf 3178857) (lf 7231889370199221420052) (lf 1946296333)) (node (lf 1466419) (lf 927841584031383568) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 8043645202929371578414) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205973) (lf 1098983323848310826) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537312389) (lf 136352529055760) (lf 936852081955274788) (lf 10537312389)) (node (lf 68723839311931) (lf 927833887449874456) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389402653) (lf 9298276008120105762874) (lf 8389402653) (lf 8389402653)) (node (lf 68727732084845) (lf 1098989372571549770) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 188431) (lf 1116999921649516590) (lf 882808885621522480) (lf 188431)) (node (lf 98530627489893313900199942) (lf 7084333436405832597532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 8855419057754612645974) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 8560054936911655288840) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 936825693676109836) (lf 2617319431)) (node (lf 10994520702000933650442) (lf 4832034832) (lf 9002956971651933814852) (lf 10994520702000933650442)) (node (lf 62127843434569) (lf 1116985074618269736) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991730552880) (lf 945860935041040404) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706439) (lf 3178869) (lf 7453367392674450538516) (lf 13892706439)) (node (lf 16443138197) (lf 954868679756480528) (lf 16443138197) (lf 16443138197)) (node (lf 12618104422856248573974) (lf 7896161322331974303790) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113038991888536552793096246) (lf 134148203995184) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13745439023113) (lf 117658683621400) (lf 945866977925742628) (lf 13745439023113)) (node (lf 12953559197) (lf 864791188308672536) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450596896) (lf 9298113881832055013440) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609606975676) (lf 134153237332076) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1318945) (lf 1080971125435793466) (lf 1098987168514752560) (lf 1318945)) (node (lf 44535120453641) (lf 9150422815860589019164) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 860268901815189512) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457297) (lf 7231970428395444469768) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3440975) (lf 7674737324360576057356) (lf 13745036271621)) (node (lf 12617859212) (lf 1008892084880637968) (lf 936859780415881290) (lf 12617859212)) (node (lf 131956429430990) (lf 9150548923247225389096) (lf 131956429430990) (lf 131956429430990)) (node (lf 8255332403) (lf 108858027065380) (lf 8255332403) (lf 8255332403))) (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 936830093601931284) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 1008919572671741968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644833492) (lf 8855274924974350483510) (lf 16644833492) (lf 16644833492)) (node (lf 1693423836756623464) (lf 891820484734795844) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14698127515) (lf 963877533110681628) (lf 9002812839971183280166) (lf 14698127515)) (node (lf 1564847) (lf 113254932742168) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 1135020364117164104) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 6272559592575707807752) (lf 2105583) (lf 2105583))) (node (node (lf 319523) (lf 113262784528456) (lf 8560172053591711318066) (lf 319523)) (node (lf 1053962173398212802) (lf 8043735265026314502172) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465768) (lf 945830694914506760) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359007) (lf 8560181037701221892104) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 6567707499954620760076) (lf 1597573)) (node (lf 127005338443943) (lf 981901280086278228) (lf 9002893916859104002108) (lf 127005338443943)) (node (lf 7315529741) (lf 7084369471799921393704) (lf 7315529741) (lf 7315529741)) (node (lf 7584211047) (lf 909832137485139980) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3375457) (lf 81367081975828) (lf 5033517067)) (node (lf 26941189333009) (lf 95662343831568) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056162730178) (lf 9297978763947629002798) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 1044940128051331110) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46730922074131) (lf 10939334672) (lf 108856349163556) (lf 46730922074131)) (node (lf 103916399648923) (lf 756690501989793816) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305309) (lf 8855301948771138011194) (lf 6510305309) (lf 6510305309)) (node (lf 8255135803) (lf 1044943972181205062) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638221) (lf 1135014319756378152) (lf 8560172049193664806954) (lf 103914654638221)) (node (lf 5704851525) (lf 7084306414808068325404) (lf 5704851525) (lf 5704851525)) (node (lf 16443580645) (lf 8043744299713359953998) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 74774038741000) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3178813) (lf 945832893064970252) (lf 2483134469)) (node (lf 26940786647049) (lf 1117015865977405536) (lf 9002902928456405270596) (lf 26940786647049)) (node (lf 131405532717199) (lf 7822284270745919422504) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 860280997248581652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771370446980) (lf 3178861) (lf 945837291111579668) (lf 85771370446980)) (node (lf 12550856883) (lf 1080963973643681808) (lf 12550856883) (lf 12550856883)) (node (lf 14295916741) (lf 9298023799943902789678) (lf 14295916741) (lf 14295916741)) (node (lf 16980549861) (lf 107758515421232) (lf 16980549861) (lf 16980549861))) (node (node (lf 954848892909928580) (lf 138551552344080) (lf 891820483057057828) (lf 954848892909928580)) (node (lf 1423205656265465914) (lf 1080956277062172696) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1024029) (lf 981890277923422272) (lf 1024029) (lf 1024029)) (node (lf 70926889558125) (lf 114356457824336) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319067) (lf 107214598111286) (lf 103361341259824) (lf 1319067)) (node (lf 127008023109831) (lf 7895990175650529263644) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 9150666044325327929434) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 882780298319101960) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 7231925394598193938444) (lf 10134560903)) (node (lf 12550791339) (lf 123151744958480) (lf 7674755370644922777670) (lf 12550791339)) (node (lf 6510223433) (lf 8265069178910537269288) (lf 6510223433) (lf 6510223433)) (node (lf 1153054011731804368) (lf 105013293449236) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 26939175854089) (lf 3342709) (lf 882786898073387028) (lf 26939175854089)) (node (lf 134153036513428) (lf 1080969471201902608) (lf 134153036513428) (lf 134153036513428)) (node (lf 16577650887) (lf 9298113871936450363438) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 891817741525762098) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261025489527685128) (lf 123158389325848) (lf 945870276460675108) (lf 1261025489527685128)) (node (lf 139101174472861) (lf 1080966172666970136) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 8265123235300205346880) (lf 843877) (lf 843877)) (node (lf 140754468896956) (lf 6124949611188743929864) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 6509830173) (lf 927848738507571264) (lf 1044949469739221040) (lf 6509830173)) (node (lf 57729259970569) (lf 8043645193033766928412) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 860278797419986952) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195157) (lf 846751503984590856) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926082057) (lf 3244369) (lf 7674755338759085572108) (lf 40134926082057)) (node (lf 61026184060971) (lf 783718697226534928) (lf 9002956974950468698186) (lf 61026184060971)) (node (lf 131956429430990) (lf 9150566937645734903848) (lf 131956429430990) (lf 131956429430990)) (node (lf 16443662547) (lf 115461539381284) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 3408255) (lf 1044916484659019796) (lf 3422724115)) (node (lf 12953510057) (lf 963886874261880848) (lf 12953510057) (lf 12953510057)) (node (lf 6107521051) (lf 8043645207327418089526) (lf 6107521051) (lf 6107521051)) (node (lf 16712130793) (lf 936856480001851455) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111115) (lf 1080971123422527516) (lf 9002857875967457067046) (lf 14698111115)) (node (lf 11806492703664705601584) (lf 131948912115736) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925315) (lf 1117009263874179144) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 7305577260705321746440) (lf 2056431) (lf 2056431))) (node (node (lf 1400995) (lf 123156241842248) (lf 9002902918560800620594) (lf 1400995)) (node (lf 8634058124478159274122) (lf 8265123215508996046876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 74774039224328) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 7748542312855034740744) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 7453151215494289850380) (lf 1597575)) (node (lf 6715398561535624495238) (lf 1117009268907638868) (lf 909830486070214716) (lf 6715398561535624495238)) (node (lf 892941) (lf 9297978760649094119464) (lf 892941) (lf 892941)) (node (lf 7449927727) (lf 945860934504169484) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 3514795) (lf 909808493555646484) (lf 13624254603)) (node (lf 62125695688721) (lf 981880382318559248) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 8264979110216524578862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 1098983323579875366) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980732527781374738436) (lf 116561319460880) (lf 127550328537124) (lf 83418980732527781374738436)) (node (lf 138001260109995) (lf 85766739034136) (lf 138001260109995) (lf 138001260109995)) (node (lf 1024091) (lf 1080966172667084858) (lf 1024091) (lf 1024091)) (node (lf 16980598971) (lf 1098987168514957382) (lf 16980598971) (lf 16980598971))) (node (node (lf 846764701413228692) (lf 95668450951214) (lf 891806191956049962) (lf 846764701413228692)) (node (lf 116561454579844) (lf 7895963154052764991516) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 8855419056655101018196) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 7231871349203642138632) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 747674507178983436) (lf 9463472261)) (node (lf 10920940892388331929608) (lf 1135039060579942512) (lf 909834884116725828) (lf 10920940892388331929608)) (node (lf 8781650092566125265038) (lf 8855301938875533361192) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186217) (lf 860290892853379092) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 3211631) (lf 9002812830075578630164) (lf 5301739535)) (node (lf 16308986035) (lf 102259413696528) (lf 16308986035) (lf 16308986035)) (node (lf 16443416773) (lf 1080959575597318190) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 114354578513968) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 107214866432024) (lf 1044942872669356068) (lf 5838675991)) (node (lf 12953559227) (lf 864786790262095896) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 1135012667535720512) (lf 778331) (lf 778331)) (node (lf 8389566573) (lf 1044950569250971730) (lf 8389566573) (lf 8389566573))) (node (node (lf 1269911) (lf 981891933365026870) (lf 936856480001851440) (lf 1269911)) (node (lf 963883583311200390) (lf 9297942725255005323292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 105012756471820) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 1044909887320358920) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 8560136003903971360780) (lf 13355835527)) (node (lf 15772115115) (lf 756690501989793808) (lf 8560226107782356140102) (lf 15772115115)) (node (lf 6510223377) (lf 8043735271623384268840) (lf 6510223377) (lf 6510223377)) (node (lf 1153054011731804368) (lf 105014769303588) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 26940249612301) (lf 3408249) (lf 891794097328144404) (lf 26940249612301)) (node (lf 65424633258007) (lf 116553870278672) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711868629) (lf 8855446057362144362542) (lf 16711868629) (lf 16711868629)) (node (lf 9150697582724241866934) (lf 105015306715186) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 138551552344088) (lf 115455969345572) (lf 3959644179)) (node (lf 1564735) (lf 927847081589604376) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 9298167925027583557696) (lf 942187) (lf 942187)) (node (lf 1056831) (lf 7453115184498247565320) (lf 1056831) (lf 1056831))) (node (node (lf 4362346513) (lf 981891934036115520) (lf 1098993765584617520) (lf 4362346513)) (node (lf 12101532530700077006856) (lf 9298023790048298139676) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132506789404841) (lf 860285394489851912) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375385) (lf 7674728314962298044424) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92368171745412) (lf 3277139) (lf 9002920912068589207564) (lf 92368171745412)) (node (lf 61026049810471) (lf 92363808899088) (lf 8560235120479169036368) (lf 61026049810471)) (node (lf 63228026216531) (lf 9298167911833444024360) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 12818677796) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 136352529055779) (lf 846767993437601828) (lf 5570453523)) (node (lf 2039977) (lf 1135023662652096528) (lf 2039977) (lf 2039977)) (node (lf 138003407855819) (lf 963870381587365942) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114409) (lf 945863680263340100) (lf 16712114409) (lf 16712114409))) (node (node (lf 15944730714125) (lf 878301994170105896) (lf 7674755353052736733222) (lf 15944730714125)) (node (lf 12953559201) (lf 1117005965339246616) (lf 12953559201) (lf 12953559201)) (node (lf 8929278100447367282850) (lf 1135024762163740744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 8559955857719852957704) (lf 1958111) (lf 1958111))) (node (node (lf 10773348921001831055364) (lf 131954482479176) (lf 936846586276347954) (lf 10773348921001831055364)) (node (lf 5436432397) (lf 9150666010240467468316) (lf 5436432397) (lf 5436432397)) (node (lf 7181262891) (lf 666609717040283660) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 7748569334452799012872) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 945830695786921992) (lf 155655)) (node (lf 30239724199943) (lf 963883583041880142) (lf 9003056040948131495986) (lf 30239724199943)) (node (lf 614413) (lf 7600842277067709333544) (lf 614413) (lf 614413)) (node (lf 15772246187) (lf 105012756086796) (lf 15772246187) (lf 15772246187))) (node (node (lf 11275411588) (lf 3473751) (lf 8560235083095773691916) (lf 11275411588)) (node (lf 131403384971431) (lf 1008898681950502928) (lf 1098992666073202768) (lf 131403384971431)) (node (lf 102158438020456222074355730) (lf 7084369475098456277038) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 860285396503117862) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 107213658325008) (lf 1098969576328445988) (lf 12013723795)) (node (lf 33539064487963) (lf 1135026961187029008) (lf 33539064487963) (lf 33539064487963)) (node (lf 999919527894007962) (lf 8855392018564662329398) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2040041) (lf 122608700719172) (lf 2040041) (lf 2040041))) (node (node (lf 33537050976269) (lf 963877533915988008) (lf 1098969576329019430) (lf 33537050976269)) (node (lf 614467) (lf 1117015860944044056) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1080987063388209224) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 801715503818375176) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 9002677717688710758412) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1117010368419266646) (lf 945859283089244220) (lf 1384489)) (node (lf 114912858300615) (lf 8043618178033072422952) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 76973062479884) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3260771) (lf 1098959680723779604) (lf 13624500363)) (node (lf 11216124835161333678120) (lf 837769590141796368) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327135158341) (lf 7600923345159537033262) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 909832139498405930) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 123158389325840) (lf 97863783039012) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 837761893560287256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510256157) (lf 9150566947541339553850) (lf 6510256157) (lf 6510256157)) (node (lf 16846119099) (lf 111063493083210) (lf 16846119099) (lf 16846119099))) (node (node (lf 778273) (lf 1008913530592428078) (lf 936846584397054000) (lf 778273)) (node (lf 47834058006599) (lf 9297915703657241051164) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 9298239993616737894484) (lf 7449927719) (lf 7449927719)) (node (lf 17248952513) (lf 9002758780282980319240) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 882782497342357516) (lf 13221666949)) (node (lf 127554691580040) (lf 100059182202896) (lf 9002947964452679057476) (lf 127554691580040)) (node (lf 7583965263) (lf 981877083783888936) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184976) (lf 909832138022010900) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222795) (lf 3482023) (lf 8560136008302017871892) (lf 11745222795)) (node (lf 2007219) (lf 1135009369000722448) (lf 2007219) (lf 2007219)) (node (lf 1761367) (lf 8855364992568851546158) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 12818677808) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642887) (lf 113260637044760) (lf 108858899480612) (lf 14429642887)) (node (lf 12685107357) (lf 1080959575597105176) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 8265096213702441074752) (lf 1827031) (lf 1827031)) (node (lf 139105067245757) (lf 127550597431391) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564823) (lf 954870335869190202) (lf 936857579513495600) (lf 1564823)) (node (lf 57729259987013) (lf 7822257242551085383708) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 860264503768612872) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 8560090965708674318344) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3162443) (lf 882782500026875916) (lf 1122313)) (node (lf 12617859212) (lf 85766739034128) (lf 1044943972449714246) (lf 12617859212)) (node (lf 62128917192721) (lf 8043744278822639026216) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 107764957872164) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429028706310520840) (lf 3539321) (lf 9002920916466635718676) (lf 82209907429028706310520840)) (node (lf 12282290327) (lf 136347495497744) (lf 12282290327) (lf 12282290327)) (node (lf 136354475983060) (lf 9298276001523035996206) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515496) (lf 105015977803836) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361555) (lf 107212853280796) (lf 882796790993518630) (lf 10537361555)) (node (lf 1581247) (lf 1080969471201902616) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1008919572671742024) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 9002641686692668473352) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15101075617) (lf 1116999922857476160) (lf 7453367409167124955186) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 1116978477548503068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063144) (lf 891817738707189768) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375389) (lf 7453376393276635529224) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 1098953083654602760) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1117005970372755534) (lf 7674728343549600366652) (lf 88859811120682653817520134)) (node (lf 5436383245) (lf 8855220874082240544808) (lf 5436383245) (lf 5436383245)) (node (lf 13429788193594314408036) (lf 1004410478438940684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885804043) (lf 3244381) (lf 9003056020057410568204) (lf 2885804043)) (node (lf 1071961176664227982) (lf 819750793317302288) (lf 1099005860212736104) (lf 1071961176664227982)) (node (lf 133605361361107) (lf 8264961095818015064110) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187077582389332) (lf 891817740720455718) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 107214866432016) (lf 97859890708516) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1117024657037197328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305365) (lf 864793387868880954) (lf 6510305365) (lf 6510305365)) (node (lf 8389615707) (lf 936857580520210502) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 1116985077504344104) (lf 7305793452179133595690) (lf 86322065875085)) (node (lf 1663171) (lf 6420223628153316507676) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1135039055815114824) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 909801896485879816) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 891789696731217932) (lf 2483101701)) (node (lf 26940786663433) (lf 1117012567442522202) (lf 7674737355146901635140) (lf 26940786663433)) (node (lf 114912858267791) (lf 9297996775047603634216) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 105013292859412) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 846758097833033748) (lf 9887580933094851559428)) (node (lf 11289668611578869858322) (lf 954863182198259728) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5704818709) (lf 8265006131814288850990) (lf 5704818709) (lf 5704818709)) (node (lf 16712114405) (lf 105015306240048) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670533) (lf 138546786885648) (lf 1044938474622779428) (lf 117108525670533)) (node (lf 68723570860061) (lf 954855485616750616) (lf 68723570860061) (lf 68723570860061)) (node (lf 1024085) (lf 927847081589669952) (lf 1024085) (lf 1024085)) (node (lf 68727732084797) (lf 1098989367538212938) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 778263) (lf 1135014320159031342) (lf 909830483788398640) (lf 778263)) (node (lf 98531217785703672605851654) (lf 783712101901647900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 8855446081551400173658) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 765686710691774472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 1044912086343614476) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 113254932348944) (lf 1044942872938086468) (lf 10994736881380318601250)) (node (lf 44535523123217) (lf 1134999473396187176) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279994892218925104) (lf 945837291984273428) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892968591) (lf 3195253) (lf 7674728321559367811092) (lf 13892968591)) (node (lf 1548437) (lf 963875879145439248) (lf 1548437) (lf 1548437)) (node (lf 14430134471) (lf 8265096203806836424750) (lf 14430134471) (lf 14430134471)) (node (lf 16712130791) (lf 860290894866645042) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 117660831105048) (lf 1044946171204288548) (lf 18143619751945)) (node (lf 16980123837) (lf 963870381587218456) (lf 16980123837) (lf 16980123837)) (node (lf 17248821457) (lf 8855401031261475225664) (lf 17248821457) (lf 17248821457)) (node (lf 1153060609606975676) (lf 134148204101727) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214830105) (lf 1116999922454822970) (lf 936859778536783920) (lf 2214830105)) (node (lf 57729259986953) (lf 864776895194464284) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 666607518017028104) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490065) (lf 7305757404690416893960) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 8560181039900245147660) (lf 22541666230281)) (node (lf 1540236) (lf 1080949679992307728) (lf 9002947967751213940810) (lf 1540236)) (node (lf 15034097870) (lf 9298122875837170237480) (lf 15034097870) (lf 15034097870)) (node (lf 7718199347) (lf 111063492804644) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 3416479) (lf 9002947938064399990804) (lf 1204243)) (node (lf 1581239) (lf 1080977167783411728) (lf 1581239) (lf 1581239)) (node (lf 1794139) (lf 864791188845625398) (lf 1794139) (lf 1794139)) (node (lf 1693423836756607080) (lf 909834889686761540) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 7231970444888118886438) (lf 12550627475)) (node (lf 1581121) (lf 116553870278680) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 963886874261880904) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 6567707497755597504520) (lf 2105567) (lf 2105567))) (node (node (lf 352291) (lf 116561319460936) (lf 882803390747803698) (lf 352291)) (node (lf 981897982089117834) (lf 8855392004271011168284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621449384) (lf 1044940126038065160) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408159) (lf 891787500258377736) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 6936642381429482881036) (lf 1138823)) (node (lf 100616656707719) (lf 1008922875703066708) (lf 7674737350748855124028) (lf 100616656707719)) (node (lf 892997) (lf 819747495990444072) (lf 892997) (lf 892997)) (node (lf 7584211023) (lf 1004413776973873164) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3440993) (lf 846758097832935444) (lf 9597722763)) (node (lf 62125695688745) (lf 927837185984806928) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 7084387489496965791790) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 1044926379995160614) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944596496389) (lf 13086818320) (lf 111055640854564) (lf 15944596496389)) (node (lf 103916399583387) (lf 783712100156669976) (lf 103916399583387) (lf 103916399583387)) (node (lf 745557) (lf 9150449853951027707962) (lf 745557) (lf 745557)) (node (lf 16980599027) (lf 108864469827654) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386137229) (lf 878301994572759086) (lf 882798992701292586) (lf 103914386137229)) (node (lf 97926681115941660810297348) (lf 756690504137375772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 8265105228598277226574) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 1098953083654012936) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 1044912086343516172) (lf 2483200005)) (node (lf 57727649128485) (lf 1135030262339436640) (lf 7674755369545411149892) (lf 57727649128485)) (node (lf 8781650092566125297862) (lf 7896071247040891846696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 105013292957716) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3244397) (lf 1044916484390125588) (lf 1171471)) (node (lf 12282388627) (lf 1116992771199516688) (lf 12282388627) (lf 12282388627)) (node (lf 16443416787) (lf 954858784151896110) (lf 16443416787) (lf 16443416787)) (node (lf 16980549845) (lf 108864469516336) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237015) (lf 107212852920344) (lf 909834881834975268) (lf 1237015)) (node (lf 1423205656064114716) (lf 1116985074618007576) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12839492374438240485404) (lf 1008911876090298432) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 8658067573) (lf 122609506025552) (lf 8658067573) (lf 8658067573))) (node (node (lf 1319063) (lf 927841589735833654) (lf 1098981670956531760) (lf 1319063)) (node (lf 118211393151111) (lf 8264925057125391384604) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 9298240000213807661152) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 891787497708060680) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 7674647252368028483596) (lf 11208302727)) (node (lf 11745452171) (lf 131948911722512) (lf 8560199086184591867974) (lf 11745452171)) (node (lf 7583965257) (lf 8855364989270316662824) (lf 7583965257) (lf 7583965257)) (node (lf 140753663541480) (lf 81371108990996) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44531361898505) (lf 3252619) (lf 9002893894868871446548) (lf 44531361898505)) (node (lf 1499191) (lf 1116998268757737488) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 9150548926545760272430) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 909832140035276850) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 131954482479128) (lf 1044949469739221028) (lf 1269787)) (node (lf 1548445) (lf 1116994970222805016) (lf 1548445) (lf 1548445)) (node (lf 942181) (lf 9298140903429819285568) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 630578717843881992) (lf 1056887) (lf 1056887))) (node (node (lf 2214797329) (lf 954868679756505152) (lf 114356457701424) (lf 2214797329)) (node (lf 57729796874249) (lf 8265006121918684200988) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 747672311309844488) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277077) (lf 9002857859474782650376) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79790579942186610048679940) (lf 3162451) (lf 7748542315054057996300) (lf 79790579942186610048679940)) (node (lf 26941189316623) (lf 819747494782369808) (lf 1044946171472969802) (lf 26941189316623)) (node (lf 16107962577) (lf 9298140890235679752232) (lf 16107962577) (lf 16107962577)) (node (lf 16443662515) (lf 115455096930340) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 3441023) (lf 9003056024455457079316) (lf 5570207763)) (node (lf 16711606441) (lf 1008922871206674448) (lf 16711606441) (lf 16711606441)) (node (lf 50033349713947) (lf 8855301946572114755638) (lf 50033349713947) (lf 50033349713947)) (node (lf 2040055) (lf 936856487451033668) (lf 2040055) (lf 2040055))) (node (node (lf 14698373275) (lf 1116999920441557020) (lf 7674728331454972461094) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 136347495497752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 1135023662652096584) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 7453151213295266594824) (lf 2056383) (lf 2056383))) (node (node (lf 1466531) (lf 123158389325896) (lf 909824988512075826) (lf 1466531)) (node (lf 5436432453) (lf 9298140883638609985564) (lf 5436432453) (lf 5436432453)) (node (lf 7315742763) (lf 1098983321566609416) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 8560199052099731406856) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 7674512144379207122956) (lf 1204363)) (node (lf 8486322024707362447522) (lf 1135023667417153620) (lf 9002920938456868274236) (lf 8486322024707362447522)) (node (lf 1695823) (lf 7084387486198430908456) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 945832893937762316) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3539297) (lf 936830091722522644) (lf 11476787339)) (node (lf 35737416572945) (lf 1008901980485435408) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 8855274920576303972398) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 105014769352746) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046451145187346) (lf 117658683621392) (lf 7248150564) (lf 10182981046451145187346)) (node (lf 138001260044443) (lf 1080949679992307736) (lf 138001260044443) (lf 138001260044443)) (node (lf 745501) (lf 1135009369000837178) (lf 745501) (lf 745501)) (node (lf 16846315739) (lf 1004417079669555274) (lf 16846315739) (lf 16846315739))) (node (node (lf 846764701413228684) (lf 107214061240366) (lf 9002947950159027896362) (lf 846764701413228684)) (node (lf 125357547602052) (lf 8043537106642709839900) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449944167) (lf 9298140914424935563348) (lf 7449944167) (lf 7449944167)) (node (lf 17249050817) (lf 7453232278088559411208) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 8560036924712169029644) (lf 10000343173)) (node (lf 11342766217) (lf 1135043458626453624) (lf 9002920942854914785348) (lf 11342766217)) (node (lf 8781650092016033906830) (lf 9150449844055423057960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 882810540257738772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239499) (lf 3285391) (lf 7231970434992514236436) (lf 3154239499)) (node (lf 16308920467) (lf 927843783054671888) (lf 16308920467) (lf 16308920467)) (node (lf 14295802005) (lf 1116988373153153070) (lf 14295802005) (lf 14295802005)) (node (lf 8121147507) (lf 115461539381296) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691175955) (lf 105564055535640) (lf 107759387836452) (lf 3691175955)) (node (lf 139101174472891) (lf 95662343831576) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 7822347334334842257472) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 115461539594322) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 1008906383028650038) (lf 945863679390810160) (lf 1269903)) (node (lf 1035941177349128326) (lf 7084369465202851627036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 105013293342740) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 74774038839304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 7305793435686459179020) (lf 11208417415)) (node (lf 15771984011) (lf 783712100156669968) (lf 936857581392625734) (lf 15771984011)) (node (lf 7583965201) (lf 8265096200508301541416) (lf 7583965201) (lf 7583965201)) (node (lf 140753663492304) (lf 12818186276) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 44533509398541) (lf 3424633) (lf 9002902902068126203924) (lf 44533509398541)) (node (lf 11437512784544503578646) (lf 117653516124176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950551) (lf 9150593962542034059310) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 1098983324385181746) (lf 2039929) (lf 2039929))) (node (node (lf 3959644171) (lf 878294296783290396) (lf 1098993765584617508) (lf 3959644171)) (node (lf 532543) (lf 954868679756480536) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 9150666030031676768320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 7674476113383164837896) (lf 1007735) (lf 1007735))) (node (node (lf 6509830161) (lf 1008911880586788928) (lf 127550597431344) (lf 6509830161)) (node (lf 6107553867) (lf 927827290380369948) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 801715506838388744) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424537) (lf 7748515291257270468616) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9195012228) (lf 3293523) (lf 7748569336651822268428) (lf 9195012228)) (node (lf 61026049777679) (lf 927833887449874448) (lf 945870278205522000) (lf 61026049777679)) (node (lf 102158438020456222141603906) (lf 9150666016837537234984) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 7248535588) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 10938941456) (lf 882796790993436708) (lf 10134659219)) (node (lf 16711688361) (lf 1080981565829988368) (lf 16711688361) (lf 16711688361)) (node (lf 120410684874907) (lf 1008906378532159542) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712114409) (lf 1044942878508122180) (lf 16712114409) (lf 16712114409))) (node (node (lf 33537051025429) (lf 878304193193394216) (lf 936839989206581286) (lf 33537051025429)) (node (lf 1153027620231151776) (lf 1080980466318344216) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 1008926169741606984) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 666607518889443336) (lf 1958079) (lf 1958079))) (node (node (lf 10773348921001831055364) (lf 136352529055816) (lf 9002947954557074407474) (lf 10773348921001831055364)) (node (lf 614469) (lf 9298239962830412316700) (lf 614469) (lf 614469)) (node (lf 16040943819) (lf 105012755988492) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 8560226073697495678984) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p33576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb4145429186da0a4221fc549087d4e5e1c783a28a0b1514282439d87160e721cdc38b07350fd61c783f487df0e3c1f743ed871e0fb221cc549087110de2a48436887b152421e42ed86d60bb224ac39109290c8e1b4832286430da4190422383e6088a10fc1f3043d08960f98224893b0e4424e44978722125a10ec1f304390f061c683c089b3151c26c42c183ee0b02131c1f504c50f0e1c683c2877f0e341df43bb871a0eea1dec38d07790fc61c783f087e70e3c1f9449b8722126a286c5450a1914262a285088a0f1514283450b8a8a142a954c38f2551154e2a1855286ab078c1aa5395808a204a32fc1f30cbd130e02384c2a727054c9c8c8970fbf23843ef538f8e7a44823f7c7ef03654e3601c8396901f23844074889913a2222413c8e1104d4e2e02d81caa71318a432b53878d2a0e5c42788d2a70b03d49ba53838fb2234a9c0c0cb018e009a1cbc383072d12661c88498a6bb4d7489d84a52131153629d854c874301041d0537f8b6a17aa9bec6250c4615f29bdc167004d4de644b88df91c2237a2f3c5b50bcd4dde3b587730e954dd61c18039024222941cb44998d0212629b6d36d12ed4dce0b480b103314dc63cd874ca6df471485d84a923b91266087849896ef2ddc0378ae6a6db279c19589cea6d70e3c303857c864b0da41925369820a126a03ec015003a01f29b3c5bd0b721e029b2c25506450ac60f882b0a6c70a7465953618722041424c535f8e3a0c929aec4af0942428297ec79b25f94d6e1c88498916322c43e0c8930f814d661c685b3077d4d5e0f985b5043d4d5605d8282864f0da4193535386d21c74193428f86da0a3a9a8c5850ba918c6145862d8c6218b42be534d83de022c129534ba6964d341ff9066a69f0f542c28396a69b10149a5d07b082e41829a4ccbf1a760a64573484f9126213a9a3c0f7006e12ac96b92ad8fae04823ecc8930fb1229642887db90721f6a40cc41708323d9240bc56b0ada1ca240ac5630aca1ca23e6c5bf25591b263cf8750827f119c0ef87930a7618641b280bb0606225444c88f3118e1fb440c88f10f9a23149a1828301d203ac325864d04921694026808b005617dc2c08253102e205444988d70f6e2294404800b0abe083c09f86c903661d9c0ab8709064d4d163d481e706fd4d0e30c8365053a02ec140435586aa1e7c1bf53418f160dda99fc0b10eaa016c013533d8b1200bc96e533b8b1a17dc0f7808b25be094499cc8110ff14cde04a8250a66b095c12c83f2904323a44105333852e0a845495331a66216442c69252a66344fc2c49140a65f08d411790fea65b444c1159166a6574cac922858f250d4cae2c4858b248d4ca6087849c85bf0d8c16f47bf8f7e212a980c35f26014c9e17192aca64b02741f7532382da05a41f753218a8e0514013816703954c7e4798818a63b1c6438b857ca2d344648b4822b1f7508860f98220a63702741f852ad83e64ab298cd1d70802473a988d319248a4c4491b5319a632100c2009082a63349b420d9074a62f180c1f883ed00421c7c2be53159fba40042008ff2a6271c6c3a8531188121004831530f8c320a5c326530d813a0fca985c71f091e1422984c35b0ea54c1e98392450832420a983c417083a418a982c8431137227444d530386a61d32980c1e106f54bfe1b4872525fb188c3c041a38d521d3a0d0c1a1036a068a97dc4b301ea048a0ffc58703fd4be62d6805107614bde11592f583fa4bce03c92f18ff61efe47587bea5df18a432d52ed83d61fe40ff52eb8f361d2a974c88311e61f72973c7af10914b9611b81fca5c7159c2b083bea5c31cf42588696a5bf07ac01a8200a5bb07ac10048b5900a22d245bc8d7116d4b6e39f86968f6b1ed44688696873f008c007839ea5b312ac07b8122a5af164410052d58712199c07b8484a5a7048c3ebc7ff0df322fc3eb46f18de21be43c052d1827a1b0c967c155259b1bb4965c7e1113a2392964c6270cb54b1e314828ea58b0d8c09d86c505c21bb4381c82511e6236a043c71b0a110216043800d01091bd637a87030f014b0e1c792c28cbf16d412082e700be088a32cc6590eda197a961c607014e0fc2080c5590ba503fe08080ff03954a5e41088e911990a361b6828c901b1524319843e8eab063c0c980b1039603fc40647538ea61da43aa480d83e602d4013818f03264a5a21dc54908751eee3dd880c90cf202c42dc89310b5214e47488668f5f1ebc42944c38716130a408c8e9102146462fb85f5232121f63da887c915f168c1d747b18f6222ba42ac7b110a94b061c584bf0739130e2cc84c290270e2c2cb839e8987130c1d0428986da0a22403c80711d6204a95fc78d0dd14af625f92bb87160e8295cd02d0b2e40da402c8e910094ade1c5839ea56b2264959c8c70f9905160a28147004d0dfe1b3837ea5631c6c0b68508a55f02ec14c80eaa55b018c111437986be0de2955d001082e3f72954c16902da0fca0fec1eb03f94a9e3b8876902d60c92952d29b13c6244c14e899aa5374a6c4d4829912514a8e14d82a515214a7694e929f2543361c22e8ae4a53f115422c844315d94a7622b845b088e359a94dc29b054a242a94cc05b252f017c0e5529585360a9455143a3808a0e8a949d293252a00ac0179010a52b4a4c7b480351ea14a4e0168033006e3d4a948c1e106ed) (ReplayFast.packedGroup 6 0x115456d534383ba4d0c3ca931f10760dea2f7c8a3285917b62f685610bdd4d4e0b5935291af18cc9b280cf051e235c1098215078210faa17c1410d9606cc41482dea7bb032c10c828e8fd350bc07447e7a7ba03aa0a8c15906c207443f3818d01a603643f287df02a11f9e3f487e70fbe1ee406a8150a8e30134107545b8c66516aa37c1c505d951b60388154a8d711c42a954698fc220a25fcc5290a6a2fe2a33c03f00fd51964158766a8c702f405d8cc8a8c31274262545fa7020a3aa2ec391071e141aa2dc0cf051d51660b5819ca7db1b2c16f486da7da21b2a2bc7a90aa551563b4876d28a7142ca28c1bf0875513e12b828ca87706fc285433d867a50eaa26c25526cb033c9b2544b83ca4fd29ecc78b27b20deaa0ec36928395126020839ca88f1f7c41f837aa88b05dc1925319a63246f2a21c0b70f71500ea018422a88302f407453dfa7be0e5aa1fc79d277550f63cd92eea8774ff412a837f036a06e49fc54398eea4f1a9a9c25526a550de0898152a7ef05649fb416982ce05a401353f7865e4fdaa1ac13b02a950ce0b6819ea86319d49b0542fa5661fc2a16c8c10c954cfe2e68073267d50ae0b3812903394dee3b587730ea11d5605880b306da4b1c3aa821326f60672a14c79d284f1c743a85425a08e0ffc82554238da61e02a10c3df283f187c211541d8e420c9433dc67b0f01506e0f194198f4e0dfaa0bc5d5282b1ec43fd541382760b829fdc16b27f5504602c807ea81f106420391baa81b1814131540b8e4a0c9aa04c7ad280f1fe496e540586621e2c1bc5403a70e03a2a00c0bb053203a29ffc5e10cad4ff612a87690eda0c9c0df93c6a61f226446292b3112a4c7c15180bb0c324c3c478823301d504fe14e813ea7f709549fcd3c70eea0c9a9fbc71106214fd63d28552a7e707843cb854ca7e322fc41e53ef819e11ba9f6c88509994fae03880eaa7d302dc0d5864ea7cf077c03893918a9a4e440aa53e5808a0e729f1c0670406091a9f0c1fd27bf200c42853dda56a15329edc37727b34e7c0aa53d7818a10929eac7270a194f4e08c8152a7a3050426653cf817a10941e7864ca79b0a6405d93c8a797010c05a53c986f24eb407453c784aa0a329e2d3a10c954f0e0b1871506214f06124826aa77f16d411053bd827a05529ddc1e50aa54ee62d98436a76f05b428553b58b7e0f023acc1770e4e142a327c31104920a32324c64f0eb219229d9c1d3275d4eae9d593b19086226c2a653af8f2a0de29d6c7cf10854eae3cb8378a75316542f553a7918a19329d2c40d208d4e8e38d850aa7432114465539f8fc2210a9cec44307be0e9c92a539b874e0f6a464c89b11914bee97d80eaa70f21ac3e453658c660a329aac4db07810a0e30f8282a69f16cc2f55347815209aa9a0c59707354cfe07592fb0c994cde43e884ca66b4ad4075533384664472997c13d02a54cb64518894a62f014c02a81caa5fb06cc45452fb8fa2232a97bc58f270d4b9605e80eaa5c3189c32e52d7894e42c2957c629051504fe1b4813ea523010c99f463186da18c247dc02f25ed23e6997932c91ef162497048f58b224b6a479c031269d1c6638c92fc91e30d949aa48ef86da4d92476c2a3266523ae1af934091d307ac9a348e18bfa4cda46cc7a70cb5235e1c79334915f0e1445748d1806e4b5a0ffc1eb03fd231e1c79316913b00e497d41a38f32068a449c58725c90abe0f882ae83f307ac0fc437b86be0dea140c3650501093e0f7824e84a707bc129425183de09421f3c38707cd21c60ee92ae87570e141d543b1870a0ec2170c36305c1083e0f6820e841b07b4106420b83da082a141c365050507ee0f581fa849b07bc12642b383e20aca423c35f25210dde1af837686eb0d7c1ba437386be0dca241c38909050eb61c283ac875f0e141d743b3870a0eca23fc38908fd121e1c4848689030e2424044238a82108a3f6c8470fd9211642388449057211c41547e3908e1f8a3e8c8470fa106ce44e81b28fd722743f54839913a21c23e7c89d0f9d1f8644e87e0801720e400548039072200a3e1c8390f85208e41c88228f6f224c3db47c791261f1a43fc89310fd231646388c490df231c4374863918e218a442c8e1110921864708860917f23bc476482f91de20ba451c8f311451ee647987b8910723cc441486b91e621aa416c8f310592096479882482cb22fc0b248bd917e234241bc8bf106d223e46b888e90eb235c43a486991ae21a240fc8d7103d18864758620903b23ac40e47f791d21fda3d6c8e90f5921de47488768ecf23ec3b348ab91ea1d9a454c8f90ecd229e47b8766914723c43b346cd91b21b32310c8bd0c41157e453855e9143228c2af47f79142157a3fac8ab0abd1fce454855e83671fd40d947f18fe606ca3f6c7f703651f963f881b28f731fb40d941658fca0592005c7b900151ede3db800a8f671ecc00547ad8f5a002a100c1eb0b120802187c361061d0c461b08310899714fc26544cd8a7e1332212c541084912161c4848487430e2c1d040878a8a021a1d1c38b07454dae0fa936aa6bf0da49af536987224da2993c5bf264d4c063cb9300a6470e3c9915325871e4c92994c68126514c361c7930ca5bf163496f531b871e4c6a97cc38525f14c2e2a2930aa58f0db49635399808a4ada95ec59725794b0602392c08517)) (q (ReplayFast.packedGroup 6 0x174c3208eae9e2f00ec02b8ddd0472500a6ecc36906d60db46ec8f091da219dc16082cb003e0064112856b04c609a26ecce8b078e0f547358ed51e363c5c20082cb1bb25336a838268a93f3d241638eda9b8b37146f38efe9e8b026c1314f0d883e0eba6f3c4171e8937166e28ef71bce378c6f4c23f2999379e745836b06da00ec20b8df31e9a3c5ca668057078e089c11285610ada07fc40087fb109e1ec41cb94df093e1b7c35d87770ee20d643a84dd9807637647458de91e1a53341e38227293d3766745836b06da16742d1822500ae379a6e2cdc504723bda6e2ce8b1b8a376477593e1882e3c5a6eccdd91def399c20b8e7c9bb3168c1e7804f070a3a2c3bf81c906ba00bc9f08dc31e0607fc6ec87f910021fec75187af0f821ec4a8388af00f2174c21f863708a611c477b5431805e39429f0c02f070a50c49f088f2a86300bca189403881a106c20081ff0b460f3c02787f910021fec3d787c10f6222bc03d80790ba6075c05e86410c72500aa18c49f0b460f3c02795090f5e0ec426384af09423954a188f3eaa1300bc3fc81feaa0f0da41b694e78c0e029c131549f83fa1fec75d87b11d3319042e94dc586d20d741b68f091e3637147408f4d070600ec1ea8dd91d5a106c2008e2b1e5a0274a734e5190a237be40181fe9bb3168c02781f10bee07f43fc88010ff61ebc3fb87c10f6222bc1d8866f0cda19ac03d85d30baa185ca52878d111222a2474c02f03fd1ede6ea8e8b0f6e15fc2cb859906da0dac2b0821f044e089402b83690ac6005c131856500320b046ec8049001a0e744748def1e2e3a641f984051e1923a673c8f491db612d425f8f3b11d239426f7c36906da098ca4f8e5d1d5a3aac25f802f1bde38d40ff9505a9a623daa4fc5a3070a07bca4f8e811cfa37bc25f85f70fee5414717549f83de0f3c2d18385005e541c76f8f4d096a17dc7a181fd0cde527aa83c1ef0b460e146f781ff0ff21ebc3fb88af0bfa17dc20f83f11e4d541646688f69bdf19a433384b51db137666fb8df31bce37bc6e88dd91bba17dc1c285a303d619a43fb87f903f5540ea0a85d2aa0315ac1f847b79baa0e6c3db92b6a9ff03dc3338482a9fb17c498d54f590fa2162a0bc587282e07fa710c541018a06ca3dbce8b06d20dac1b6800d001e004401480470082011410e8225044e15ac2b685b505821edc71054d783fa4a7e40087d929c91ede1b4836b05820db41318e9907e6101c3db4e9d8ff220043d687d90156048a710c36906da098c7108e111b8e37fc74e83cf009e0fc40ff841f0ff21ebc4574ea790fe20023dbce471e1a3a9c6f48e6f1dae0e140f7808b009e03d43db94c29d3b38846fd8e111c1238546e38dff1c060e140f880f5009e02540ff87b78f6e20026b3d42d253e359c2248ae29d331ddc0e08e95896a1422745c36b06da38ce2df80630449375674c8e8b1baa4b047194e9380fe3a3e00b80b49d13133c1e04e878d5613b272dc42725850eae2d183aa9bab3a1c24f8e891d3a12cc2558e8b1d26396c3fc87af29ea3a54a6b8565073a51240088dd51d1e4d6aa6bce871d12535c74e54fb899e53de02c83c09d133a1c24f84af1d163a162cc839a9cb7396c01b92dd0afe164c74594d11d093a1e72d81eb1d123a744688e891d0e3a72744d4f71cb600dca7d8e8510021f64091818b1d113a166ea8e5b1d0a530a744c2d11d1153ee1d08e8b1d33105c74c54f990521f840a954eb8cea1aea743c7ff117a3a1c47b8e989d0f19a4a758e86a9ef03dc07a8e9329e63a1aa7ac49f09664d0474548e98cd200dc96e87f9104203d415887ff117a12ac47486970d2a1e1496254f386d20daca78c10f0d020b02a77c59729a153b62cb83a2a9d70da41b586610cce0b040878e92a57b011c95e54e9916e183aa73c60704c553960c481229d1f131c2678e8f29c70f3c2d1804f0761538601b81210fae07f2a6fc3c70b464d42a6ec4cf29b716cc1e054d98cde03f424143a18b3212f41d054d7893e12cc1cd8e8aa9ab4b7434a94d3917a1ffaa68c041256d533e33486949d0b08d474254cd86d60db402b821ca9970d8438888a2a993209441d53c98f2a077415293c8a98f21143b354c583ea07cc145467f8f42178c32b467b8cfe19eaa27c0272702513aa61c03703f153062cc9398a97f1a84359862ca97b0a341478259042a15f2a5dc61908ca0a74326541f818a507aa5cc76b0ef2195aa5bc6c3027a1332978c07b25e207f2a5ac1770e4e1422a59d3ad06f552c60ac94af8e220c3aa2bc1e728ad52b636c82eca9570d441bf54a983be118c2a654a78d96050417054a5827a1b0c26554a3905e22aaa50c5351741527e40187f4a93b47241e491c0a9370ab434282d4a933477c805823522c1525e2c98396a92b225c44c88df118a1bb43b1864690571534a48882b113d524e15d83249a174b14685549182761b14170547391b60564197871128e5523e2e48c82a91b052426c548b83b60552a44c6c30dd1521e09d947ca90b0d2c1374109821a04240e55483891213aaa40c5290a5614445fb547f8a5214ac591547d8f1e4e460ed9390a8f70da40b581ca9b3751ec6cd8d8d08a635aa6cdc44f08ca366aa3dcb0f15e2113457354798ed2196aa3bc071286951d631980cf08794fb60a093ec907b20bc41e5473905a0c42a16c44508ba) (q (ReplayFast.packedGroup 6 0x2263db81ed06d20db410482070fea1eb42f8808904c5061677b83e3049a38fc01b8ed11b861edc16a83331e06163496e87f910021ffc3fe87fb102220843ec88b70f6205947518e110ac615cc75986bb04521b7c37f8eff0b4a547a0b2c83701ea1edc1ae83050bee061415982af049e094c39d87330cd60b64139827d04f602444548e670366073c0b243339c7e1cac35a86ab1e0600dc6e1858d25ba1fe43ff87fd1022208441b88b7030a3a8c70885f10ad63acc30786410c6e179477f418581ea1edc1ae83050bee093c12982b3066a0cdc157860f04fa09ec048866b0cda1e540c282d925f909361268333049209a2199cea12a0e3b5c2008edc849b00ec2c992dd0ff220844088deb095e38741828333049e09342ae800905650cce73287b682cb0c1441b833303b21e2c1bd8843107606cc45180f901221c3c0b24e6786d20d9c08d833116a537ae2c9803b1bd64b7407a8ea89bd71edc1b4836d1bd638d41828c991ccb09cc71b4e618f221ba41bd8e5d908a239a45cc8bd117138be15988230fe937fe3c8837a8fe7041409a468f89e212122afc521177d0f8e1f1855f058e3a022afc3e31cce157c72e95070fe5157e1f18e7d07c653cc73a86671df637fc733868f1e3638bc1b4836b058203bc00c855f11ed1fce73784011cf9157e253866707061edc0f688cd117a204443b8483090a131c277855f261a39bc79688e08abf1edc0f685f10ad6157c1e085ad1cd51a3e73e85731c223974a798e75094e199c3db85f70d1e00247308e2f0592399439f8697119a204479682508d1f15cc7088e5d0bee15942b694f31cea129c33387f31c5e0b24732873f1e761a3a3f9c57329e639d425386670fe6234c45dc73d0d2d1fce3338f3e8d1f0e0c3db81ed1176234c3f9860f0d1e169431b86df0bca39e279fc4a91e7721fc24284ef08024c347374f2d84e6397a791c80504193bee1f18e670b1639f21f1c3e30b265442756c03d1d253aa640087d91c9b062c0914e47845607f270ece351bd7541c72384011ca90f8e70e82c507c63bec01d94f30f6e393479d8f2d096607f43fc87ff100a22f47218deb009a3ab41618f3f1dc623d4200855b1e460834a8382731d513cb61638f4d08023cb416194cc9e77393401d94f3058e4b6c79d8f491c87390c0fe52db848a3d0e1b583671e231c1c1804e4da9e639341638e590cce129c01d8e5503fa1ffc45e88f5058638f23dfc3d30f7d3bee3db82291c6e1edc1148efb058e3b2a77dc7b7045200eca7992dd1d5b390c75f4e1d858a382c70e8e3e9c87199c25580f71bab1fe440087ff10ee1f6445e8dd49c3b00dca798efb0f6e3acc11481fd0ffe22f470e8ea304ca3b8478195290956199c96d4e1d8f6e3acc114803729e63bec0fe87ff117a20043ec87f910ee03dc1248e1d0956199c6ea4e1d9e120b2c1344e1984e60a9a708c36906da3d126e6c4171e990f8e16283e28cef0164a3343e3aa4a53cc1f18e4d1bf61284330c03b07061edc11686611b9a39444794661807a00ec3db822d03fe20044278397078e504472143e3aa4a00ec1c187b70b4a08b4a7981ff0ff220043ec884f0cc212cc479839707a20f1c1f186771bd63c446e3c03d282119de43b80f70cce4b6428f848487c721dc3db81ed1c3a371c70c8e1101ee199c02c87f70906121426383e3077a109c70a46618cc20b1c715466180761edc11681ff10021f64a7986610cee541c7a184a91d593d0e79184011e7d3ab61b4836b06da026c1318573058203bc008812302f602d233bd4f306d20dac7548ead01ee12a433b81232a5a0b02330c03b0f6e08b40ff88010fb219847a184af01de048ca96c17b2a55198640087d90f6e16941b4836b01ee12a4091817b0cc20b04a95c011003e02d2330c6610cee0e0c3db81ed0ff21fdc2fb8f4caa4b1edc11681fb0ffe22f478195252a530b1c784552784e63acaa92d4f31df6199c16182c51dc238fc25588f4aa4701e445885d2aa4319142e94e039c06541c70a551f8c821742a8ec5a30ba5546e02b9466aa330a741528b3caa2f19d49ad55158b2a12f495d550981ee375696c86970a4212123dbcdd52a121edaa89c57304c554462c68f02aa1f1bf42f2550d86ae06727a1c36906d653cc16086771e85398607a80f71cc253cc73a550b8a6a1a5a3dfc031072e1efc03c550986d60db4120935690b31ed442c549f895a3d326e2c7c11bc51ede3db8dc5293e161c2c28e66a93f3bfc2c98e789b8b1edc6e28dd4a863209c3f2540389b213aa9f0c03d00fd21be4378886a70b03f43d64f1b86d20dac08182c09e2f04f4a448eeba596054a745c2a5053a32a26f4c4c709d1379e25993849bc7013c03d47c58f8a02ba6e2ce8b1b8a3bac77f8e671e06168c6f48de3079e08e4017950b03f937166e28e8b27c2379c20b8e7d1e2e37a46f94f1780760f1c11c9431095a0e5a786cf0d07e137669ef81fc9b8b3a2c1b4836b06da3714a4f8dd91e2e542400c8057058215b433b821f1e123c6c6fb8e811e9a089c0189402aa133c5c1b5836d043a0894113859d2a12399c78181fb2a171fec3d885d30c823acaa84c36906d60db4112856d0582040c10e822729e6105c73e8f3f1caa00ec0ff84a927bd537e42783969e2f3a2c1b5836d1da23b547308edd00763c5c10e822703fe089c2d187fb0f62) (ReplayFast.packedGroup 6 0xf0405587ad075239ac7f340ab811a3e3c0558e6e81f7010473a8e79055a00a40238041093e181c2f88667071207ac2c88e7d25ba03dc07d87f90ffe373c6e58f7f1eda20443fb88bd11ea4cec9a686970d2a187438887850d8222ac417830e9cf301040238e791cfa03f407b8f6e9cfb127c2c8800d00520104333860725ba07ac2f883890ff21fdc43b856b0906131c1e0841d1f5e3fbc04583a90f5939e60208e75883a3e52035c0410052011c7c080f71f2e002c24f806b201d39be96992de9cd712ac33380f7031213c496c84850fa721dc3e94e6787823dd2732d4f508fd002e005839a87c31c6c28243998c0e0fca005c0450082011c014800f001a0e4c2cc83990b2e002c25283e09cab0bf42764e1184764482057c069015d23a6135826f0682098a1f0c3e1094643da469c4ed1bf61e843c043e187c2128c7c043e18ac615fc2b083e111a623a425190a721ce08e41f881fd083e1fe43d78e3f21be109c20a90ee9bf713b436884e491d343e485290e50cce08e41f283f307e21fe440084ef083e1ebc43b87c11c7e43741e08427098e43b424383d701b6001c03c48d38812128c87c43e5847223a21f0c4a3204d002e2b1857f0ac200a4007800d0712002c1f288d307c24094808902703d6199c6fd87f90f5e21dc708901d0bea1fdc2d1901b0782131c278847e9c230fcc1f884ef083e11fc71f84c70782406a6fdc23903fd0f862b1857f0ac20e2420e90f9214a199c0f582391bf6437497685a30f5e1fdc71f83e1083e0fc48724dfb8472199c1e084c703fe101c3fc90e510ee0fcc277847e91a7158c7bf8f691f023d4433392df0ff21ffc43b88bd11ea3dc41618f6f049e13bc1f984091eed0f962b1857f0052003c00680f707ca199c4698dfb1f2a3d4c7088877119a3e54726c66711ed384624284ef07e610247c748d38ac615fc2b08e110afe234a71fc5a3079e013c1d748d38cce390c4698e3e9c871f6471c4de98d2a1b7c6f44e3f8d2a1b7c6f48e3d91021f6c71cc18925b137a633380f71bd2120a71ac2e3044538962d294709c3b1eec3fa4e119c2208ec11c902a9c23199c07b8e1d079e38442418485098e13bc1e083f309e241aa70ec66701ee311417e84e9098e120c708c88110ee200c46681ff0d2e1cf481c43e581ee15fc2b08029001a0f9481d8f67047222ec82d866f03fa1fe43fd88770f62120c26383c109d241cc36f8e098b460f3c2ea48bb858609ba1f2c57f083a4594807823901ee00a4a6b400b8afe22ec005928f22c6423c07b802900d74a7c96f400b8ac615fc2b08029001e00340359161201642340f58e090cce03dc014800f001a120c24284c709de0f041f9926724ee013c046800a80d7199c07b85630afe158420e92b91ec601ac0058e0b090a13bc1f983e520f1382e0f58e09910237ae40188d080d703dc027906f0782131c24188810fb6200c090806b03f9002e0f5866701ee0e243d6800b119a22046f54e0391021f6c0904dfb8cce03dc0f588d10ff21ffc43b88bd1bd7120c34a84c71b7f1b7c27448bba1ea43dc85190230cce4b7c3ff88bd11751cee35a874c8cdb1b6ca4646618ac6158421383bf0b57005c1f845a7806a00bc7ac425b84b605cc190433381fa0acc70192dc84fb0834154881f1011061611481fc82cb3bdc1f181650e7609f416a85ab0b2600ec24f83331c7a061407a87f9100221dc3ec8123093e12dc2d38ee2866700ec2c992dd10021f642d58333093e03d472645ab8b2600ec71c8ecf25ba20043ec818b093e048c07b84b71db1169e28f824e84fb3bdc39d8165093e0f8c13e8e090cda37ea13ecef70e7605941f182650b2600ec1c1849f0f6e07b41ae82d10cc238e46df8e351caa39642fb866925ba09f43fc87ff0fee22f42d585a70d2e1a5439687351b9b228c6e1c8db0dd91986168849f1b8637342c9803b0cc24b726e1c4171db91cee0b28ef707c638fc39d8dc31e0637ac01b83e31da24b743ff88bd0cd223da6e1c5911bd51cee71f80370e76544496e473b9dc23b4471f80f5006e1cea157c7f910420aba39dc49f1d5105960b2873b1b8638fa701c8210ff1370e6e184b11bd70b447844dc39c16370c1b682d11e120d64781873d19a9370e1328ea32a4e1eda39dc1651dee0f8c39d8dfb07c63824257866d85a219b47154dbd8f7220ea39dc73b095e0cca39dc73b04ca105c755473b8b2600ec3db873b1b7a3b6c6e18ddd045607f440094df0f6e0b446de8edb1b8637741158e391dbe164c01d836d07923b54757827318120bf472184e9099e3b626e1ceaf0f6e0db41148273048a30226dec59300760e0c3db822d03fa2004427839711e60f1c6ee8dc71da91cee168859300760e0c3db833301ea1cec11681fd10021ffc3ec884f117a048c479817b1b7a19a4a854dbd9d5a37da39dc2d1066619b47a480f505a2164c01d87b706da4b7440087fd0fb2213c40f8f4d1d960d640908397045209cc66a8c090c16091415480711bed19b62c987b703da2344330c66910021ffc3ec88bd2a162272199c4171ca909f62c98660849f03f4127427b8b2600ec96e424f8cde12120b2c1651dc2105c773424d9c4222a20c2c7b703fa08a475841659dee0f8c0c28e0b1c1237ec01d859325ba1fe440087ff0ffa1f6445b8e25104220446de81650802380a103c4011c49)))) (q (q (ReplayFast.packedGroup 6 0x46768d09197078e4672ad1c68b0ddd497e8009283079e497aad0d00b249e0f2493354e9a9d21ff2acfd2450792497a95ac1df0a9a4ad4072461d8b5a1872aced34b080e49dcacdc4172475207640e87fb03f956660e9833111d51cee3ba876d0e75528e9fb87112945565e41394deab2b0efc0658288ab27131c27555918f224f6aac7d1611f2a0f5489f53db83b24f6aac6c2fd09d5562e020807eab1344fc81c840322a1561e02a84d8ab0b55148a883ff227d560e0318220ab033e0c1188f92aad7017cab552cd8d8a4b34a3b54c98f220764a64557f83b23aa2aafcf912abe44e2abecff1201a0f1c7f2557b80c2135c1e055798c824912abbd5770c8a190c87a5577a1da190487555758d8a04ec97e484783b2112c4235573a06603647c855718f1e55be0ed854caadb45848a383c7227d201e41c88e4841b201c106556b85ce088aab1d56b0c86558aab5d1610c8a4562ab4c4090845559e2168063077d559626d83baaac719048ab5535801e54d2ab0cf9707924522aafc3c922854e6e1d3939b099a220c42f54c9a92253241bb555d896a19b23dfc0e10f7d556e0168f8aaab31e3caa44ea986ee3aa441f555783b2211aaaac1e12a914e4e9c9854caaa70e9c266555183c2211aaa7c81111c155361e783d52465211e3cb93b1108d22c64588078aa97420c06c9000aa933acc2a655478d8a1bb2aa2c417080a44daaa1c05926b14de69bc854caa8305ac192553d8f1a54f2a9fc6c51b9954f636286470dda54ee46f88c2aa731c1c2f65537aa6e44dc204902caa6f106c2009030aa6b005c03f442988524c6aa99c039096619a497b553180b20efaa97c66901ea0aca7b6c0f51ed954b614e85d29c6b15942b082e31c6a0064160529183e64a4294fc465253d21f6255887c866719bc199544fa98a513aa5ec62d297950be29f942ea8f31dd4a3c4efb894a3bea055c581015551de0eb9476a79b07749e653e788c64f9aa94c03503f9549e01b81fc8d1f12943474f498b0a3d22710c3651c414d0e1529342a8430314a1053fb868e4feaa00c1dd280154963c792c4929f1b6c4a74e25846638922d3c03b0b4d52c619794b0a6a70d249a9540583a65012a90c1e5286523ce1c188f291c307bc47048d183d62342423c797108d4ac62a292b0aa3f0f2c1e89134aa23004c00a937c9edf12ac7b7550b811617dc12840af870e023405787aca9eb16bc2d88780a957078ca5554df8d8a0b7aa6bc347299b0954721548d8136025c14654258912503e0b68508a80f1de43ba868326f94fc62b785670bc94f3e9e783d707963faa9e7d263079a40129dac5b7077d4ca602e81caa4bb115422c845716113fa69da8fe924ba0f3c9944fe9a76a3fa47ee83cb1fc14ed69e7925d276a4ca29e7cfe91fb14ed692e83d7245d4e9e17982fd043d4e0e8ab83cd22894ca69949242a4bb0f4c92e5375878e0f448a1534da69a0f1c1e29284a69b49a41e89260a67703d479f53398b4a083292ec3d507924972994c3d7079a48c27f4d3291ffe0f1c7f4532987a20f147f652ed858a0b0c0ce52df8f6e08ac1148ddaa5a707640a9494f896e52324a6c94d129e15f295cc1d303ba0764520520d882e1014906529f8c2e02f442188410f9e20e446293cf01d541ae315857ca0371db43ba874a8c9f055c0df864e9f5f1e3ca444f6f806e21f27b6c66905613d261e3938c8d1f03dc3474f3f806e4b4c0fe48b39bde22ca79dd4891e5b220c46d4f1b83d6234499c88e090b7216c4004f098b320e8a77fc4ab0d293bee0c5874110f93b8e01c83971092208407a82b129224dd2770d4d303f9376601d8dd88f871f0c42e4edf809a4bc276dc587046e548276cc27304f923ee02688fa912700d44494ed78b4a0134119820c9dab0e2425388f28bab1f740aa44f58b0a0f5411c85d489e713d427992fc9da31b9446f88a69d9f01442d683ae90fb199c75092d88f6721f43d94eb3a6f21bb2755c6690d2d1ed63da884c818715cc24e40c18182030c3d64ea991be1bb2751d3f10e893a869c186969d3b04c40ce4e9986b61d42740ce8106f52326464864c9d034e9c4204e7d877a0eec0068561256d39e6139820c9ceb041424b4e6f87224ca2735c6c3027a1e441bd883f0fbe221446f81551ccf13341e786ec9c871c9c0bb83269c7b0cc41978b529bd7503ca124dcb80c64ed207dc34526bd02ae11d8e9880d7002c03580ab01f601040238f6901ee199c24f8029001e101c7c783f309de38f424240fb805201ac07d81eb11a2390c400461d80a2083207dc0fb00d6164405586670016127c02080470052003c96e87f910ee121427783f309e23dda1d4c5b51c6903ee035800b093e199c2c88029008e010407b92dd0ffe22f434b873d1efd02ae035800b0082011c07d80ab01ee101c7bb40ab801601ac07d8667093e01040238029001a02ac7b48f7703d6164404694070ad617c41c488770fee1eb424184c70752399a055c06b001601040558dcb0c3a37ac30e8591008202ac6e585f10cce127c014838911021fd42418e6b07523a744684e6b801a15ac26383c101f601042038fe68c3b010407d861c9b9707ac7ca40ab81f6010405581eb0c3902ae2c485f10cce0e246e580ab0fed372e07d80410ff2234430ec4071f1d02ae01480fb0ad6199c24f8041001a0e2443b8483098e) (ReplayFast.packedGroup 6 0x9cc47288db0fc2209441681532ba64fdc08982ad2d8a2aeab4fca931542297c5478aa52d3e5b0e36283311d514d8e564936315c93566b618d59054a5b2ab61d6c316115b365b296c785322d126adccdf0532356ab60cb6905322d226accd59053233729b1c29b15294a56b6092951abe0a646715295a52a4d8ab60d6c1161d5466b63951914960a6c52256cb853a32bab64c6ed2a8e1b0c55856c796ce295c14c8b46ad8b0d0416a56c3953e0a6c56956c1a52a2b5ab5fc26906fe026c0da969aad7b0a9414e8ca4ad77026c05a491f8026008405a49199256247c488964312315ae665d829915c55ade3229524ad675acc1374e8f801a3a3ab5accbd053234e2b59c3412d0e09ac00b9634ad632c2c589852d14e1573e2b295ceaceb59d4222845513d9585e3ba87792c2d59665dd965919cd583619893daa7db0f1ca8e4a378bc219624efc341288926de1ac826e92e326dc4b889732d5926de31389b727da5ab409b89e12c1a28e24dbc9df146e0cc44db56af8f0a35724dfc32904dd26deac8813b137e211c4db56ad828a4fb213ec05104f93a663ba876d1d315aae1ab826ead531e541bb56a7814658d2b52c14909d556b60ed95acad471e441bb4d1397ae344c1978d5c978b0cb45e256a18f1e1e446ac4dc38d86370ca524ea98f223aa2b4fc29b03b2074c58b569d86ee20fc46f95470dd6322c3458c94ad371dd413283252c695a662d180aaa5eb00bc97a557f8f2255fa979c02f25e607e2b4bc05f2cc5524e3ba8269292658d2b4ac1e103aa076c58d56358c02098a31ac7750eda0d6431a82690e761d340fa96350d465a1c00e906aad271654b1a56918b2e58d2b47c5b7077518d61ac86350c0209a2b46c3ff249d5a2e6b08bd9065e3452b44c1d303b22c7c14d8b16ad0f091c1789662ad0b018c9da4cfd827a04ec67e568386b21a8c9b856818d164602b3fc4eb27db1de426c93ed07224df2b3cc1f504d518d631a96772cf159f63c887951b1909b6136832504c559ee2d796798b72091ab3bc77f0eea1df43b694f52c6a158c31a4d2782b6056469356759416110c4fb56739a7635446a1886d19f1598e3bf87750efa1db4b3156718bfe0fc2b37cd3d2cdb14d45e7566b8eea1db43a856698132025c0e55667950e112c53f566580ba0efaae1c6c3074e570c2665663a6ce0892b30c5ff2635597e23c94b4acbb0af4b15565b803e04d2af4c5c32bd10cee19d9344acb314cc6695657869e4d12b27d64f0fb91eee3dd88d4acab222442156538f0a073c08c96518d163baab27c54129954f4e0e793d2a7db4fb426c564d8686550615e9540a2031adc3a64eb3abee1b0c7594fa19f4208d4880564b8b5e17a2aedd37d00360efa9a6d34d2bb512462488682ac93077c228854cac8f21140ec8376ac8b0d349a256438f22588a733c13d0d8607643c8833111d64f6c41f888511be399ab20c13b02b236f2775c13b0d8a3baaa22c2bd2889565eacb87e482ff1e3c0ed853b2bee55449c9889502fe1ee2b1fc2ad2c5558f61f2885b29c558ee0da837eac7305ac1a19637856a0c92b1ac5af0bc941ae317906a89f713ec21155ff83ae57fab19c44f10d958c696592d2ac5f05ac07d5623ac465762b16c8df0dde1a14a44562b8eea1de424586a50d0558a62e49546ac4f010c09a41f783ee0e44340857c8ddf1b2c0a087750ef2221441386eeabdb076cafb95ed112d58968a283c92279588e3618dc39106370a9f6c48b09d91bbe26593ed08f20ab434146eb8dde1d5c37556218d861bb2b09d6131969495e7f3925707aa48b2b0fc16d09355876afd8658ac3703440e55619845208d47d356178a1a06f426c561585f2313a436c14110d94e763c28365179e34d46998d2f039e14f4387815b027a1b0c1264cad994e3294655939d1959584e659868b19511fbe41787ee90db0e9c365886cac0713acb0184ecac2304ecb074fa3846e08a47d1560f8f124e42b06c3312b21582e07b8f3eac1354c41235607896a13629a6d34d24a20f2c91a56058b9e0f72b01c4890cd9440e11d822f046a440ab00c05700fd57fe03895dcabfb29b42228a689dd73bac37455fb8c4e11baafcc46f0cb157de3c7854cabeb052417655f382323de2af8c2352145467e1a6941aa303467c1399180abdf050426555ed82761f7c46f81550476551aaf5d3e3290d57a60338246abcf1e3c63f47c38f8601e2a9ec5c92a79579626d8c62abc70f1489e55e182761e34a43948b0c8a529e3f088e52a8d51961b186cb28ca529aaefc2b505a921b64368424a2af4dd48ab55dd827a5764974d2e902a9576e9a69246a6eb4dd489c55d9827a571aaebc2b501f5575689e82351fc15736ae6823b046e3e42ae9c13b29bd574615694deab9f142c282817126b557368ab82351ffd572e1ff8ff6ab931e3c41555c7874e1b0c266482b83b620aaae2c7930a99570e0d68424a58b172496255c187aa0f3c89a55bf9f2244e41ea9156ab7b112caa855bb8b46505aad4d5a92a3922c602788b12a39567eacf9000ab7303fc0a546b98d72166aadbc79727214b3e362813b259d56d69658154a907520c27655b38b5a0ecaad8c17702de126aad7c02f07ca0f3c02792f2ab5b1e3cad5c15525961ba2ad4c8ad100a1872ad3c4b507394b163c692c4ab4b00ec0fe4f239e461fe28d0c01900fd)) (q (ReplayFast.packedGroup 6 0x14d428f85311b3d52ae1738246a9272b440ad8a6494c70cb41988a62a85b4f84b4353e3874a19b200dceb300361db4a558d5900421db4a5581e5254a02c40598d3ea30353249f195909a7f0bc41ab877f0efa09a40fa963502d6524c0139317048e59ec69f4e8b9d1646046a4539d8eea1db4880538b83b2073c53252ab92e20a646725181853233427d8cfb115993ace0108eb29f632be414d8a989d673a3c7569686888b1114579490383be57da403ca5b0a5a290200dc2f11206189c312854b004211bc51b880727c254c400d80552cfd201e51b8807048d35060b5834706492466b5a8ad892070be4a8c89190152240c1788eb32a32246495280210d923504b5e8fb1053646042228aef0c5618bc3ba89312a81460629496b49d672464a8c80a912063aca31ac635054a5b2a759c2f11d653ec622d8ad49d67008448c95190d9235047478eb32d0e2b5403395e09d675af414d852b14dd35063c795eb105524fe49f892c9a7f1dfc3be96972716089267bc03d2c0133c65ed829917753236b608a589233323401082f119e202cc05882f9127e211c94a86270c4a152c308846f123228dcb5696852c1133c617c9295127e211c5b08cd7995a152c5fc4cad99ce0a646b14c8d85f24a54496892b16c214a45894b618eea5a0c498937c96bf1e3c7594b438536297a57dc10f093518d631a8cf693cb110c57949dfad7609a24e8cbd913570a745d6499d854a0a646728535177125c66b0829d1969254e2e1829903ba2c5c59d96c31695250e3628ea89277056c0ac89de92630d6439d491580a256ca481d2b52d11201e31381f32d0a5a5cb3f46c99552583455a4635853a321a010c2f90041112e1a986c882ff077c0bf40218896008431a86230ca217842d780a90eea5504a258579071a201c14c894112062782403c579071a24ec48189a6891f1e44aaa444b8c6a188c3138021263617842d785c30eea0bc4aa08391071a24c448d890d1226242c49689172c2e1e4422189232a8e201ca10417f8f1e118caa440218c6a189c3288241048a170c30880210896136c0bf832904ca0bc41a082cf06b20b4424789151286254c5ad8b5d167a2d7c5b5844f2d01254e0ee89529287075c4a98971133a1a2c37588e50fc2250c8c080e11f6209cc7d3499d9a7a2f746a28071089e57ca4b8ccf11a22353469f89470d8a1e14b2749538f220a64b4e4915922a2f6c6b185331a95123e19482f106b2254c2478a4114b614cc528448f891e1e440ec96a31d5220fc36288df155e568c55c495394e22c4c2998afa82ff008431a86510bc205fc13449479a6251dc6784943994a51dc643493f93ce0a644d64915853259620bfc09b02fe544405a417f8c463d1404d876d02fd123e5548ad9159a594c532444b804218d431386510bc209142d785c30776112c1348915065213a4313861105e20b0c1ac82d1123e24642478015004602d2247c6270eda18449be94070aa611e425a848f039a24fc4a18b5b16ba2cf45b08b4d018a58ca4a1c29916863aa249fc76d0aa607343138611127e251c4a18953273a34f24a9c071089e4aaa4a1cd41128635124a3c6270c464c6c656493f8f220a647548dc30d8a323248cd46312320a64b398d43089e34ea48cd463192632fc664963319ad24562748627126224549be83290eda0bc4161835905a2501c2a98479091e073448c8a4b127e296248cc2f1123224fc5678ad912871e146e1493f8f225a8c72e96c8923329c458985211609245647f89191229112e04d969f0ca2178422549319242246c489892d122e590c480444b8c463d1404d81f50eda4df40bfc2bd2cee5a6a010c6350c4e17842d780a909da13ac0bf832905e20b0c1ac844b2c5600841c695da804313ac498802112aa254c9be40219ab65444010937d004625c4b2e4021804225c44fa49318c4e240c49896cf26f924c64a3893f2b7a250a481c627120659fc9be81372cba4ad4a164903908e4ad44e882991339211e4f282991355112e194862705860d64b15890308964df448d8913122e211c4804903924a249c9be444b926214b4481417f8c6a13ac27686270bc202a43bc966b04d2026c2258391071a005433684d902fe04dca16965d12e25b3e4a08299127525c695a807112e159764cf829913a550b6b608d5b13fe279ca1680712b6d112e3118f4503ea1784b2e937c82ff188c7a2809b03ea13ac31385e12cfe04dc0de81492d360af49be892712362434489890b125a245c4828901018a112c1b1817eacef06d42a952ed8f221e3456a4635848209142d7967727e217942b492ed0c695b2e14c8c90ac1b0a6c54752ed816202cc315877506ae09a47a2816b064a524c013960d09d60794976560d819a0514962c3b700c918d617c85c3048a5a4c9629689252a0bc431a95192c1a0a7414c8d61294e33da95ac78f00e2118c9f381ad25694b1617c92c4ad8b1dd43b69302a58b4b14a8c554186ae550413456bd88b62a82b5acaa505362c42aa0c1f51e8a55042be4b438d862d0a78dc2731e355a7e00a80b493bf2b144ef8b04a94f51dc3c294a6ad135af4b5a560da52a18d4b448cb1197a32445dc8ce50f2201c409d960cad130a943c68ca5259a321a962d363252a0bc431a969f258a2b5455a8a6f16225a24b6152c585361e345328aa915b2073c09d92c52a8e) (q (ReplayFast.packedGroup 6 0x5ac1a383268ddf09541a482688d9b09541a082688b530d64b3544c986b21dd43b684458e9a24c4351862c84fb16b413e42dd85ba0cb41988bcc85bb30041958d2c85730d6c98941b18f1e4de47d741518efe1df430082632d4e027c0e54139a5560a944b84021a696101c20e84192479006eaed801b136e054409c82f900422c6c14c8b168043006c4ce81392b6a054417c82dd2d820bc401087850c4e184413586590492254c5ae8b3d169a2d4c2a083650d8a528a0a8c2f90272290452d8a4b06624ae41788a4b133a189c527854114b21e14522836511fe240400d8611148e1b14b51883b1146532c3878a4914a61894311877509920d04559413985f204e40a88cf100362674137834105ba19642e182f103622f745e794a7177d06c600d826f05e20ca409c815119e2075c14c8d3f1751054609c801b14e24e2c532826f06520bc469f8a608273006cb3c85a9003626742228139036213240a882b90c4a188c2be826f05e226741a0801b04d60b7432c85c304921e140e787750ef20b44161868308f2370c36693f71d6620c467987df11be136cad189468d9b33a49668d0e8cd70f7c83a42b9839e0a64299833111d620fc41d85a92cf20ae22d4c02304de09ac1a09634857320b43c284c904de0d048c086250c4615f446f88851932136c64d95552c5a0ae46424151899216a41378329068234645d886271a8a02f42a08159039e32d41b287e5110a27ac312862313d215f40a881191a9a1a9426d8d53294a1bbc23c88070572501a2d4c1cf0c4e0d7c14c8ccb0a8202f44df96a3108609bc1a08ca302b22ec40d944c9946e09bc1a082dc836304e40e7899d0c4e006c30884c90f0a06c45498acb06ca03142a0826f06821d7455d41b1933a04e40d88441146e132433581cf0c4a188c00d88eb107616a42a08aed068259e4366857d05e2073c475883b105a14cc3c286110eae206c5534757839e34fa2d4c1cf11d620ec31385a9152d19ae3c281cf0c4e189431187750c220ca44e8833105e224445498acb12262aa42be8365018a1504a22949315a21c3caba44c9933a06c431389e515d106c609c899d003613244df866b04de0d0416e899d0036073c1378341146e06c42a087850c221d5c5498abb06ca1d760ac87112aea0bc45544757933a089c00d81cf04de0d040d885410c4a188c31b861111d6210c41d8839105a108c36696790afa1d5c178882d0a661e140e786110eba56cc40dd4cb29622abc36182ad2c562ac23aecd3f154d1d5e1548a911036553c9fb46cd9216243cad982f1121906c62a08785039e18440d880c51526242c4848a910a6623ac9be8711153220ec451882d0d8652c4b1f8a9a8cd7073c3138acb152e23ac41d85a984de0d0455f95b305e22ab2264c1cf0c4e2b645528af306be03142a089bf2d4620ec1378341158e05643dc813b05e22ae209cc139175626743139463108e2edc2a0893f039e006c4df826f06820b7451b937d05e213243ab875d0f1632cc68b8cf902b204ec0d98829106650b417044c9839e184426483650532345c67c81590e2204ec0d98151106622a408c94b10d96352c156962b1aa113260e78cb31942324c1af964106ed0b7631186512d6609aca9a8262827326743138bb7154603145d58ad706621e2c1af892b0a8224fc0e78377108604e42208a3726fa073c3ba893b036604ec1788ab682732eac56b8331039e1e2c1bb8843107226743138bb7154603141af85410c22109441d882d1086073c00d861104de0d045628159299652c40d9866b0b52132416e81390d9a208c1584bb795e2332414c8d42975732b4589444585f21112585c051041d11162228b0b2d9a11145858c95133a189c00d95b5175654445eb4bab83ae356c1af8299176e3274662833102b215044758843036604ec1788c8e96171114585802117560a642968b1a975714b458b4b0bad2a2c2c3c7801b133a1114ada8627175635744ce95e10c4e184417883650f1e14ec2968bc3177e2f4438886c5265a5922af0c52d1759357629d86271a8a34645ee80bd2c920d840ac88950f722ec609d82f1100d2eae14c95e10a5a2eac5d8832d1ab957865de8ca319960cac6aec4512aad32566ae829919c12acea22857c900f33ec14c8c94888b2c2c4ce86270c2257842228a5505e22aca222d5e1133a189c403844513a257a4af5c52d14c957a6aab852d2bf9335ea73826a888b2b645638a7306561114aab4b0b9616335cb5855e1803656d61a0826ea91304f4ada9488933b2674aedc01b2d5556f60ec832d1a7d4f0609881a0a73701c423285c90d8604f49cd499d85e226728c0d3c127ed27465318a65065e2aea4cec2f923022bb41ac95bd2556267429a89d0ab7b0a944e8853512e156ce412882d292250b613993f6a3032bb4194835912320d04a8c938b252a4bb431a801b1a7e299455d826b1d6704ec124860104c64fdc00b88312cc61f7c46f81552bd2551a69fc6c51d52170c09d918095db006c13746c98d460b5231ac6350d9100865a5829916d5006e759801b0042079405880b31a7e0074a164ac196ca5b1c52a4ab3aa922b4c5768b0d15662b040ec85410d8a0cb4a65883b2d45006e00d8627004257e2aaad4a5291211e43429406aa931e44b574d5b817a02ec6624b0b9ab62c2aaa0c03d0169544629a8d5c9b3f) (ReplayFast.packedGroup 6 0x165c2208ec90cb21914b20c53f0a7635ec6c384db27c958fe00c813482bb057473f84151c0105760ae84111c4d05760ae84151d9158ce2199664ac5b58942cb84111e8d05762a0853b0c8a224c06f815cac4b102cb12562b8a7a14fc333847e8fa71f4c96c562588223c12b0bc4ab1c1657dab06c09d004d582604d8026ac0f10447a755fd812e027421d43ab8a8214fc1d55337a66e57daafcc49f073957de29e853f01ee1202af9c105004d21d63d794e288d3013c1d6415d88d221d43fe409190220244129815d0f5957a633782b0830b164c0c255db90ba572e40183e4ab2f1cfc2c4860e81e303cc07880f52b2d57060eb806f25a10e660538398ab67018cad145df8bbe176c2be52998f4a189c2a981b90879465694c8224a31f463c8ca83cf1f51561eac395c12c49568e2df83beab0f3e4c7c583c71f19560e2b585630bd553562c894d4963b2e5c0378b1c8cfb43541ff90e4851b4b0c14683f08cf319f433c8780ab031b4c3c0867d09b10a36063828caacf0be4042481da6b216ccb328063258d0a9e40e82a6aaab16d4111554f8ce619c43c05549847e0212a94c24126fd54461cd8597271152c6094812f2701529e093812d27010a0e0628282a94724243b186ec90371e540f08461103552761bd81ad107e1f7ca22549383ba52cc075546d854a23fa32ec46b0c4e1e9432e539f80de0a7ca45939f2601518e09e86c30f220dec41f87df110a237c96994a509561ba2a22c1d728d950b69cf88fe9c431e4c71053df8f321d2a326c7630c9938860ef84670a9913e630f83650a7a20fc421883b110a388445184f909954f5e2cb92ba9f634ec46078a89053230f2745ce8b1f61496e92d8c44a79f0eecb4785bb8b761e029e2d4f50bc94d8eb449362a76b0f248e253b1a7620a9414d8a74a763300c14e8a7aa757372c14786332d1d4a2e25084ad25154e86a6280272702015c147538b987e2a2c1528c7ea6f307741bc49098f1a24229b7c8df0f954d2ea5980e88faf00dc0fe87d702354cfe8de84af21654cce2b685e4a65b1724376531183ba03949d68376a5ef15b4b3252d7895e46fa955c4532791496e63185c918c147ae023839ca39310147dc51818eea1da432b517b8eea1da487d8656a2e71aac8b5c3590ea5457e0f0881aa207177c2ed931ca1f717742f0931c824b1e549e28374823f0494001811ea143013c32085810476168c1e79522a0f703dc07a91ea97270cb45c9506186964d12689cb9518820cbc60f4bff865a2ffa3abc7571a2540fe2598c84a053362c69b833117c53f862e686489edf16447b74bbf8b262efa7e8c78f2a913f160eb938a9f6f1e34b5047178e2e5a0a7d7c61f27ad3e8e2c695289eb71c84b264f558b7e560a214c5ff085102be01580ae89e714f42794e2f83e238ba759c465267d3a1e02c958691932324ae24e6b885a4ed2207d311081e103420a83fb20c1370e20583f92375103e6e183fd081e48f26e1d06707ee41ea6aecc4b08b631226add119190a46f26a9c3c507a24862696c155273e0dca5d8c05717612ece0de8508925724ac6964ac5993232a41958bb2957f2afc56290a6957f129c25990a0908f2afc423936e9aa3104c20c91bc9a97352c85d84ad2161352e25884af238935169e7927d24b60f3c7fe4d438f1a3c5a696cbdf088e2f9264ac5b9043d2ace64a8ab28c97192c47f4d29858e0bb267ccfbf0472447a5ebcbd7230a4584115900a97af2f5c7ca822d1f492f5e11c8bd699e716e4ab38a4899e3192c9d74ce99eb60f1c7b14ccb87aa0f249344cc98b9e17346d24cc583b239aa325d3a10c9532b625684a12011328e81b822b207d32867aa822d1ec5327681b82332051326e0fa8268992b440c7d19580990b09ec2c9803b27bd2fae5e8830097af4414119916097a30b8c16a4bcd8b22478a5e4c587251d2f0e98a83f7081a3fe25dfc58b0b0a45825dbc5870b1a164c9274bb18b7208825d5d1590802452a5d4d1e3096642e258bc5a515f708b4a0b47f389721fca576c6670cd23f12563cac71ee63dec2538f80958f2b1c25984a920112b1e7f284ab1fbd2b16254915e95672b147de8ab31f092b16562933321f52b1611c822b22d52afe9b784ab096646fa559c239045a3e62558c6670d2d2abe5578fd31f1208b47cd4aaf955e44bc11990fc955f08ac11c9172955b44ec84c84ab228124ee49d91bd155a3ed249dc93b155a0f147db493b92763eea556c3cd07a646e2554c6b71d0d2a9e5538fbb23aa0f548de4aa7954e0f441eb8fb4954f3ef41e991c0952f0edc2754a61ab963f82524ca491f7a3edc1e38fb4949352741e783d52371291e6258447188528de35a8a368e771dd43b6874d0e7628de351937c93d330ec5d0832b185127964f28fd31f9a0f447e849e593ca0f5c1ea920e93cb48441e9922293a300e425992f6933b1a0457d4971806e3dca4a9c58d03f9251e2c59330927f013c026917a92770f248e34931a386472c1e48fbe904724c441191c1078a4722498d1bd238e0f1c8ea48c98f262322495c45708862faa488c4ed2c0e13aa484c5c90c9923fe3ca837a8c971e543254847a5ae42d2411c3cb07a246e240dd3b12601040e0818134900f0f2483747e583c21e5c9d5475d8ebe0c423abc757065a0cc45e447579a520cac5fd448d89da1234275432784aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2643b8484970f37144004b81abb638fa5bec41f1c7d2da6b2f84ca96af4eb40734b218d864cb24acc13b2862574a1dbc627076e10f23aac2392b5d1c5e38b8a8d054a310238bc2a105462b62043c087288e2e22193c5472845021e193879b2712021c1ac87170b6a09bc3aa8b6906aa3a3c17782228eab021c59b829f14b11c5e1938359010e2cdc9638a59053e06e4a0c8b68888b15b42b285ea810f0c9c3cd844506da256c4ac917b0eaa2e1c2a18daf0e2e06fc06380872a9e4dda043d43d08d6150c8bd8daf0f364e242ee8cf104b2182414583ef0422021c26886dc8e2f0c9c3cd938912b2256c2f087168eab0c9c3cd93890bc2256c4ac87550e2f1c5ca5e4755864e50f42a593ee864f2e341938529170d0c9e5c68b7d287629645908b8920c22da414f8b370f4a11144ad8959064e2d5c1968754864f0c9c12a87250e420a2c10a8cf08eab079452c8b21171241845b4829f166e07743c5854316ae0ddc388844512b6256441d882d0c9e14bc0cf819d170252c43aa4cf1a7fe15f2590c2a516412df61ab943a964341845b44445a8c64f541ab8445171a4f543198b7d0c522e245908b69088a2e343ba8611064e2d5c305832d088e33c41528a5899e333c40ee8a58888b1dd43b6895b12b21112590cb21268a2e1a590cb210a522e32a31c5a9171951561a08266a88f296415282a316d20be459b4b218eea1db44ad895920361d44a5f835b1702149c590543b971a4f5629a8b20862b0c5416053a986825332076c03f2be5039e07381a501d919363c6883f1082237c462864d0dd94d3e1b1813b0fd94d1e3db8dd1045e397a3afc1bd06490c3e3af830ea60b08cc37650a183b2511a791c4130822419a781c0fd2bd13bbe2c381fa9dc30764a314ec9a422483c1e5920a9b6b56e40e54db18ad6158c2f24daf86da1e9431487809b5b165c9a74d798f2204f4b1896209aab4df432b4d2588d6512a684c2cf04d12e165c282691a120b3c0b24d09a68e2e16781836d06d2539c2028eee95eb16942e94a178726102c98349258dfa4ea246ec1d903ba295245fc1ef01161eb23d4c0d921411d960bd849f02451d862c88ee115611d6e3be876f0cad1d1607b84ab0cce1212373d06108dd083610682508d5b161c11c83e5282a382234ecf2303f914e63d38656886b3884982946c886705b4218c1e503390fde05d87e8835f1ab434e857c82eb16cc1dd415dac5a05720b8c17502e1069e01e960c82bb359c0ae8dad2c4a0fdc0d3844128aa05742cc939708223b220d3c53d0a7610c46bf8431086a0fdc29e853b0dce069c6d9879f0f3635542198dae834f10d43a288e7108a236c412843107ee1da429e81a7035e14ec3ad8d550a725a8a3adc3f70a7a14ec3d396408dcf10d43a2843107ee057434287610a7a06bc3ad853b2c821e6c3d38db30dce35523a2c15d0d0a1d943ad86e88dcf1da446d88dd104a22fc3a2853986520cc41968bf51a4a4a9cb1c82ad29be3422218c3f70a7a14fc3d28d7907ee1e9429e85391b0214e41fb879d0f4a10d436f843102ba1b9c26d86ba8dcf057434287650a7a069c0d7875b0b32165437380672b562e1229cc3f70f521e7421a86df0862057434287650a7a069c0d7875b09b61ba435d88e70b321654422853916c634d4ad580670dcd14e60d3875b08660dec3228f46886705743428765034e1d6c31f8643086510d621a83f702ba14f429d86fb1b6110d61fb87a30a7a1e946da443182ba5974352815c87ef58b429e853b08820fdcb278d7e87ef2bd422083f727aa133ca1d43f795ea58b421881bf086a0fdc3b984d10a1110c61f48af52c5a057429d84412cb210c43398925071e59cc0ae44318a72057457a8431088259641f4838f142e59ce2be85992c49285eb1696730a7659ec50b44318cea14240de81c10862553ab3dcaf50a7211042448509037a0704218878109aa10f2956d4c3006e03d4956562d95ea136cb3d4af5ace614fc57a815d1b5b12f4b124d799b5a115c6bc4e5d82ee1c9c19246e7acfe58b4780443386f6397437343f78392071429c84410f025a041c683b5086614ec49283f70bf95a0626c84fd086d59fe1e883d71bc959eeb2e815cace7057424f965d9d0a58926dacdb51b05596e2ca86baacb318bc1da843c9b6b115c6da564f88ae4b246d743f782ba1664b278f2907ee3c12b27c3fb081a3bc20b8c171004d590e21b84390ef251460e284d88a1b06fc286543b886e10e43ba943aa7ab1414283877528a127d60bb93d48e07551c38195d2924b27d422c89249adf200c4a9471f8f3a59dc9d145fd8e3e1c8c2be415d8bfa593cb21964f0bfa05742098d6eac9f102c20884131c4e4e54782564d8b22128c3a08ab0ac87102c7804d6fa732388a57acd6f08b22bd2b20c4571b5d10c63bc843109b158b61e98df0ac0f003cb2d45fd882217f26f7c045013a02d22fec5fd02ba581c6f796412c5a220440183e51cfd590624f84b12576011c72b562d82ba581cb158f41096a4aec0228ec98826389a2fec40b1e0902562a0853d012a17f41f34defa56e4e64a68839b1b9201ac6f6415dac0e1584b12859702ba10447a38e7f07960f5c78c8df529f6010402c8f412892127c25f962b1cae020c4408037044e37ba6f6c4b51bd90576b12962d0b2e057476484410cb218fcb204ec982ba) (ReplayFast.packedGroup 6 0x26c44bf8205292128e62a5959294671b14ae9943b0dd1268e29489a3130a144451849a38a5214ac4bc4997871a0e444cb866d134527d60378154849b187c12649eb82d65a1a4f3c78b2925278e388870f1391269e1af836500fa269a4f0ca0b1432269a4eec07d132d070e0e1878093b7164cad249d98a7e14f424349d383d600d40469408937728e428e8a2a827f04fc233930e93670a7c14a899b80fa267a4c4c987074e260a4b2ca19135925062948511147e0f84517493d8f2a246c480861703b23a0248ec5ad1615244e1b18365132d1c7ea28843e89e73dec4f5871f13c20f844ee891d00fa266c4b289e30c32244c05d8365003a0e3c28b89d909c2136c4f393f113a625049f089db13661e342e4807103ae04f42798ff6923b01f44b292a507160e3c6f547f18d6e1d4a398c38d071e2812335c38d071e189c23584368a2702a4124826686a325444fa893c867f327411c8ca280fb19ac1a8807d06aa0f84482892320c21454493407d80fa418449389350696506c296890480fb286448d8929122e01f449693f10f1a172419f891d0a1e136c49096231201143e48b801d071600541c6847500fe3fa219fc929122e172448d844d0c2e15041c683910a1e0e9c490866d121a1b141b189170b921e341c78391120254f4aa3813b11b6209445194df0e121cc41568505126a0cfc4918715121d143e1c5838d072248c4250926280fb245c4948a191236159c2b7838d0a26143c26f82ff124201f448089070bd20e9c03a85cd1fd9143e48e89270a4e143c48289851245144e48b8a19003a159c1c5856f002a0e3427082ff08ea02042f48fe886a319ac3f8835505f2467c4c28a1906a24d144dd89951312144c4c549bb930a11ccb1d89bb145a144451949bb854626ec30591d6ac7728c42888a38a5632f5c3a18aae8fe3008c00a80b50fe14aae4c4851513150f861c7839107c126ee22e844914150cfe3cf833f2c764d7a4b2c71f12ca2782335c71f13c219ac4b2cf7b13d648b44b2835b0ea61adc4dd522d80460e2c00a838f02f602d40104f7b9ef614d44b24f7b930a14744ee49b3871a0e4436286c3136619b44ed49d582621312335ca190cd6278438fc71f13aa14a44f549d587224ac428889dc8e3f14ac4b2466b922627544f18453003a0e2c00a838d08e2274c33589eb0c1601fcacf466b9226008c00a838f287e1c7c4b280b513ba02b43354a1b89e2401250cc633071a0e3c067843e92f706f40db819c921725ec14f8293121525ee483829912f5284e1c6838f0c4e10fa502c627086d26ee3278025003a0e2c00a89a1120a259c03f8937026a01c44dd89c7894a12847b949bb87160e447bd84af1fbd26864c281e5283234941c5838d071e26841ca8517124628244a5875326f61a144dd8a21074e48b42029232937727740ee838d0722137c33684d912a228bc4de813700e21e4436295aa9343145c4f9498582da51724a5c52f0a2e28c2327c96b0c9e1fc61c5838f0041193eb4e864f143205b4b4f464fad3a02a40b589c7037e24749a289d90fe211043278a1312951fc6b4b838d071e50fca258439143e286c502832d2555193e0ab81dd02d6271c1b081bf2d2e05b450a853d0fe24acc0d988e5106602a438a87e928020a9414f89a11436261496386290f4a084432793890cfe26ec1b885c32a8e2872b4bc38d071e02ec05e9696ad3b5a8450c969d268a2762b4ed45d142a5a7428e8a1ead3b252cb508a1903ca067408996ad0ea607641c683912d395ab63c88a1d2d4f1aac3a94a13871a0e4409d813d14252036067880cad435174b4fc51114295a7634286ab143a3bac78b8a13937619b45095697940a20344d056958f32406c32b45db8ac215b42ed8d54ad17059c093819cad134f948f5819aad0f078c1a6819cab131f34a2d5537aa6e56226a3cd47053e2bda41ed3f7107a5662b42cd3d0a5a2f3ab41c52d172d357692e8d5cad031e0427e9672acff0b44137567b852e2a52b39c6790935597e61882991809597615a82ecacb343bc2549280ac9f106c2018f268633181418c8262ac8314a42918c64a91704eca45561b8a5a2972a5fd6692c350dfea5f837eaaf355e415182a1149558c661f8c2d065a320ab16cb11053e3582a2ac25528a92b361508accabe70d5c0d04d2babe62cd25ffc6af0b352f2eb458bff17960cc46954bff86562ffab04d45b2ce25822b12ca6f05322ee2b06c12727a30d5c16a52e98d9604f497493d0ac134b0c14555f394ae0a7c5b3557994862ca41528b34977f19d424d4bb7976e2efc89f85812279190e32186452af1190e9218643249d4e2e9c595f305460a8456b55f3961e0a7c6af4c6195f257cc63055f5a8b64b0aaf9c29f1a9157a615182a51869576e608829d151556e60fa8059071a00f4b0455af84e617dc99c800504a1518ea31829505262b32a31cca9053e2a62732c5731cc9511e4769463288d52fe0dc828ea8c70a541498ad4a88f2a8414f8cb0a87719a415954318162581aa11c62900354ffe137809b04d137662c98dd8a7df04f497494b68017002c1ce53d58f364e22437c6c3027a114c30b80bd084621bc26553ad8db657d2732c2590c611ea673294e2805700ac3d45377884e56ca996c39926ca0fba8bdc56d0aca17926e2c661084e4adc006800f2a020efa678c427077d)) (q (ReplayFast.packedGroup 6 0x15d4507892d2aa2110423385798e6228ea2bac157125a151c51a84512aa1151e0ab892d12b60d441f08a2f003a00541c6838f09b6289c4ff807f00e20e9c50d8fe68a1f0dbc0ab835111824db227dc79722bd0f7e44f88452601057e3cd85a90cad055e1ef870f06a215d427d81570af2143c2209571112e237c413889f03b61e6c1c683910cda1e3c29d872b093e24a409d882b120a07b4026802d08de574caa3838d072219b42a383811432284c313871f122602dc0e487810d7a4d3c37480f10cd2160c34b88cd10421eb40af8a32925326d4038890c8a1f0d441ef870f071a0e442ba866d02ae15e41f08441290e143a490c5cf02fd15e61a883e107be2484387415786a213ec1c68575071e0e44b21879b0cda0f7c387878f02ae0f84b3a85790b862484ab88897112a237c4359547137a26e4a1092ef132d15e632c84fb871a0e442ba866d07be1c3c1a883e1071e4fc42bc964309f5248628889508a1f14444de44fb8f1e14ec00e838b002a0e3403f929d1242143c7f4889503be25144fe89f3133626d44f6886b02761b1430b80bd0f7213ec451471f871a0e3c1c887730eea1c7a490d57112062402482c1db272515e61ef84768aeb13ac1efc15706a20f842bc801d0ace15d41c5856f002a0e3c26d8a2113e22534482866b124201fc503807107be3f6c20b8ff8920b15d42b781570ace15e426d894d13e228942e48905003a005403f490586a2136c4f893f107c20e3c4908a0300e23fda387c15706a21c3c51148cf8d6e4baa387c955071a0e4433689c102760f84515892703ae1c3c3ee947713ed1c3e49389b10a7a269c41287b9126a537c0b182ad2c5e272a384c6270cad108622e891682f3508c32b415782ae241449b835107c2147c4a84157920a0d441f0838b072204f435b817912de073c0ab87dd12ad055e1a883e1120a05e44b781cf027a14fc412888308421c245048a19134a0d943dc815702b22724aeb80fb2ba226f2384c13d07c2571c4f9442186a205e405b86b707c20e341c789f32bb2282480d843e82f30d4435b813d120a1b0c29f838d071e28e4467870f02f20d7c3c8959102aa4fbc19487dd0fbe209449a879d273a1d3c384871d114e24a43dc80b7084210fc4e2832b12d124a60ad892882f31c3c09e85d509e60d3c3cf836700fa1c3c35b813d0a7e131c1f08025003a008c1c58391104a05e449ac973134e249c0ad89b10f71233e51c890506a225743ee87df0fc220fc4728883294a11f4a5b86c30e56127c38789350f220dec37486ed0476160c1e78697119e1ec4a8e82a5122d24d638788250d6e04f429f84c707c2009400e802307160e4403e84f306ce1e7c1a7893502f3150c0f384c50e9e0bbc38e891302f225fc6da8163288525761a886b7027a24141c583910e1e255ea1b84c4926b249c03782f9131524a60ab816312c603ecaeb82ad2ba6258242cc58310b222ba482c35111830e2c1c886b713a91c3e0e781d712091b961518eb286a3268c916835112e61b944c28a2a8dcb268c1a884ef1375108e101828286a348b43728935003a0e2c00a838f27e201fc3878351126e259c48289750b9201c4530435189b648b4372893508460e2c1c88985026213141a8895d03ae25b2387c4db0dca48b449a842307160e444ad8977125a04c40eb83510989108e3c3878514750d464c28423071a0e3c4cc81bf06a2184421f8a0d1292246c50389ed141e172403892d086a326141a889570e1e108c34288c112ca26bc76889a91252172448b49a9817626a450c807d141a252450389ed054a33124d4c9a90b92267a4b2c92d141e02ec4b248c1930a0d444cc815712ae1c3c4608357034202a44d7895b13fe289c4968a3b027a01c423287b913871f2407249af803a005403f93f10af2159c2ba856f071e1b0c4a68921144a27c450189e093330794a864993868651624abc35f06c20d9403e84f313d62662387c53f0a7a28821a8c7090e221c3c4f1963906a227cc4918a2d145e26f446dc5c9259923064c28423003a005403f93f10d0a07942b7838d071e228c41d88c111b654340ab81bf02d64bf427b8a19087211044ab84f3069a0bbc17c82250dd24ac44c9495786de4a941bc832d1386273c48489cc89ef252409e8a068847007400a807f27e215044ab894513fe27f44f8891713e604f43c286c30c2e114c05e81d70e1e266c45492fd111220e4a5284f70845266e1af83651335255e1c68391135e280c1d38a111436255c0388929145224b24abc38d0722256c4ab8a298b9213c49314a1b871a0e442788fea9423248c5168951273628ba501c5790ace15d42b78391129a289c4908a25144201c42e48a1a935f15e42b385750ade0e3c4d783a7129a289c4908a2513c301c42e48ff6935f0e2c1c6838f24ad24d649a8905130a25b628e8922926b24d449b898512bb14744a849358cd6007400a807f126a25a44c2851d141124d649a8967130a14744f9493587160e341c78071126a0e9c7ec83ff1fcd24d626d896d130a147451046e5a45a00741c58015071a0e3c1c8895d147e25e44c281311462131434284db140628a43728a3d0cd6284449a807f074e01c41ef8fe68dcb1b0c3c685c90dca23944718889118a57645088a19135e52ec49a49b1817a02ec4f04351871e0e441a8497f86de01f44cc82ef05f2) (q (ReplayFast.packedGroup 6 0x175e1ad81a08aab17642aa85d68b7716dc2dd45db8b5a014413983b310ce187200ac0150bb5260e00a945e899300542644981802a3992076c01501d906be00a81ae834f00540d345fd802a17f24bfc0151aa905c600a817092fb00549d04979802a52c20b4c01502d125de00a90fa92eb00548814973802a529a2efc0150bbd25be00a8a368e77005439d496d802a2d824b5c01520d525a600a940692cf0054a274965802a52f2316c0150c59258e00a937c8c6300543184961802a4a424afc0152641257600a931c828b00540a24027802a009a2bec0150af90c3e41f883b104e20b4187495b827a56da4abc03712ab19a4a6a4951a7063e4a4a6c5cb0c99252e07a86691c5d25260ec8d2c928b4eb418041c38382070a4a0c78f2bd91cc60ee87308e1b104438649218d8a248249ec441142d24e63c68b20886b1c6c3a541e183c210d20c2c03b030923b647693b0926f026cb4d4935a5be4d1a1dbc0cd076d0c560858314925b1e9c9774929897a3a1246ec1e111b9249e0ee946c9247150c6d7491f88d64a620aec15d1c95246e0ae8ef8922f0574739491382ba386a487c15d1e6924360ae8f329217057479c490782ba3c3a480c0150cd64e0247ec3632ae9236e1c98bc291831e44b1448a18a7e5192441d51f26e921c61b1942e90571e44aa3481ba3de107482a473185320dea2b3d5710ace225a38fc79d26251c3e9d684ea82c71b1409d83650a7a058c0d99575105209e4170430b83c650ca16dd1a7060a462a16cc30b05b20b6c97e470d880a107483a470b817a524a2d4c0bd0b511bee9d684e8867f0cfc6508f528de71db4a35466b8cd6247cb3c46cb8f364c4a335c35719350c3e18782de8c9f45d4899822b1fad16a63c894928adf1e5c14f9492884b0e9c4358883084a1d8caa945678d8a04ec3ef882711be054cae986e90226526a287c4cf1b9513deb108f2d296d13ce37986fb0f01118604e93ca889b013c2d6822f1db10f8636785c08723370c98c438d95da3f2c337900887174a0433791fe86a3511c7d8408398c257a45668a80810355e4695402588be111c52740239f3645c41e4916e803b00747e683cf242100761e483c71fa500561a880250046005415282a105fa241a00ac02506a21e5401180831432005448b89ed08a602f41c89492802b020c50c802506a21e540408015124e282c0ee929f28d900560418a1906a2009400e838b002a0e3403f83e1123611342d4893c87c3008c26f802506a21e540ee946d107e4a7c3ef84f7288a2522041c023003a005403f808307230bf4385408380460e2c2b7838d0e0e0bf417993a714923e644c089b5040a267a040c02309e6152c04180250c6e007400a839101020a9450c891708ea01fc1f0442183b250b49694391804a206c21084fa86ab163c1cb4083810610844fb4083804a11842328926804b009417e802281034a6c27d4025803a0054041870d0e160d540128081072200742b782230ace17a45594391803a15bc111890d06a20d8c387890b12364abc963854104aa02dc0df890f120204ec0ec81550fba1ee40b1864e86a313cc0114081804a0074011838b002a0e3448b8083072100961aa801d0e1a008c1c58015071a020401289b506a20e463838a4886a30a5414f89dc804b0d54385870d0cd626cc011870109e6005400e8081004600941c583910a1e07744fb84df09c225144f889ef19fa05543658ac70fba04d4441898506a227ca335c015003a02041aa802307160e343838a4900460a7c279c2fb09e50f86011838b071a1c7a1aac70b0e1a26344be890713020d54220844f0e62260a1aac981004624e409d81d706aa262c26f866b130e262497443558a96583cadb899509e60d541f092ab12bd1c7e3838fe88e1b0bcc011470b8e1a24e438589448e1f2864485470d8e1a245c03789808e1b01d403889068e1701cc480464fa8ba248a2d4c5c3149115d63d085e32711143e48b81dd0a1e1e5c2a68575113227b49598a1910e2267a2bcc7a1271115d605e8451266a59222a3c0a92d5514561ea919a8a1f118c210447b8e1a1c2c45043818d8a1ba203ec5a90cb5008e03e8381004611ec4b589850a3a285223dc52f00450e3e0eb8eea80470e04011897900fa287c4c2894a849b1504126438180fa008c29a8531143d055e906921d07fe484a011c3e1004504fe3c688da8047008c28f802300fa145c327835b12d5008e0118157145a01f450a813f07160e3c9f889f3072a1724202923a82af28b403e8a15027e0e2c9f889f3072a1724927402382ae01f450a8023071600541c78021016a0d6c4d0435188f657ba0abc07d09d904fe03e8a1d02ae28fc09f8a2f130a14cc4bb415787c228bc09fc07d0a2e287203ec15712b624b40eb813f00fa13cc4d680bb06a228d42a384db28ae283c4ff8a27088219ac038813d14760a7407587cb0fbe05521a8c157128104fe0ab892d06a20f8451785750a1e1c3c51a87970702283cb24813f135a4d4c28a89768703055c3878a350f2e256c49681d7143226b409f854d1c4211042bc413f82ae24b43878a350f2e0d442ba850f0e3a0ca44ad81d711fa0e0409f8a3b0d6e4dc2387c3510aea143c38e83290f3a44022bac15712b624b40eb8575141e28644d682990e1e28d43358a3b13fe4ebc232807110861f3c438470f82ae) (ReplayFast.packedGroup 6 0x3fb6627968318911b5636a965c82e305c42834feb8a2214ac5cf4fe78a5252827ecc82728253f5e295852317353f4e638851f17413b866418b39188231947708c6e9f9f272c35d4fb38da61c8236bc6d70b813ec609e9590976318a45d842b791f23ed2088c2b702213eb658a8b390a422cc251ac23314693eae2b0856d0d753e6e1eb8f8c9f330f2c1e68f929ef7497c7bd926707ae3fba7bdc3cb079a402a79cc3f1081d3cde2cc92b699430c7465044d7873e135c0e54f35a4263f541ea92289e6744448d982391f653cb60a486db2cb93cae2d886dc964726945914f1f9f0a0f4c8894f0f9f0a44541e491129e0f447488a83c7222501f63cd807c9df300e484a4bcd8b1a2f32779c1d714d93bae09d94f929213b7e0e2865f051d3b6652e8071172d3b46545807118993b26a3792c69aa7272c6a94eb3aafe2b22750d37f29593a063c686ec9ce73f248f983c923dd251e2c78593128e4592732c09d087d392e9ca8164936b43741e48f7e8e430da43c089b50e41390e09580269c7b4a5c47b4e39a9e21312441c88322ae578c8a24e2f8f36195a67ec01719f938a633c935a9c37017c10e4de78ac64ada674c9b913891f5e2c387d6900f379c67483d5100d385e96180209c1f2e9c2958c7c9bf707540e88a869bcf417c83283cf1eb1370e25784b1228136d625789f28e431c842be4327864e1b5c2be4daf94d62bdc2968afc9b5337ec26284d109d5368e0ed8a4a9aab1e942764d538cf213125f8cbf11b4614b46d444918bfa124269fd0f521aa0f547bf4d2d8cf234ae084935a8db31b648698f7d0792436a36cc6d907aa0f1c7ba46d99ee60f3c86546d58db21b542be4b4f8d8a2d3a694c6030f0133f600f814a99475adcae44ca18dee1c143c04c9d92ee1d42630c09f01a131563b8877f0cad2f167648d5324460f1c90b4bc39d42048a530d5a12a9a3f8c1e38fee8a2b463c53085151f5529861e383c91f5912362469402803b0074530920a96c34b0c2074973993606fc0dc897303311cee64d879b0e76195a3ccc6ab0f321d32590c55113752c660df8b0b8372067257dc4d50f010f46adf83d11f160f5c89e43d187a20f4c7c948b1879e22c2576c9cb0cf60b52567cac908ba34da566c0ef1e7d298e0a581ca94c348641ea8fce947f08dc11a8fd2947b136c23b4a3b805a3bea26bc4d7077928e60209410946f0bc47194a35809a1694a914a338e7a1d0c8db4a31946240e42c090369463161c2c6908c945f25743a543f58bfa0fd2516c14509b128ae0b88508945317f42824a278ed61de432d4a258e861d049434a23953e0a4c5694a2184d60c5c1374a1f8dfe17ac18085b11a5128762c8952694371cf43b04a19a96a539a50aca9515920a4c53e43f58c060fd2280c5010385284e2fe850a863f0c7c1314a11852a0a7c6554a0f8bd6560c4e1836904c528360b780269417189cb254143acce113c2318c548223050c088472388c613ea1efc3df2ae11436721899c84c30fa4391850d087d05ce130817327f127b64f68235046e4032504c781073e39aa02fc05f00b6072a503c1bf26464aa4315843c94070f5411c8dd893ff00cc71c49fd8b1e4e32452c4b3113a22941aa49f7831e072a4f9c9f321e612b486849f38942128c86b49f18f1e551c965948a93df028c0e546e5817a185c37249eda242478411c8fc087df0fc41f786030a1119ce14396348ce31aec4f686710ce61944329878093db4ccc35d47278b1a07ea1cfc39f0e4d16ee1cf85ba89e70e7c27949eb873e52fa4f1c39f2d0127861cf967293bb0e7c6da49d5873e56024e7c39f278927361cf96688cf30e7c33c49cb873e553a4e4c39f279d27161cf919493870e7ca7a48d3873e234a33dc39f0cf527061cf947a82130e7c08449bd873e50724ddc39f262d1c661cf871893730e7c9b34961873e258237ac39f0de91bc61cf86f0936b0e7c97f40ff873e03fa3c0c39f0f01072e1cf81ca8d8f0a4c14a8ace89970e7c39383be82fb03ec35d40f381e605f4091447d88fa1b1c26549b38ff61ec4a8e49a7805e505a3dfc02f04563b7a3bec58f1bcd1dbe5648a6315d10ea612083a88eb708bc3df43c38b660f0a2f4c5b50bd1030e06183f48aef164475545498b9217345d24545934e2fa22a1c03715f50fe6098968687db04f4482439f87f215142a4839f07d90fe62bb85430a9211b41fc45778efa1dbc32b875b0a9215142bb83ed13664e544da8f2a8eb715242a2857707da10141ff875b13664e5478345778ede0e7c4d98577136a3cac1ff8f06936b105c2028ef287f30fe420884051e3d0fe679583f91e6d15de2b185770ae64e544bf49b3936638a42038f2a936710742028e16873f158c2a28549264a0fbc1cf89b31e0e107470749b3882e106471449b186d2150c3ce871d0b7526be1ce839b001a4b8a433c1d710cd187e05e861f05320a024d6c1d91a7d26a63cd865a934f2f145e749a59c7a2c641968b1a8d5f18b44c1469f8d5e1a7c2be49a38f3625b432d49a185320a7c606499f896a4d024cdc41d238526660ee8942932f0f047f4472780c24ca20bbc1770e4e0d04b1b479f8f3e1adc981499587e6180c3a8498d819a009a4c5c1ad02a926261ac87f0930f02cc0588144930b56c49af490981ee1212433c0bd027a01c421289c28bb3075c03892fb1211)))) (q (q (ReplayFast.packedGroup 6 0x1e14ae045458a8a32b45e98303065e15126dbcf55043a325402d843e931b2c3422f8db6819303244c6539380b610f2835cf5520d62f422d3c5a70b224b74a6985769fa73fac7e946d7876a1b5a092c6190249350e0eb8d42a71b44e48bb822b1fb91bee37d8300a707169434e53818c9a23fa9bec7692ced4dd6574845f1b1d4dc633c9360a6db5954a5b528ba91e3202681d28b1a054946298852f174d340e92484a324a12fde29785310a2e2fda656cd031a791dbe4d28b9300ea01bc3b74c45995a3f7c2518fe496df2dbc622806f15b9465663e919518754d9e0b68506a6bf0034b1f43f786ca0fda9a9c0ad01cd0c9e3b987790ef60c9a286c50d29e143464ce90d1093548d6301931a903320647f1841d1eb1332eabe8ccb246a0f3c928534785322e3a99ac395225d4aae384846e92df25bc9754e2babd62b624b6c96d0cad348e7658e2b01b237da4dec9bd2556348a265c42f09951d1e3a38924a6674ffc9e5532988d60eea804d167123a46e27c6c95d0e9927be1cf81cb09960324013409f813e27ba691c9bd1a450f161e290091f150f161e283d31f194c8e530841d100d16ae1dd83bd0ad616aa64ec66b19394c864bb92eaa63b13444f14f75878a3dd298cc79127994c5eb0e8656a58b2a3453d832d14f11ca618e8728a36f46dc39e91b4828f051c96253138682335a987c4cf2d1d4c1e21380209ccb025c73253039f7644648ea8a032379159e0ed8566a463029c91852ff94f6554454352fd950e586c54652c5819a4b12050c0a107e54bee22c8455150d25e60dc897903354ba622e84faa5c71dcc2e04fb38cd6539c7d9936aa5bf074452a46b383be075452043f58c0e029c1fa83268d431a84359857ca597273405a518fa31e2ca2952d29f1485285650a92a4a563272cb2d52af8c5245d212fc25f01694aae12e857ca54b597c53e529f96520a64592529b824e258294cc35704d1182661f82991821097e04e825f0c112f6e314896496b300341e04871817621c2591c73f10f903fea7481fc81a3034407f49a5934a2c8c5b5832b16b10b7616e8bdaa3a30ffc8e847298c0a1ca2084c10903954a5e21e80cd277d390e3198e42a2e329f422e8c489c87033c1484d23a81615f268bc7810b761b7234cc10705811a4e34c85570d2523fe0ec88fe826704cc721443792d610da5edcbdb1a2e0cbc6b14d119a76172c69c4bc79a462f1c6a6832f1a213c8e8b883c0927b4c1c49e8f229a472f1c198832b1a452afe1a095de955b2afc5564ecf8f5e3b3a5edc2dd17b545c640b85ba8ebf0ad43af965c833306f40cc47478e8e270a6dac63f2171042e0ca81910395041e083810a93e727cc2588db4987b45c461e5291846e376285ad0b1094242d2084c501021134a62ff83f2933734a44cd90469a53105c20c90508bff17fc69448c7ace2231a74ac39d1d2a0fca931c439086e51d40dc81c502a1497ea2d88e887fb497c93183fd20a1498e20a83fb2095497e82691cf0812475a1fec3fd23a1495e2958be898af115c2218c56a2e3173c8b88d5e987b45c461e524d884e5404a985231ac124782916c26b2b6a539a463c8c70f01255e4ab8c85212a443ca999120a4475624a3a431b8636544c160421b84b2086a90ecc372bb230ca90cc2cf04dd485e0b59132a3c30e6472e94e6a3671b1409d95aca3371de43ba868312d542be8db90af096646b28cac32d1851463e593832d167140a681484fb179d308e6118c35065a31925e9c3311a1d2f1e5e38bf3065a2f4a2a4c54917fa173c5d1518ba316463c14b82a31545463e6718295161d462eaed8c7e851f18b41475175a7ba259a8b8c5cd0b9230fa10dc21b0af9391e3c5870a93a70d2c1804199836e06624d3c02f1c8d260e11c89a68eb701343ad4867889e219a4c0c7852ca1229601c88a481e700cc07943818f220e024b2d4c51305132633584c88c63158c4c0462b8cd62592130c66b0c6105ce3158260818f031c0b949b98076525a38ac2031371058e38a8162870f0e1c4e9424d86ca09324acc78d292907be1b18958812307bc04840f186c603c28b7c4b729d5150e2d28542a2bf04c49e5512fa8c644bc61a4957a38a46948898957216144be54082991811285650a8295053e329251fca3f1f1208ec8974cab99562d7c6594fd19fa21e246b14ea19d4217aa189c26b0626098a45cc8b90c1d36d62528db5249935466a89051274a41327f3c01704410c4e135831304dd385e961826a9c1f00649ac410b8216072a689ce1704d530be7f38e0e97272e4c6898331065630ba5c9cba717262e528abc2bb06413a8e3c58ea311d543ce64d897721e54516b1a80172cc5392e0548e4b18a938e671c82d49a3f15cc3028f2b0f01340e1958d1e8dff326c4ba86ff26e132fe1ac86ab02be25d49b8440388063d742008f648807106c2018ff8840b32fc1028d02a267028c13151159c6a0b52084c10913c1440ea7882d4a2031c1c32c427d84e609f2193c3270f0100563d08014868b1e6c1a29426a1f7062c79f50f38f361d4286dc62919291c8639082c0a1a319d416a507587f63f6a835c4b90cd9417e1989550a0ab049c09680269fe30f2c7f84425827a055421287dca0130f3489a4ff789d61b6c4884e85a9d24b7210fc203043e26e63db89b8835f06bc7424a358b0628d27f7c3cf1f21) (ReplayFast.packedGroup 6 0x49142029236836310342009254818b03140d88a8a818b031432c844114860c9432b85390f362a1cab88897104e4bfc97e8329258a4a9c15682b52ba629da192c0c52c3906c606286590f424aaa062c7a50cae46040628a8303622a3426d852f150106c6335896e818b19ac0628a8d0f3625b2062c0c50cb2110439583250cae14e40d88a42818b1e849c48a750cae189c53f80c50c2219642208a7d10da0bcc53b43258c5229d41b28611151a14fc32c918115161e14361834311520c943888a5d14f20fb419d92fc86872a2c3138a7f0c2222c2192ca8b0d861e1429f882911521c4453c816b151658e41a18a77064a0504ae843ed94f618a453a862707da29fa458c441111220e4ae18a7c87db19642209599108620e47d783a714f906c653d81d90c6e1e0c3d287a1150e2a2c9f983ed16be06c44ad8897005a160c44288b1296d33c62d98cf0a5e300bc97846718dfa19c2719ce332726089299ad335142954ceb269238a8d351dca3495d2aa632f845f45523967e293414c8b5aaa3f13841804ca186023284160551395722b6458994c914b554366248b2b189a305c2b3c78f0acd540e8158f570472413a198cac906622ba25d4d4d31752470aa80c403047254daa7cc34129eb09aca73802097c314d428e8be0a9431cfc3b054338b662442934c4c5178d058e13b816297db14746cf8beca01b180c27e930c9fe340341eb8ff0a01b49a41e6900ca7df400c94283cf24c141b61e7906c9cfb44647dd91d50eaa471a4d7c9af09b639f2063c0c7004d4e7639e8ab0a39347247df4ff5880a3fd2998c40524e134ae32082a8946b00b451a4a3389a634aa394c7411466478a106c67b0e521e02028c27300a208327d0d4331f411d3638e879d0e9916ee2dd83c09bef54dc11a840297572eac89c4403880652826dbd41327dd0c7e1cc8db6814b10fc0528df70385028e05181c30c0a0c7a96ac395294d496e9ce8d709aeb494c80783c924d5332692d8cc91ae9251e4a393309c07380c96a50d983e6018c0134df78a060fca3f2cbe30fca2f3a193c32709b137761e490d896c32d841354dd1aa0e09aa4aacddd1bee25546e842919b960a44721968e8f6b163c3da54e9a9d2419420b908ca9d3107420c924e8187043405284ff018519362e4864c9a2330f4688431b8396041c18d54d5989e14d45cb4da391ba368aa5dc8dd2976075c56954d3a386376488f54c598f2182c63e54bf9512182c54652df839e4b7aa5ec25d04d152ee46e8da316c952ce20591c2a5c73f8c11a913e969f1b0c5a75075a0f63cfa7c6c74d25c63e327ced0751fc50ade15b88f91f1608a47ce47d590aa1f52a09d4132ba952c620b900ea95b105c7e454a79fc610147ed54a19fc63f6c2048f5884230844a2d54819b8642626d1c1df1b454ae61f78506893b12742624b1ba5722c6a6cbc53b0a7e15046cb4bf5852a32ca539c509141929b6536852914e5283636b948117f614745fa4267a636099a071c1dd2966038a12dc32104b62832600c6c715352c1e5838c01160536e619694c8980314745864bf997f230042958db8960f14a42888b06a93708dc11d8f6898c30a1463054979ee2431c11c90969ceb03dc2528f3e9b6707fc2c3950280f71f04003807a81a3581c0688134846308c4ad743c5878a557a0d3ce8f034d1b5e2958db28637028c18d428f8cd60a3a317c62f0dad00562b880148c6319ac3184d1f85e2021216cc36105b1287e2ca8a1e932b180468f46718b2a19c22ecc4650bb1185604e89948c27184c30a87f6825f39d42b29360825304bc0948026893b06740b3816d0939525608788468d67076c359548f894e2ac216dc2db23613cee14e8aba92c3080c3db8960864f1dac1934db38a6a36ca5eacf3b17aa2f72a45cf6f23a526ae15289aa9b6f1f344068db6a8f72bac5278cc515953666a3d845f08923662a3dcaff088e2baa79dc51f0a6a355a266c6c3027a3cec2664bd58a3a2f52950d25d25414ec638b962d190139d673a816d276151be1098966a8db3eec88c91c72c7a4752a32c24501091eae2a787aaa8c3054421f51a180224682577c45708861164577410989a61344084498d931a116c22e8b10a8bf032421e545d8d8a04ecad553b584ae0a22385c70b17bd35d66b985cb1ae9473617e8084834f19aca9581a69f8347349da8fc080ef00bc03b545184c238ca48cca37048d04e609c891884c34d9413053aba756032c06783bc84c30984ad985612b29513e1b489351725510e26d9460a86f0cac6904db38a3e36caa19c22f04523e42931d4e724c52c2e21e8a07161550be6ac92952a3218d47db85669c2357d4a7349ed93da458c7088f968513240414452a1a542117c22d8ae284cf4b0c1335427815a2e3aa0ec78f0dd1506e151829519b9505e5d280ad1515504e11d82371f15502e6dd8d63054a2c4a9e2d45b08e14e969e293a515ca0a845645409a6ca0e6440654079a6235cc1528adca5af129496b53f995b6111c57253f1806200e47b453efa226470411c8fb4a7bb02c49e7c0b3004d4a6e10187b7253528de51b8f54a78b29f461882a5189540ee06c903aa7634d8473a856d14254e96151829f1a714bde5a2806f181909869b295b304c24bdc14453a18422091a9ced5511a614e6eae6911923aa08e47dd4cad8b921924a9d8e8097a7)) (q (ReplayFast.packedGroup 6 0x1fe4873880507e6140c1f8891d08560b5c531402b871e39640158f810762409c87c8415273211dc2b1855127c23ab44dd92a904a11056877841121f108ce1138084841f0f3c119402ba17600ac07090ef21ee43e432090a71366437c6e28250805743dc015902721f219041074251880a439a107c38f15ca0f5c1e7820f21de437c6e58a3d27c900ae87b90f90056437c20a840904a243ba1c7c38f204e0ec620e90f8871f429c27a90d7071e439c9ca83b11f0218dc87b86591366371486f44f5882e43e21d8c4f50762435a27ad0f909ea107481344f5a9a2158c87c804128ca4f8400b8e8f080a439c95491811d290ec61c983b121be016427a93e1204d13d620d90f88763429c86b946521ee18dc85d803b0b0e08dc0ff941527d909466e290e6846708e4027802f25e207f497a86ad1366075c3fc878d1e2e21d2107d0a721560944119820f21ae3714873838f880a43e2119c2330b4a013401781ff0ff21ebc03390df0d360f3c35689b30762350c3aa420f84661694026802f03fe1fe4402820f0ff61ec440087c10b0e0f5427a807915ea1efc3c6838e84a300bc87783d7215608cc2d28251217534267af906d2101340e0e4877f087d05e63d28178988b311429a852917c5311692b8d8a98472d2c14c8a5a8da716946d944918da612422eccd151576176464b4b57a33610fa53cc1f127091ca639491b68e9f105c8e843fb97b226ac53243e3a5823bdc3a792c1170a0b4c3db8203038e0da40e4877103760d9c02182cf19363b9c1f182fd239a137c38384e11a1229e498481270aa6308c5ab83fb025e15cc04e931b004e109c0324b57970a1edc7638c4516ae340a53cd2c1170a0b3c1f191cd0e0e342417e82d306ce29e4a274d098f6e37847728b571d610f8e1b4836d07c60d9c1b583010f6e080c76e82471b623d146844edd8e9e0f8c3bf81c90ee206ec2a9867708e23b7421f4ec79d96129c75f474fa5822e143a784171d8d1d3e167877105a61ddc3a783e306da0d9c793cd590a5204e2773c227010a24d21f1c77f0ee2195c7a18227272a0f8a76ec4612a0e065c13443e381523bdc5c289db0ffe22f416983e3082e3d3476e949f0aee1d041ff8ee71e4e065c23047598eb250349db4fcf897e51227e5c7870f2a0cd25eec35906ae0d2c5ee4b0bad26165433a89628d373e0458590de8d33144428e8c7c85d74eaca3a4107820e1a6434d82eb13991f1645f87c49dff50e44774edb8cce3bfa74cc79506be1b14a6389268d931b2416a86b50c55390e56e845d1ae1385655f830093fb12cc4fe4ab18482390a459d365277d21be2ca950e89ef0114a8a44878cce03dc37c88bd1562048434a878509ed0fee25c9360861b08e43b042b3861a0aca055ce092a3a38fca71886f1bc5001689480ab22da2d64903822d24121c9c00291ff16b2481c0559209235645b43fc8811100a08c41fd918d1f9647e2128c8b31db500168d580ab22da44a411492090b1a00143fc81852a4e47c496090bc800b38548fc8e99225248242c680ab22da08a4408880510ee18748fa8dc51cb6109c8f8918d007617dca85825120b6001400493250d3a13bc2d5855b098e121c26792029d33482474c841d20b53f2e9188fa18682384274cc0ab22da09cc8c68e1523f209949184b578b4a06143fd87b10ff220142c9822907aa3b5ca9688fa807f00fc3f940ab96b2481c8d580ab0c824822055d20916ae44a45ac9207015647d44d98fcb00825802055cb57015610148fc40ab80c602ac8d58dc523fe037c070905b1f96011403f4b57a25246ac5ac9207046e161c8f889db0ff61ec420093ed23f247d4206937723fd02ae0558fcb010a02ac11f8fca81572d6490380ab16ae47e470ac405241102ae5ac9129240e46ac3aa91f52b660f943fd87b1005e08dc90480ab0c82156457280ff0cb214a42358ae2978709c41544b5996b2416c20e920896b348249ca841723e1090e121808496af0f541e783d723e247d46e291fe9367161c11c83e5079e26ca585c58704720f3c02792f089970654265810a955338fc31b841f08e125fe16793328d5f0a945ab89268333326c4c381988c5b18b4b1a46a7850a09a22ebc35b0bae1d4a34dc027042e0b022ebc167155105a6585931a82cf1e740b4866b02ce4c2437e86a70d3625fa0b3d43f02ce2f0c2a8879d06b63a640ce937b014609a20b3c1690cd650fc5e185510f3a0d6c2eb80b3271206743a98c9d0b2a249422285b502ce1aba30ac615080a105c8dd46159262534a07fc58d01fd0ee62cb937e82d32f0c0b485d685730e6c1ce856116b10a46148880c82d350fc70a866b178615443ce930905720d6c74c80b3033a1d4430a81bf02d210fc1dc86b512b9390e2cb85e88cfb19f420b840521993856238943e95f72034721863315f6372a519ca3303952f0e169930896bf1e9c9c4470b8f221c2a0cfc19b059e067a53cc7710eee1d3a4bbc5950f0225dc7e74a7788d64b2253acfa122d128b61528465105125be121945a92db0a94326892692b701bcb0748b18cd203d45e1486d827a511241cc1d90d8639822ecc0bb0c320a742ec482983ae01c43c8949d29251e4e32588430f9e20e4ab480e888db11b43c995e688db31e43c68c7a87db13842364207ac9e081c70a43438da228b219dc6b7086901462d68050864b) (q (ReplayFast.packedGroup 6 0x22f440185a50b2207b41b5836d06ce15dc79f94e10e560cbc18089ad13ae584c3fa808904963a7a0e7c7b71cbe02fc761822d040e38dc01b81ff10021f643fc88770cce12ac3b0890902c3148496c40bf9cbe081c71b8591006e1edc2e18831143a1fe43ff880510ee22f405f8eaf29e63afc33380f709561d8476d848329c21e142438703123902fe72f82071c6e20c450e87ff117a20043ec87f910ee208440287b725b6376c02685c30b2200dc6e080f50cd23db41c38ebf09561d842c2890929b24b6476d94e10f0a058424381cf1d8e02fc30e43878f6e4b6c6ed804d1cbe081c71b8831143a1fe40b285970b2200dc1b4836d096a53b495d8e07001a0e1ca6e8ebb1d6e539c1c288bf1d3d20c60b294ef1269081e9608165840e02a40b24207970a0da41b68cd7040d05961f18164823703d408d482f899e545a3dad15b250e400c94292610c8226ca3bed0dd031241c239ad4230a71036e82880db23ad1cb606c80e1210518861b1953e8be710748344383818a2a22025c4b3070619a401680f503e222943be89fd13a21ed40a788490f0a20840258f6d2a5e0564763408f8b1219a401687b513fa274439a872d1092023c42545ad884e4c6a13fc04f0b5a08bc73c40c1a95a3f0a047c8a50efa073c410952f02b23db433480f503e212cc01c838301820c442fb87f700963b1c2cf88fc8097012c04787ac81831b141b1813b01ea07c401c8383106220cc417882711be06cc4558ee32a8e03042cf86390be609fc3104e0386f60ce2607d28b189d2c2607b8e02956b00cc01680391eb11246248857c9283303c55a8297153e25045474ab5956a25045844c0fa8360a541518c0e9d8f4d3c47395469d630a546598c87124232ba74eccb518820a5456c4e95853e4d1a726c1d31bfd386e07780268f6b1ed41aa4b1d963a299a6eece1b07a6377270dcf751ef122e62c488b90d2d0b9e1738e1a9c9713d484f802d1f21303e6078c911c1755c444b88df0f1e57243629305290d2c869869449096a01046f792a9281e460403f8b2108ed25764ae87509bc322f447a4d69883a1ab635690369847308c5b546ad8d5a104484046ad8d5a35a26d1c00325b91ab653c8dc520de368ca248f63009e24a4005839d0736423c843800f0022158c2b283f126b6107c2638de10d5a28726f0c7f90ffe1ebc45e8db38766156c47b4da3897a423c4688da3096a421a6d1c7ff117a39326b4d2c1204501ee01b8a1d29c201ec4004d43aa56589a53cc40514f2107483c4a79ab3629e496090e294f3453c9f294c124f212d4938873d0c5a147c7b7462d9c161d122c2c38914f107d60fa862c8af716149f64291819e0a42248c57b092132761b78330886b1e7421a4a778f4a29da143c287228905be0b7915698c352ec2a58da283ab075496f49f780b631823f2c19307c627da184d0290fc90b6618482d887eb07d41fa4749a63a38a23a3c7490e8d298e1f18e4a892315b4248421b83ea086a50ac45f089235a2354c6a927bd0cc650a82fd066126f62968a6686634d8c198879b14c6327414c89bd15d132769b183310f36330453189bd92a214a4b5c433194c62544b5c8331053226f42958bae937b298c4a896b906620a642eb852919810cc69b18a152846196c2208331157a26f464e85d715d1327653189512d720cb46a149bda6c6285453189512d72299c4de852d15d126f61ac8c9d0e750cc69b18a152846196c2208341137a299c1988e950e750cc653189512d720cc46a1d5572a4526f61a09363142a508c335816b137a195a4a8cdb312a2299c0b38ae91bc2350a4a8cdb314c60a645d7816712a126f62f085dd137936ce5318e9d053236cc28f8cb89d3b3a7428f8ae09d3b14d457a8ae89d2b0d2464e4d438a3a2b82531d363142a350c5318d370f4a05e474a8d3d06b2327274aca631a6e378472cc51d1a69298e2a5852b179e175c5318d3c9bc337841ab966d1bc236cc1ab8e589bc3285417e8de11592285417e934905e233bca9181d72cda10cc0898131130234c26f0cdb3142a4d24a9181d91bc2396629a8a669bc310cc089813115ba0bc44c08aaa9b670a6457a895192a233026a1c2fd14292bd61ac871e94c714a469b4951853214d45d783570a3a14bc65c8cb702da254251ec535175d25460f28e9c90eb010c0cb92ca89c74ca427146ad9ec6540c11a90368d371e343c38d908bd3073c0e881d3149516fe7f893ee8a0725442818f991f35140e7f7914289eb00bc01b8f7888a7114c3c787911a6d114e6c487971a75105669b84671a710ec65728cbd052a312a1c7d45b0b7e51d2128c02b09ea435a115c02f03fa23ec3fc84531d9d00ae128802b071e11dc92e90ee805700aca328f81214e08ac2cb839b256e00341c783b1009e437c2d983c109ba1792115c02b28ca3e042cb838f044e08ac2f490aa876300aca328f81272a409c1d892f3214d0ec61c780db08ee43ba128c02b0b2e4adc007800d214e4e54813839b28ca3e041c7825121f20ec41138fa30ff21ebc26d84e129b617946d8840921be1674873804f1e190ec6015859707360e3c27085ec84a343e40158597256e00341cd825121be16cc9aa4251a14e00ac2cb92b70022003c0069395204e0e6ca328f81071e39641e690ef09b6153c2a884e1139e17b42f28db1044e16d47d184092156) (ReplayFast.packedGroup 6 0x322c09f8b4096372a6465b8cd3145a2d02582c5c3066d2bee29a8c649457009c2498a2a95db1ad4351862a8f8738fc02787c295a32e6c62f8c3520be31922e0d37b0b822572560cae5161e295c57f8cc515a92ade7bf81891ec92ace1f2802f170d2aa60388c488113022459042e781120b9a43ac08910e9041e0448106899702242654977811225da538c08915f519c604486708b7702242dd4a6381123282106c08904190c6e044831a81a30224068410981120422523c08926e11d2604487488e8f02243a34a3381124ac24f7c08913dd0fd604483f4941f02247914a098112345a4f5c0891c51278e0448d288217022408548c78112231a2ffc0890bfd2656044899493c3022457649dd8112354a4ebc08919d1017e044805e93ab0224504439f81120e7a279c08909e5274604489ea939f02244f149cd811227824e5c08913b9272604489d4938b02244e749c38112273233cc0890cf126ee04489ca932302244e4495f811227124aac0891385234e04488d28cf7022433d4943811226ea49ac08912bd1bc604486f08f0302243c041cb8112072a47ec0891a5922fe0448a3291730d5c21948ab81121e6c38d89c28e33022433592eb0e321a82452c00f11d1212e0378b5a906b02240c7905503260e7a418c4452cb5027e044809f04c51fd60eb93ea8fdf0764a1a479383ba0a9430b80bd0f26249a3dbcd11187a30c237ac0890de9007e007801e8eff0ab4ae9477b8b0e4e0a3aec25504d10b8641f883b104e20b43ae82e08eef1a8c35a857c8ee307949b9942b279e06823a6d29b2d55007e00f93b48e9751bc4b246eba0c20c02126c13d04991a561a0826f27fe52f42be86a5057a3d6c9e582d489af3ed420b8fbe8387022421484270b5611bc91a84d709aa153c0e145ab884e16aa344d5f11ef90ec6a739460866f089c0428ab2860b089c1d882a32cf5094e182858d0e8617dc19b8835106e20443ff825300024b722e8c41707fe49b22c2c62728ea4a5a2afc55f218e16142ec90be8abf425c2c290bf2192170c2e88f71292e1a248628695202e3e8c20487f921861ebc6e2855f1552430234ac689218a425c2e88f71005e170ca4b90c90b0a42fc0ff87f90f5e4e642b184052186371498d8b7d21811a2620890c88abf17447b890970b0a42fc6e2855e8ba309bc04490c90b0a42fc2e894d1080a430c2b185c3164108c64088805046117662cb939904dd174686484112189161620b90c88abf26cc8604487815a2e5a1f1c6691c360ac21c6c667095637a21c3c1d7285a51121b6c3490e990dae6a6860b1a910da657e860b15f10c8612a8321037e3bfa1b3c089008a4b2a1aec21305110cbeaa0826e8497101420e907c840f315c52341cfa3aa168c8e341c98b1a161c8ef41c7abf611da0e0c73d0d2505960388a8082c7428496940bf8b2201ea044c1cf02ca1edc101836906da071c123939504d6539c0e787b70406071c17e8165048e4e542cb85c30cd60704135826f136e5aac124832903921774509836702ca1edc10181cf038e091c9ca96ab0376170c17e89b704d6092413783290392177431b82cf25260b4445d85970cd60db40448331017e127c3bb836b0ef612d4341857d0be2058c103824b065e01c46918df3071a22e2197cab912862c4a125c3290f6e0da41ae836b06da0d9c67d8d1917ba355c65a813b02b214f49e182770fdd081e044836d06ce308a0ddc5e91f8a2c6a0b1c7b70406073c12385c301120da41ae836b06da0d9c0b182070f0a06ec59e8b4d16a62d8c13c86c50e2214f46e641bb8f6e080c0e782470b8606ec22080bf01120dac1b683672aa23aa456084db169d081e044836d06ce32320b1c0bf0f6e080c0e782470b8606ec220822706ce0db40448331093e0da41ae836b02c625540388a7115ae2a8c55b8b051a4e566413b813b0a7a36f20b1c16507261edc0f6878502c6081c1bb957f107e1afc360886111be0f643758385123a1a2470e420786d60d9c2af8cf482c71edc1b4836d06ce250c9668abb15a2058c54941c986ce0db4044833106d20dac31a9519252a04e47e286c512861e1437683fb28e617620e3c1bb02ca1dfc0e48a39038e0f8c9cc8a631d5a158c238847706ae10cc986843e838f059451c81bb0efe1dc46e88d0329de195c23841bb838e1dc40dd8552838f02241b3836d0efe073c3b8865b2a320dac31a813b017e05943db82030eee07246ac84bd038e091c0338a390e9610f409c929d2c1d071e3bf87710cb605940e3877b0b2e1c1ca1985e4839f02241b3836d06a2298c0b287770efe1dc432b826b0b2e204c0078707141d02fe044836d06ce073c1a880bf02ca1edc1019449048d073e62a80bfa6820592044c7b71cbe022411688311d8502260448ecb02ca0e8405f81cf0dbe1edc101836b06ce091c18041cf81123b2c0e78164817f02247658165017e073e16884f704dd02fe3db8ec30b4a397c2c382071c6e022476582c71d5e00dc0ff87fb0f6217443fc880501ea05941018367074253043808ddb048e381c0268ed7132230fc54588bf2685022672f82071c6e00dc3db8591017e3b0c11681ff0ffe22f40e78ebf29e63abc334808909621a52044c2071c6e12c436f82071c6e1edc72f80bf1d8608b401b81ff0ff220840e78ebf29e63abc7b6952f0cd203d40b284b50ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc0ae891b008600fc2a0853f009e538c1d98f010b3a24942ca86fd0ce2179427684e921e615440a28874848700fc1668ed2800f057401f8f091c81000e2508003109221443d78877100657dc2c54003807e150429e853f048657dc1de848108fe000c00385570ab60e5c1d983c910ba200c4298dcf059a377a429c853007e0214166822713b6398a121c88110f2200c42a82430b172e1448a858b28ca1f4e729951b1d2d162e48a83ad1bae162c6f883c70755162e01f85950dfa4dfc6fa8dd3044e00ec4a9424390f2215448a83ad1102200c01f8089048637c46eb85950dfa4dfc6fa82270b16549c6e94243811221e442a88811006090c73d80850b26089ca934243922a090c20b8e9a8f5312a4afb46f1878e3d1a316c5410a7a14fc29d8dab08d63652230c5ff07e10576230841902b9118601f892908c2057229bc4a52bed12ee2ca86530de225542f5446982da07940cd4461883a3c121d5c3ab01da37c21dec66f01fa27620aec03f1c4e105c0ae439f925200fa0aec9291c1902261e38c091e9100fe2a0853d12160ef401f808908c237f40ae9341289238047118dc907ca1fe43d788771c7e384c1ce839b001a15841e08745099e387a0aec3bd011200fc62b83bd011211846fe890b0a7a2432044c03f0976057401f93950a7e4f9425a8089073e11a479e8f411cee10141f28f250fa61fe2234c90b2c56220440184691cfe0f947a344699216199c01f815d0a7a14fcb0b84051cf639c43d48dc51cd90e7e044803f02ba4f9425a8461272a242c29e853f1cae394c7278667080a1ea47248dc51c89022601f93e5096a1184485853d0a76022472b8e4f2c561cf4202887b073e3922044c03f27ca11a4044803f27ca12d4485853d0a7639dc73f962b0e7a101443d8e71073f223c6f7817b0a6d022601f93e5096a242c1cf80891e810e7e01b839f02f63ab2044c15d007e4f9425a93990ac64e5448584052c2e02247924469807e242c29e862d1bd91186960803e81db150429f8468807f05741de890b007e03b442d8e0d1e0a12c42518e411dfa39a423087f9267911863d78461111b10147784461820a118461a89611dda2454746485b81da12b448540ed81da315442d8ca1082e2244485853d0a7611840bd81971dd21d0429b8b8704f5216e076803f1216214c4468c8d10ee216cb15815d082e3d0461a889187fe3ca2446c0ed12161fe44688ca090b7105c78c4853882e395a076c3bd121614f429d8e0d1e0a1cf42028ef101da1fe4446853702f611844898e4081db0ef4706890b1e0a1014778873d0a7a14ec429853702f6118472080ed122e2352429c90b1e0a00fc4488803193103b648588772c563bf43d7815d1e0a1014778803f1c8203b461a8eec81db150429f804f1b6500fe33583bd121614f429d885b1c1a3c146f2873d007e101477881a702f603b429b8e41122e2242076c53d0a7605ec0c781930a6e250c446885310ee0254b1580ed1df900fe42d8de5077a383448584b10946390401f8efc90b7242c256885a807f519c01f87e580aa014c3f2485b98aa216c20b8df5082e308ca328f46984700f44858039082e308ca088f1890b7216c6548cb70076328265bc90b082e308c72b8df50cee3c62654c4171e8d216e42d8ca1882e39fa42dc4171cae37d4a33824300b23a6c78c827b10b6245264cd33d1cd132361e483ad25ce27f262ac3bd082e389a5c0c4171be9025604e809b0129245e401891391a239a2316c62d1ba524363168e008977127c9f2415d921e057420b891a82bb242c1de8913008a12ec0ae839d0a7a245c3168c54897712fc00584bb12190ef61de841d121d12ee25d91ea922b150429f89148fa71ebc6e294e31e250ef620e890b08323c141de84b12582395a1dec4191e0a0ef478c8dc5080e3ca21dec3bd1e8e1064782890b0a824b0472b8e7f006606241cf8f41096a51245c08df4877b106478292bd1cae00cc0c492bd1cae242c4cf8f41073f1f4cb1540c3899e109c1de8d97018615441cf40959d4a02547784c8b9e020f3c6f24c57896a387a62ac4b5121930d626785aa98470f1c1aa8c09a5ce0eaa5c3c80311212e161e383aa9343268461d8295195d242e4858f4e875b150429f804f07920eb25bec23503f9242e485841d1c59242e20b8f0b12161014797490b92164e547a58dc51e3a3a0c7668641136637e49cc856301112d0630286f4964355848a0499194f24a0a40bc77508524eda3cccfe9001635120b5c799077626440b58816813f027c1354ac583ba4d2a1d8c80d07612a663d286568f330e7c1de46e58dca1e6454c82fb225d2a6617e86e48f331b943cc82fb19511e6654c8b4103ae1b943cc8373107e1f7c5628b2115311e6654c879916434ba466747998f3220fc3ef8a9916821b94562ccb710da137c666479986520dbc54c8b4103ae1b941bd93010f16333c66a8ac50e3a1e624c5c98b29252c6ea11865a8dcb334c54c8cb71636330c5a081d716fa33443c686e5145a30245908ca896fb13b483084ed19a632dc54c8b1b1986113c5a08ca9105244bc3c881790b864b341788c8a96c70d64879873a96372c6c2764ac599523264562832d02ce335258dcb1b14ee33425a7c7a50cb52c6e65b8a99163632a45a78c0900e60a8c31b85ed19a617241198fbc969f334c590ca9905ea) (ReplayFast.packedGroup 6 0xe4658d865b2cc20e42192c5d106491bc680383c924c91b2e29a80fe8cef451c89f83c91f2919c62f185e12a5118b674393e08c431bf4306c26b0bba16544cd893d0042508c32989bb26d5182678f91188bdf26ac5a1458b8c120a7c5fa457b846a08bc849455b828e11ba2a0c9c71fbd14fe53884708a7b15440f4453b880e107493945378e2a088227bc0bb1589012e21683ba8003000402544f380021882271c0011b99023e000808e8997000474c43f780020fda16cc00105b1129600085ee83df00040f740f1800203c224ac0012995120600087e888c3000445341b3800206ca225c0010f710f9e00087ec877b00043b343ad800222a21d5c00111450e7e25790b886b70d6c77c911286b700ec01b90b085cf0b9ca5991d685cf105c20891bc859b4464859948b23b10b2e96b90b484bf390c22a845915ed090e0b683f880bf0b9c02f89d083233994237410d85c6087a01fc405000e16cc329803f0042165c95e89291026267c006935908d6043420e9030821b043439e824a821b19ac5148a2f0dae107412590771ede407201fc007272a46ec89b803f044e08d404294a6807f00fc00393950b661944329866b0c6e163408681fd01fe1ffc2ae85f1232222f41328157030a48fc47a964d093e48e426784e2830b16544dd857c82bb0644265410d805e00dca5386770cf900fe00393950b661cac306852f0a6a1cf43a1923f02ae249433882cb044e130425b913723ce433491c80fd1e7d001e3298cf1084e005c0ba84d508c1000601f815d021a165400085b3000e13dc37e891b0bca194c3288f050cd626ec2be84051de217fc061c4d50b55001e003810d000200fc2ca85b30dfa1794335815d0186194c32889bb0afa061451485fd19e2503c006825e830b0434000803f0b2a16cc37e85e5124a1944329866b02ba14f429d862d09aa25dc26d8dc71afe2e0c581807117010006000810d1e3205749ca84171dd90436000815d007e04340c294c11dd90616000810d007e06141698e44830b00040868e6d1e2a06142578a0283e712dc417410d830a00fc0f98701073e246c7808e6905a639040618efd0a6e572c44040c3807e19d425b84cf105e030c24a8019021a4e8c7d583c083e732a401f82d30e020614166835b048612840f9435b830a0f547278e77095e4a4476042cd875a00fa0c2c2cd06b62e041d58184875b12dc26784e8830b06140ae803d000200fc4838e6d1e261c04119803b096e0214aa4807f09da13a4748804900a615442a78eb90212006c138877a830b000401f83ab1cda55241698e911c8a3ae43d48ea703090eae6e3815c86b700040ae8f151b8e37c2166c00102ba00fc16683a11b8e3bb2166c15d007e53046f2424389524cdc47941f3807e23cc4248877077a0b1c71d41a7802e19ac9e5809580c20064021818f032627ba044c7e528cd000e08289612795000601f81f30112000c25b8001012a0f245c0815d007e00f4a9a83ad0169025604a839f1de210147824001811200041cf8242800302541cf81a71de20b3442e8857100621a400041a7811202541e38a78812b000c04481f3012a069c1ad83c7079237c21adc39f1915069e01f84b70ce219d40ae8429075a0d64a95849b0e921c7c3298476812b05740f9803f000612dc044839f034e0eb404a82438de23c1204ac15d013a00fc1cf85410a7e105c1198eb5012a3a34b0485db1d4a0994076c2c723c1025667b815c81130224001c003073e3bf420b8f408003150429e85f507ce0004734824325b902261cf80891e0a22340ae900d007e12dc0f9839f01120d6c6f280ed10ae21a40ae87af115a3c1475a96991e0219c404a83ab2c12112c19843ab807e07cc0ae842909e60e7c044835b1bca03b43d788ad1e0a5a647808595075616d432985e4875700fc0f9815d085213cc33a87810e2a134417486dc86b707cc0ae9535007a00fc25b8675016a0d6c2a893e12342587c4a1435b86b600fc25b853b1ae214bc6c5435b82ba00f4a9a80b50a7a14ec1ad81671afe1b2c23b4089807e12dc0f9815d075600f4a9a80b501120eb62eb8670811302241d582331cf6276c6ec87f90f5e245425787d2875702242bd83ad0756217440184a4875b00fc25b855b09da00fc25b84810ab653ac2bd81f3073e05742a7816717020eb442e880313b619aca958b0b0e9256122bdc03f096e12042ad94eb074a150429e853b044e15ec49285ed115635fc48f8d648af702246f88e7b046a3b122adc701007d12964ed8e7a811302245c287af115a168c240803f096e19d40f983a502ba00f4119866b0949022601f855b05a602222adcb850f5e212442e880311e60f942ad84af1c61156e169803e8113373c2578088894b15ec9a886370dbe11dc23894eb02ce25ac73280b48903120401f8595195112065c2885d1006120413d8e7e89032e1442e88030802120413d8e70890300fc2b184b70cea07cc0ae8429261a4c6c27e84ff085613cc45f855109d907ce1cf891b000f105c487400382ba000c0228f37007d000e001803f000e390426081f2800f001c00195f710f2215448a8e8d059a00fc1d9c5950dfa54a2166c9151d1a15047808e3f2a923792003c003093e07cc25280068487163478241f38006057412183bd10f221ec42a8869122a025474681f32a3637920f9c9151d1a)) (q (ReplayFast.packedGroup 6 0x1074004902d20d2549c25887450e7a1ffc2d388bd0ef5048e01580050c410476002802b048a17842f185dd0cd6470c7f190672846008406c893d0ca600243069320801309ac9b586790ba1001600382c9000a19ac00493210056251c92984b1227e089c0b0924b2a4e1fe4402811d048a3f8c2f181230ca61e94922948301c22c1a091c02b048245e4929913f0bc6508c08985e10bba19ac4ee857d024636a43c085ff0c0a48f478d9196824700ac1228fe30bc6177411384db0a0248cc13f891d232e0b5c4ca411d805609147f185e3284617842ee866b09d213b426884cf09a61e94120923313921e048bc827f0afa18148cb40518f4a092a004c0070056001489f80370592178ca118227007e0b1c24f84b723de41ec92594c30ff2200443b87d9049e147c09140058bc60b24a118005007e12dc11385dd000a002400380370bc60b24a11803f093e1634a9388010fb200ac2f0866b0c6e01443528123059615f2028c2c720f500fe36582d121e5002600282410592178ca118007022600ac12285e10bba089c33586371f16561487f8411005a0274b0491390ca600fc0c289bb226a17c4303910904fe1134028880b101200243ec887f103e386464e80710fa64d742b9811d0aae14d430747d38cd645bc25b85d72a56092a2b9c11322764d74484851f0239001612082c90bc6508c0038113005609142f085dd0cd64c844a380051b863e2cac2914121fe1044016873d2272194c01f91350c1e15cc4ee8679261a2bf46bb913b09de01c4584460f8cd618dc2be936b0be2442430788b504fd001601582c90bc6508c00381130bc21774002849f13e61f4c3d28e548fa7127c335824b2a56043cb0640058fd200ac4a38007044e1cf43e985351e7e03d416180048fd3001c113802b128e549c3ff88bd006e09042f085dd0cd618dc07f855d0be217d42fb86970afa48fc8cc809d2c12099470882bd23c11dee07f855d0be21a5c0fb8b588d97178c6aa8a32859717c436542c9800e00ac2f085e3044e18dc88991c30b1a0b2c164802b000e044c1ad91c32226089c31b872b21e603fc13285f723110b26164818b05a246b2165d1130b1a044c1ad81fd0ffe22f434191c48593444c089916f058e0b2c83a4007800e00ac84c913f2a8a10748168749059e29dc3964007805609142f085e30bba19ac16487a514ee001c33882d3128e1dec8e18fe324a645e4a1189a70ffe22f416792132c9a492c25c87e5820a092a3bdc77b1a251f4e39e874324291dee1138637059e1dec7da8729005e101407f94fd23751dee4a382270cd618dca11872d241a529c01781fd0ffe22f43bd85f10bea15f491f86792a651dee3a180fe8e5b4b0c134400780560b2453b87a5048a178c11390b11ee6435458d802f0b1a19f400381fd2586432c3fc90ad100a09fc33890a8859300ac396874921aa00ac122872d0e923dcc01782c90cfa178ca1185e10bba089c33586370822433c329846f0ef615f43e2c9dd09d91dee2f883e901fe1cac3a18a0d06ae42fa3a4c5e309da0b3c9ff915e859300ac12285e3044e42c48e18fb50b1a00bc27584ed03fa0b4c263849f09721fe43ff91c5237e21dc45e94d92c9a469416491ac8e5b00ac4cd802b0bc2178c2ee9423004224f4329846f0ce2516c2758fb304d51c3620091168a7700bc4b8450194ee5592189d2252442058489640db8e5a036a0b0c03702c109f6801873d2001092e3a489eb139a284c268850080d740e4812909125260584844402ba57a09142f085dd044e19ac40993952682267c4949293093e4c84189806b049609f413585d10a7609ac2e8802b080e1074045d15102c24392015c389005603dc0c4841d080e49ec6e2926b009e17448d1808b0f89174633592c3073229dc2fe87b884fb089c12292bd10264e544cf89292682127c035824b06261944329866b26424a4c1c985e10bc6177431b870d0ba2424401f827c8ba317443bd90388e1b408481a870d211509f633593212682127c9ca85e10bba089c31b877b20a641cc202907d0482410413e90430d2a38423bdc73d0b1210142e89011206209ac43e92c314ee1dea2e8c1610ba101ae949806b1eca3d847b38a1b1ea501ae035841d200d092e18986510ca64d0424f9395257a091494989290bc21774113824b00561f4c84a80d920211f4e2e880d9083a42e22e8c59103fa1ffc45e866b0c6e409439e80ff0aee17c42e8901484970c4c4949341093e4e5495e82452526267c1c985e3044e18dc3e987e50fd24244829803f0b1a41cca93824b0ff20904402904104fe410c1cc94b51c211fa606c8189179a582c8ee47e5a07644823e9c2270e8a1f4c07b86670fca40e439e858910fa23dc28f8b8911991f9606c8189223e1cf42c4887c8fa7446c06c90348e8b058438680d9083a476a386ca1d0ffe22f484486838e7a23dc2ae80fe82c3287440087d90ff221dc3b081610e890c4e95e9395133e24a4409800f0d0651e4513866b264217842f185dd06261ee43d28b1b118e0ff2189d2bd272a267c4948813001e1a0ca3c8a270cd609142f0870d0f4a248c32d8623062625a2386cd671c2e0ff4386954a8d0751e4513866b264217842ee862714ee57cc506945307d215f4341824128b60c4a3dccb07281e1ea6536877b8a5614d4586476780a6042a2e8c67b0af9) (q (ReplayFast.packedGroup 6 0x1cf40fe87ff117a1a5c349855d0d7e19940e084052435070637182390e7a565c20286390c82172479090e1075602fc0c5883b029e380a097c38b21d24a047988ffd24fa1cf41f2823910021ffc3fe87d9117a20dc45b88f7038215dc2ae86bf0cca1b8c8fd82c30626062cacb8339023e18e4320812f11fd0e2e27a93990ac615fc3108251250a400c07b823903fa3cfc3fc818b10ee4894161838b0d1e242493784ef2619188627a873d0c423de418690ea8c434e6c0b043ad91120eb230ac9af08dd0cfe25a8411067e183e202841d20ee371483f433f925217fc25f849f082235a4202841d0c1e185419f90311b8a40ca19fc33f02c118568428dc520f9183e80f8dc520390cfe19f82392b663d7c2138f5c8c1b53442b094f68c0b4bec8b8443b8eda10ea2ffc5970b66204c2f2800d09ba536a2fec49f096a12fc2f583d725124a3c0b090f48be324a494385f1093e12d425f927f02c243b22f8c39b073a002c2b0800d1d1249fa2f5d0071efe058480745e58bd600142f245e3808a277a2f0c8cd11aa204440192dd229623848854025804a2dec2248a568bbb51d493145d18b5a1cf42ddd13102c2489a2d6c7410abd16ae2cb9691277217922d3c03d04dd15ee0ac81b310660c422b9cb150a6a2ce22adc1bf12f1155e36689a48a032ce43058b3489ef02ec0759387283d12ee2d984848943007cb04448590de0014492444d800a12ea1fac44b0ba902960df80a487df29e4a4c43978af63da41148f6a8723526c3444315800a1962165c9750de90b266268c31172e29f46218791015a02f4562427fa38610148dd425b9342288c543424f8b0608e403d424b94de2c4456a8ae514ae399c57f41f78b22199cb2684f1119a235443b88031b4612120e1c005048d069e2e48a7c82d714a4638412f908a0ef2030c2fd00c1048e74780550ecd01863d0870700c2138498b406180c24b040308d430cd650c482a82d325360b1438380850f422ffc0b584e508d6048c4b48a988247291cb30812e812b205c523408986820af416a406185f61c1c3d086570c4e15e400a93a7066e03149f287012cc202140308089266a0cc49528071294d02266a5861480c31e8402e80610112064c0c789d50eea048a044c05d0f42018408780430cd63a3c05a8d430fe6026c04c84dd22e6141c5078341058a096a030c66b0d9e022404a8e8e80bb01743d084e1038e0182091c7a100c31c1c32b405d8e0e1e8402e8e6b0cad0176030805d1d1e042c091418580c601642ad412380c601643d087010ea6048c0b5c4df0ab5048e272855108d610cc0b5411d8cd6258c390410f8bfe16b2044c7730da216ea028c053087d00fe65d84f715c500c63c085fd13c500ae918826880131cf407f400781123ab2002c5e30056001c3068051000a043c00382c7006202a401582450bba089c08e803f093e12dc6ec8123144e51e432d87190f4a102c3dc8009200247f403892ac82470014113849f1bb2001c25b89db0ff221dc018802b048a17742208009030a140423784270b260ffc8fb812324e506162c98e730de2048e07a824f0a3e3cfa08ec5e30eda19443138390821f01441208007000a00ac12285e30bba19ac88f9423081656148ac809d2c12194c0c285ff018619dc17c833080630b4c003c0310bc600ac00280070246508c2f085dd0cd6105c20584192b0a456408e9038806309140158005000e048c4a38a77021e0e9420b958522ca3e5433b92c3095a00c488683971092201413f86712209048e20b911e821f00ac53b87a5000a17842ee84172b0a451c08783ba823b194c3a487c50afa36a42ff410f89aa4d6400b88c6800f001c028c4170009001e0038227000a276c3ff88bd0ff221dc08784ad083237642058009058a0142004c005005609142f085dd204a19f44da90ed013a16ac21386530011014600283ff081612b401582450bc2178c2ee8123023a01443288627261e567a08ed0890e9229dc08e4123ac9a048c127851d0aed048e16791e4823b49cc167872c80a319ac25c810500a213b2087c0070056251c00282450bc2178c2ee82270cd6478c12894230ce2461c087849f094213b494687a50fc9043e8078dd908321d6c6ba83ff21224a1c0d38cf124f5001e113800513b61ffc45e88010fb200ac12285dd095e3764003840b08320ffc0878d75250e424493d8427186a02741f781b50239043e1ff840b02c2043c8fb91fd240230d4739410f913a14d42bb40078bc2178c2ee800709da1e94091866b021e07dc311824a82470014113802b095e0ffc20c85e3000e13b453b87a509d2376408982450bc21774335806b072219442a8867b0afa04740b09273013a0fd41f785ff04d21b6c18a411d9aea49ecb3281c28013135446340078226001401585e10bba089c24f84c51bb207dc08e8007000a102c1ff8008823b17842ee802b098a07dc3118681021e178c33587a509b6510c2fe878105ca3caa004c66b264200ac12285e309d6520c6d484cf160e567c03886530bfe3fe2003c005044e127c0158113098a276c40087d90cd64c8408f800709b6122436b40078056044c26285e10bc617743358e6f0bfa07dc31184eb0f4a1a543c082e529e1001601580051336047400382450056001455a85e10bc61774113866b0c6e508c010893d0ca6048c99089471032) (ReplayFast.packedGroup 6 0x2c05a814502f64f9424f84b5097e137426c9399297216f42bf856308ee4a84035946d1c960d5c3da80cd01ae05840e0808a80d7196405a85d7098e091c335930d140e0fc4a3a806b12be38cc0ca801b0e522634a36406b842e19b427e8a2a80cb017c33580451e6e4e54005806500d637bca9580b51d1e026404b82cf27ca127c25a84db02e203c41c594ab029503c6113835900ba3dec6a285030b7e1cf420884f50ec101ae1ab80658bc6079402f866b008a3cdc9ca92c12732091c4bd8b190aca270408382d480bf011479b800b25824f949cc856301e2138402f85e3268a25ec58c81e517d650ac4e0806480bf0d5c9f280f109c2136c9cc857f0ac212d424f92c10cd6011479b9395001609946f780b51d1e026404b817100be01ac19b956b04420e2c148939b1b360fbc2e785cb142a2b92035c0b50132025c3358e8f02e2017ca95826500d609c4148896708e2081c80d8e4b29aa17847bd8d45273a16fa035c05f02d210e421f84410716406c09b806b02d62a0ca5f838315160d2c36188ed195905ae194834b06a23eb4038894917a905a6238820728ae0d441ac82c91f5a3eec0388e7c80bf02a48c094b90cb2197449192eb0882154402f8337018a0ca41a5816917aa320c98c8c1282d314d428e8b9e81e34f9425a866b008a3cdc9ca800b01e20d5c6f780b51d1e05c40b493170cb21db40c8416988ee4a849cd916b02bb1a640b58c7681e34e642b193e5096a127c96080451e6e4e5400585e312f603c4a5c93170f422442078c75308ee4a840788e4b27360572032c66b1386009c134806501963d120aec0cd06261a645128c76825f1ca416640f1a81e4d9c3ba816881af456c84f9159225a2c8c8aa40cda1da094484f855f294243a205fd64118fa14bc62f406b8a0e017602e851f2a6101765f08d84801728e400580bf00d604bc02e80cd293208dc67c40cd825e01ac05f800b00ba196495085f080bb196495091588017017400593990ac255ec2bf93e5093e01ac96081f7025e24a46e38615085e10b4078836701ae0944915818b0199042e0c58f7e81e305ec0ae80cd01af03c489892291faa08e406b40f181e243d48528f7f0b5a00bc18640f181e228ec7ca40f1806e3bea066d00f22ca4a3c12882392c1502fe00593990ac255ec2b193e509b626bc1e080cd017e154474789c102ba09a49d58f4481af16ec2af40bf935e002c9cc856127ca136c1e080cd002e55ec2b18045258202d408581e50866154c986843a80bb002c9cc857f0ac24f9424f804500d64b040fb812f12524a348ae90f1251200dc02e84db1b9618341e0918317ae401c0248017143a1fe44028e2503da49fc2fe80bf25ea2c5c05a814f01ae05ec0788f3e83db002c0fb812f27ca017426d8dcb230601ac944860d200e4574494928d258243c45eb8a1d0ff2201471282d7135e4e642b083c1019a1384abd85651b8a10b42a7855114123a3c0ae875326ce270440a405d83ee04bc04581f7025e002c96090f122ba01ac94493990ad215fc9f2849f008a28e480382390572189c02e95fd25c21e840f6405d801604bc0fb915d00d64a249f28a39200e08e415c862712524b0487893990ad215fc2b0849f008a3714217805d03da005c04c817109de1d4c19fc0b1141907b605a817b1e7e03bc54b802681174a8423b927e806b1164198400b83ee04bc005803480d717fc9a04035a112104c93f8dc5080e49ca005c1f7025e24a4005849f097e17fc01a8dcb0c1a2f5c949806b011642947ca9165220a199c0f6804d067e45446e2841322b10cfe07b8389011a1ecc347408b801612fc24f812f125200d430681f70bfe372c5eb806b2526022c2f542b9825e26bc30a8d670be1022e00585ff097e127c09789290826101c2f88dc5011500d600585ff097e127c0fb812f1252131c01a833f057242347b2823900d50ae6494812f0016127c25f85ff098e00d419f9293057211fc203808ba4ee49ec11c808a88ff24a4097800b093e12fc26380350bfe0cfc15c8dc508264a0c11c85f085733dfc15c900e867f40e48529165057303dc333848311021f6c4ff40358016131c2ff84bf093e04bc49494d1008201640428569044e0ae401a9039214a00cc209840722b2371404542b9a122104c20392871b8a49ea01ac22702c2199c87a9025006a0ae43fc8877090611fc07784f1004e022c053826a8573224c85c41f7899e12d415c412f9472104409793e500160e6c2b0839d001a0f04267860e825f1044494812f03ee456c6e2840522a507de25a833f025e07dc9cc85612af615fc25f84110c423714b198577021637ba310c12f08221884202914a8c430cfc9cc85612af618842ff861502ba10bc21683668c4312d419f812f03ee4e642bf84bf080a3e3c84e8a3b225515de725909f1df644b20fbc41122aa3714202914c825f0cfc9cc85612af617fc25f84b5093e1044494812f0c2a10bc21681f702ba0d9e27781b506cd13beabd815d0396154423b853903d10e2e0e5837d0a7907de49484bf05aa24a4208849f096a12fc2ff833f273204bc6e2857f071613bc2bb855f2c9a07dc46a8f7710064cf22bbc0371df605841139327155d13be6e293990afe094407b840524f23fec90f823921f50e2e24f81c18382101493a41c19fea4cc41f287ff0ffa20dc45b8239005e)))) (q (q (ReplayFast.packedGroup 6 0x139c9a28ee081ef017c7dd91d522320f943fd87b110021f043fc87af0b0e00bc0f5939b015e11e475e91c7039e39f41c283cf1c1238fca8e87f701561b84371861b0bea17e425240f381ee017c9cd80f3216603dc0908047015e12e408282d3059e476409a91b10bae0644632412180be4c0a07bc0f3030e42ca079c0af01e61c1c07b85b3099e0eec2758a770bd903de02f8fbb024203cc38380af030212d41dc8a7502ca2dba079c05f1f7604840a7814d015e11e475e91d5223203dc10b86f9238e073c1e783e51cfa260c3fc87af29c638fca5280bd110e222c95983e701e603a210bc217234e02bc26791d500be446407b8587117a4c0c25a84e90dbe1c04a6791d8842f02bc267805f093212d4981412180be3eec01680f70df2048407a91a7023e062c16191b083ef0f3c12740f7909a1ffc057805f1f76446407b91d9096e19d40fb859907ca475437e95150bda1aec008848511562efa0fbc05f1f7646f447989b903ee475207bd119109a1ffc02f8fbb005a02bc50e939b14ea1c1c1dc91bd06aa143c49d40af815e03dc8ec84bd05cd03de057805f01ee446417384bf2166287411381f1a73629d438383b881ef4464173859100be3eec01787ff117a20043ec87f910ee474c33380af093e12fca8490b2815f474c02f8fbb015e47643339119005e16440f890b301ee12ac6ea81f12166446405791d900be2874113939b14ea1c1c1dc82e683e3017c7dd9119030e47541f2818723aa02bc8ec91d300be3eec400884f25823b548de4187a57a0b9a057c21723a6017c7dd82d3216600b425480f7237a16649a082d107460b1c8ea904d030e469c88c939b07ca07c43eb85870ff2200419987c706060b6c05791cf2586539c0059474842f017c10b8a7507664e6a10bc2172166130c10391bc842f474c10391bd042e4d048ea4217840e46f488c8599058e469c337805f1f760f942c387f92c1621dc0c393970d1e473a103d1190726017c6ec930303ef12ec49d405f85ce0104afc80412b4e08cc0e083a100bd07060e084bf05cd07060e091eb237907b624392f483830e4c173419581ea43ea0c8c73f23ad061e826818705a246c20c0c93b1ab505ce2d985e482e3525416a416b95ce36341528d3a82d300ec9f84039807200dcaad412fa35e46b420091b4822f15ac2b185e4820f076c3c7854d112e2214a5b87df0d864ef41e7955881e325542f240db914a4ada06bc7910f1636ea050c597256e003c9ca87072a5202849e284770bb209ac18c854f138902862ec85970e0e17943298955000a16c4a9492b7001e0e6c9ca82c304d60c64a2d8ec908de1b9ca8f408b810a4124a77904f20564144113823f207a0e84829808b208a19a40508fcf20250286a828a1c8117414439e902b055a0b148098a1d0ffe22f404584b10142172434940a1a05628743ff88bd006e1a0c828408b943a1fe4402891d0ffe22f43d780371c0a1b4c2a1863d0c721b8497c814129be209c230866511ed017600994492682002c494839d0f320e6c2df80110aca3dec9ad849b0cb2497426f8435004a0174345845908ae2c3a02ec45906d1009622c84571621004e25a8013004a01746b384db09c2515c9fa87a5036a022c0508459088651ec57840a19ace512c05081bb019a035c56d8ae115ce2b7c52687911bfe1b0c09e84f9287a2a5206bc44917be147c6b240a1812e0282066cd2f08922b22050c0a115c22ba42908a66814311245ef8d650a4235b204bc45908862bc45658aeb149e2bcc7338a6881174ae4284800f0eea204c32a405d804a12d40058627123e10f40df805d02e64c2c32c81bf0a121dcc0e2866b0016177c488406595d226f4571405d80160094313843d140a02842b585630c06017437a85e480bb196401240358a6e0cda012d2a1004a515c27084db0026002c0dd8035083e51d402e80651582299c5738a4d15be2b243c6813d06f6108441f81170fbe221446f93bd296e58842e587c280cb117c69c8cbd16ea35ec5f2835f2cfa0dec05d813d1086058c0c081b280bb116422b8ac0806b515c27084db00262bbc50a8adb088e2b02009c013004b12fc02295f2802701742cb8025000a004c6b38a0b1352311422c87a88027017401280051026004c2cb800b09c2515c9fa891f26fe11140dc92c712c6254401a89a908862bcc29a8a68804b0174409800f008a53bc2e184bf096a002c95084db09c2515c6d8806507e616ac208892b1b3600946cc826f0efa2adc361832901b60f347594065a96a019202ec4b5008a002c02e94b50116019604b80651c2d025e283937d0a09022e25a94b5008a002c6b380658bba09aa02ec659254212f426d84e128ae45ac32c805d08b2115c1258b0e80bf474c8ec911902c242ca022c06500be0114749406580ca4e5402f865900c252e49cc8563289212d47e780452a92562c8d0862d02462f6c275806b84d2485c218406580be4e642b28563289212d47e780451e6e002ca9a958b2342014c02a812304d201940f2843312862704986921707621bcc4be40658bae05ec9508477025e559c68f82d505821b34793405f80d6017c032958c80d74e5402f8065001601ac04594ab05ee3fda045d3e5013a026400b9395048e011479b84b50a0e4e642b08225291a406c19f406b898e4e5402f824700ca089c33580451e6e) (ReplayFast.packedGroup 6 0x41c0fb823b1fa614c41b38c5e86874874594423b83ee14c428f823a85db1adc21a423b95ea31746238a85015a2cc403882ed28ae138426d8c39061a319c11d8fb085db2a1462382ed08d631cc1a1906118710d0e5988a2d09c20c32176ca85188e2cc4629886709b6319a11dc329065650a461341f7820e2e844c48b9b0a2e2bd45cf41db83ae0c340ed95dd174611ac5cc41db8f1a18dc0eb80710a924b42083c52b1fd63f5c38d8b1503b61aa4186878f119e2e8c22d95c5112e218446f8b970a9207dc0839547082e2e745c883d909124f8a0fbcba3061a15244ac41c385d62e620cbc4db1739064e67c823b046e3e520c7c80d126e10fa093ca1907310416001897e812b4bbc9df4031944e0bb2001c003026200c404a944b09ce1c1c015409580c213a2018c131000613a43808707008a166c05886f70e0a010c09882c50006065c64d8193020a154c2388127253620d40648031012a125a082c13100061392018d19b16ae0f84018402b80c21962001c0070326063c0cb8c9b130e072c0588043068612e40828003058a24040fb84df2c8a1bec0e1824722f609a4015875926d107de2768e5505f61c14383931703ed0d0e1a180070326063c0cb8c9b130e072c058804309be59141d18301106a049c94d81c309b203243b5946a87470b1494d93ac868704c40cb8c9b0162010c2768835068507de335890101920d440fb439d8f2e3f421c9c027042625921c5c2cf05a2131202ec44100b90586251816087130f3cb4c4387800a16121bcc4470f250d76006835c86d3116450a41658e4a059206bc79501ad012e2db804a867f00bc5be403b807614ea199c1d92d450a6e64d8f8c84570f3411540d1a6be0342092c29b02490c865088c008213042447e4025804a4dd212fc3210a96359c22092a106660cfc291825e867f1c6c313945325d60fa433586a111561962199c45d0a521154574432188aa11742888ae0863f423435694e886274d9418f945a861b0d5463d906106264e2c186832106650c361aa8c7b0666059c5d2830d187e0caca148c2c866731341898c7f187e320c59b833315150c36194830d064330fc1898c7f06aa31ec0b38ba52766210c3e78b3706422a2c7689352861b0ca46268321187e0c4c63f879519060cfc59b81d906f22104462860b0c920c345454321862631fc626846515150c4e5458387187e0d5463d8313174a059c641832118222a2c2c580bb166e3b444f3432186aa31ec1898ba502ce320c59b8c3f151607743d28321010a23ac41f87df189a3b444368c6d09b6318ca88839506ae3f32189c36906250e1e22c8c4c86d330fc1c38c5915160da40bd941706aa31ec3d2838927123044a0087c910d6508457a8c748713045c6268a8b187e0e1c62c836902f6505c1aa8c7b166e0214768886718da0e2432880a107160a34a5383952bc90e2e61f81dd1822162c27b83ff1f690e2661f8a8b03ba50f48008c110b16101427b438795160da40bd941706aa31ec235865d287a170c60894010f96218448f8b37074a313476883da86d32a2c1aa8c7b089229dc62c435586aa14ac5d243678e361e7a190c98f065258c419093fb0576032c9ee897286ab175c2948c82867f2e94189c53519050c362e4831320c230f41868167181e0cce9c5846500e2279c0d68386862717242368c7b2952225c3ef83130b9231ec61e938b0e450c4e186947705de306a186cb35166e172459542db966a2a240388c4a859b2fdc5f68bf285930d5c9e042b988ca25b2148c06f0b5109760508013a682004c008424f8b221634943424b8ca21132112d177123a48ba10bc1dd03ae2d9a103c54f13c907de23a929d002107ce23b801083db444c7c283d5223907ae3008b40839f010c90c41c18e0e15e20c8ce110041061e303840e8303166c24841798c62516c23a8f3882cb0974191414d8f421c2209ac6290c4a189c7f39670825b11049508a051acd04860028178822b2c947d78b2c81ef1db4b5f40f389b631ba05cc5291b2102be38a86dc81573d5464a843c8127296c03a8ae8811b11040094063808a09ba02fc5950bc9014602c8050808f018c1d44011808e47640e08011044e017c8de933f040d017e02391d9015e12dc0e090b3058e0b448d391b101ea062c9a091192166004411380af00be475412385870a1e023479f404785ce004411381c12166446450e87fb0f621fe43d785910962017c7dd802d015e11e475e8047238e024c8ea80f703ee0f3cadd94e31c7e547433286630dc6529430b83ac8127267c057404780160b9a008c0af008e267c07991bd015e127c0238011012612b48ec40938dfa12144188bbf115617b2008c0af01e6127c0238011020a4f5c99f404781e6011c859809301564764259800b237902ae05781f300223cdc1734093808e03cc046d0b323aa44642c381eb00be4e6c7dd91c7079e013c1c2802d015e11e475e83e51cfa2acc3fc88010ff6075c08a814d0f5e1f043d887ad015602e4049808d0901011e8ea91190b0e017c9cd8fbb0242010c023904d154e2cac53e8069025a07b2090c2d323b2475488c858700be4e6c057810501e6127c7dd8ebd059e0b1409a91b1234e175c1f286690ffe22f407b84cf02421a4439f87390e5e05940058aa682cb0f943fd87b1130615542cf85a10949048624f86df0d16)) (q (ReplayFast.packedGroup 6 0x585422e8e0b05de34120f7c1ad272105e66c5825f07bd03e61fd85ef2c49032e9518c9f05322b0a04fc82300373fa48e6801b28ea3fa4a9a80cb013e09aa065cfe92a92006ca3a865901f2032c3b693bb1d59032ea9a91a1253a05e401e80cb051103e67f495352342006ca3a866b010a55241c9828b007a027a00dc6591fd2021400d88832a9208cca9a8bb705e20be40fd8635252a54643fc8805104208b4342859b048603e4135818711d103e68d0866b00ce00f49f0945f009203e47e281ef253103e609d86c506c605543ee882529be524433492cf267209dc13c83f5075603e415942438f061e1409c8359053508b67f48233010a2edc44181fb0ffe20dc17c951905e218d409d8363234219ac033934d05a22f142d3826928be07bca2e81550f221e143c692ed0fba0cd4658946901760c1c22541ef83ae076456a845701974b0c192409f830e3ce202fc0050196027c314870700be20744d4835713a6580c506405f8196027c383800528b651d41c78dad00be0b3c276850f0989032e00280cb0e0e045c116862703de13ac9ff826911b2098c7968300845b1c1c6b38011022e099c002808504de4e545d5931503ef08d4040409f858600141a5809f03de1c1c387830083df00147aa8386813f0d2c1ab81e906820ca40028d670e0e0c0404f8e8f277e1c3a04fc0050022096c1988c610cd6268c1808117073a1534aa88897110a07bc32f809e83df02149d68a7506860c320f1c2cf03c507ae065865303861c1c314800504d209540f5837f2a5238d40f182d483d71c1c00281eb039e3c44276812b255d07ae065826904aa070c383800508de516c88a952883c709bc9ff81bf80064f2a099cbeb258d032e0e18629000a51e406582eb28b64d9491183b704ae2f44335813311a5032e40e92ef27fa289c49681c30c523b7c3838005019654a471a848d05aa073c9578f1081974b1c06581bf003e18a440e9479144e1c1c76f81a70cd658240ed8973091a4f720edc50b1419070e2ca86291dbe1c1c0029529258e06e4a0c8a1e834f1bfc002807d022e1e6c2eb846f136e0d149ff826903464f2c7a2859505aa38d4a2d41a384de09a408b80f12a521c74a2d8f44833f07ac08b400d94722442003d16528ca001c02281972122001c042822725820944a2481890345001e00390910832494a003d3e128ca0034003825100ae461c02c926b251e065c11695271002213c0229253095e3d22006c2332122001c128819f24a606240038251001a204ca2481970347127c25a960b2519067e20c9090800f001c7e79252800f10640039090832f16345e4415d9b3e0b32072c6ad211902fe09d882b07021fbca488a3525a5020607985d701e6020405f81e501ca05b41ab819f000610ca09bc459105104961a681a281cb02040728c650a2e31da072c52f0a3a3172040c0f301025914079808104860572040c0e50a5203cc040815d150e049409b819703860ca40d393c104b6018400841c39666076c61d878b0385076e09e84dd18d1070e61d8c49166601c49ed41a7a9ae46520cbc0e50a520204624813701e605745438197017630340d680b718920c3461d8b3300e256449fd9194832f30ec3c58a87059202a45628b3304b601c49d49195262104de0408604824b31e4a628d5d150e049461d82a503ba192a092cc790c32303409293a92329049663c8763150e3574092830d0d622ccc61d82a50f164de441f888509ba31a409e813716d230a209bca87187631e4152878b26f220ec41681311aba0b249e880a9055a4f240d594ae824b30ec1528b3310523122040c0e50a3a03cc09b8081030630e2040c4e1061a1e140f28131132602040928c2b09b60cb463582db1f610496270830d0f0a04c40f289930102049454284db1506069c0cb412589c20c343c2813103ca264c04084e1061a28b40e1408194862cc40408501231e2c9c59a81dd08d20dec388845f015220ec3258125279220b430893e9164904de07980e50a3a04dc0e1c183188d04de0798d2509b6138418687850cd604dc5218a7b14fe2a0c0ec95d9074e222c26688450e820dda09bc0f30a3a04dc5988183826222e209bcd2509b61384186878503ae01c409b8c3318a23ec43a09488826f01c4a25844109b61384186878503ca02f4aff8c67186e05b441482991816535c612832d27b64c4409b80a90ab6072a072c0f301ca13841868b39151a136c6278c6f10da57fc3f08c5b11ca34940c140e581e605740b683f901c9068e0f1816d0616000c0ce40e5951a31f422e8c4105922a340ef87970a9a22649598b390152313c3cb81df00e203940d693e6832f1b0c0ec8d791d52041e0898329086503ce0cb810703462e9c28e80f3173d068e0cb81070a6a147c0798c76832f041c9288afb173503ce0838c2f01e629740cb81a328ae2e5c2708b1500e2076a0d1cb95162a13840cb8a5d09b60c345cb8ed9198a57fc0ed81c31d29060e49c8c8081e7041c6179061020e14d46178a8d01e6060c59c8c41151a13841868fb100e2313a0c1c1d106522e4c0c194cd1cba05dc60982ad10e23072083c10703ee14c411d8fd318be1c6c5438dfb06ce2ccc1d1832913d2060c0d194cd1cba0c3460682ad056a02ec0f78c1887472ccc61d8a87074631e46ae82a52766210c3e78aa926a50e8e38d88ce86cf) (q (ReplayFast.packedGroup 6 0x9c477a8fdd048e4e84017833f04060a9c3fe87fb06e2207c3d88d2b0512174c0388b5506560cb458f85d717150a2611385590b42167c07f8733065a11845aa8fd919d908c60cf82610449087610e8010844b08c413782250686067a118c2312626103a118d139248a0894113924304ca464c0cf80111dde1fe451b823122ed0a061a58268844b067c7aa8219866e02020cfc011033e0864921821d810208dc89c4219802208640cf821d06a20bec2f6421d80d6491c922819f04320044a3287071fba089446c96c50502274c9ab86eb241e45dc39f822f1672307410e8c7c85030bbc112d4651fba1c1c035932b248e067c10c8011060244e416b8235067e1fe44028821044a4efc15782e3219e47a43a6935f09720a020cfc21900220be41449465248a0a3c10c819f00d6491c39e8011000a45ac1a58138833f089c92291390b1a00447ee802f03fa1ffc41b87f9100a0a3c0028219241e09a49ff824100d6089492382d70e7e067c1318303066a0dbc09c82fd06da50ba147c01124863f749178643136644e210cc219227209c4113922f002249142c6828f1fba0cfc3fc87fb100a1ec430e838922ee0904921428fa45e0044a3295492486027c32195a922ed086614790cf039e02147ee9245245e004489c858d067e1fec3d88389248601ac9238271046a1fe4402861d22ee208433582cb0e0e0c0416b82e304320b3c8f493ff07c50b2e9178011227202147ee92450b1a0cfc3fd87b10712490c49687070bda490a147c0851fba491491780112272163419f87fb0f620e24921806b248e09c411a87f9100a18748bb882102261c1c36682af051e0c02157c2d705c63db48f4428f80d624b41a591150bcd0a06781924084f708d4079426788925102125d17f081245f2121c6291531088e8b19141078e45220fbd04720ca190483341c5a9f209ba065c0cb192e3cec0658d1483872f9453382a5179d068e9c49132831f00ec96e417d81761cc45628243107504b685c80f1882e42c2076c58d1d0900e601c9098814b2e5414a8a6480d70b4416984850b5e1bf425d8929014a01ac5a781170bda24f413480f10ae215b42ca830b01da10da078d31b064a028e1b48aef27f101ae37e80a50a9e121405184710b6a4f142ca934500d624a413481a322de049c13c80c1827214d407c40a3814a4d1424285af0b6a00140518edf143d028e37e8117014a11ac13393ff04d20b1ca3280050b2a153c0789345090a16bc2b685b112525034051830302fa127ca8f81f705ae561433e94a7018209ec07a82ae814b12142d785710dfa045c2da85b10976165409684770ca611bc1258005014a516c0d382c722de09bc13493ff024e50340c781b9038a5064175412d890a16d4494812d25420c9413482c7246104b637e84bb125216540e181a722de09a4093812d064901ae24285710dfa045c25d85950446175c4bd916f064e13ac37e8485022e15b411185b50b2a0a04147806a8503121437e8b19044713042eb8faa830f061c13541d1a58606ae2398280834b4c5446d8f9c80fb01f48b581ab000a06943a381a70fe20b1c9a286fa835726dc2da8485000a175c3288e8f04464efca4693cb06b22f420d2c6510cd60b2a071cb7f02ee020457c806f034a369407181ab1b4e1e141aa8bef03a2332496740e382ee02046838b7f01c60bbc6a441ab834a05dc0408b7f01c635241a782ef1a0e0b840bb808101c635246d28e0b268a36820d2c17701022dfc07182fb1a9105de0d582fd1b4a0d2441f882710862dfc1af8af906aa2fbc0e8817705e2341c09d81a503650d263c8836f15f20d545f781d11c9a56641bb8e8b0692369a1aacb7f0bae369c1b38d490f162be46b982e100e2038c04083551b4255bc44b87df0fde0bc4683435586ce3524071808105fa0d9c6a48d7305c22be46d2882906aa3a2a1b3c3672c8a36821b3c54b05f613b21aac1671b4e1e2c57c81d706ae1b341348d2104920cb43888377107e20ec3ef882d06224f0c0d48d9d25a6044c219434d8fbe221446f834584a24ef4027834485c30b8457c43498dde50da071c0e317de0d346d0852906910d361a680e317de2be4037829f03ba059c9ec8da6869b038c5f78af900de0a7c0d6834d1b42059c6d382e113cd038e57c80ad01c50d3622e856e8693175c6d340e395f20a7c0ee80e306924acc420940506e639346d3832b1b4a3484355836c86932be4037829f01ce0b8622c8d7281c701bc14f8da10f2e038c0d6939e834b06940d5c2f91a9106960d281ab15f202ec37280bd1b265134690945b04064d94124834917de0cac17096a305fa36921a4c5d705f2369c6a4878b065a0b841bb417782b2056c6908d9d068205dc72e877f1a0d0d163c5835f2c4252dc41c86c30b0654742d18687115a1ec43d787f708f622bc30d83bc8687371c48c430b842a516a183cccb09621b62175c6d506010b6e0b0907e834301140d042cd89d6002caae41d583aa1acc77941738b2e05ca159c34911dd07de15984e1022e17b423582b51a264c6c0fb9584856b09e498d899a85672dbc14dc29b00ea01cc528429b950201c45974289813e0cc210ec56706a902ae10e805b01550a0694e832484ff045c7a242798e9e09fa13bc6c52ba65074156868527a109460ec936d1bfd090e98f8513050108b65748b791b16) (ReplayFast.packedGroup 6 0x21480041c384e608c20b5ca7700bd03b610080ed0ffe15746f04115942e070c819908500ee418c2c8811520fe05ac95e901f143a08143fc87ff10ee22f41c64115a10a08b408a416ba10a0456840811502d508b64cf9062822b01dc08a901f143a1fe443b82050b221ffc45e838d20fe095413384cf0459099e50e87ff117a164424c90571b7e533a116c5c3022a407c83182050459095608a84b1203d08b6a248d08840b01dc83184b505b5070e4949062837f01940f941b3815a099a0d4c0052711065e6978065019a50849c3826682d701940084133813a06fa05cc09f00c902de2c8819680cb02dc05c80650f4e05ac9a29316817302dc03290610172194402f40b983c602dc05c806505de0bec830834b0f4e196c220950d290a04cc0d3935700d64e5405b80b9026601940428397056e06a40e1821d036608a481f8fa683673e0c7cb81b30409070e032822f046a2ddc882910703671cfc11641a98c9e40fc87e822f1f1105ae1a58064826702dc032906116be0d2c0f540d58882017a032c0b706620704366862901aa04cc0e18545022e01943d28a7702d64bbc050828d02ad019609980b701720cc406a806482d702dc05c833101aa04cc0e186291dbe070418082c31d42165c2bf82cf022e01ac0b581b314ee0a3433e9585031e200442781a90a6a2c720d4d4a713fa52c2099c357016e02e419880d50c5209bc00181a915322c64383806b026506a60b585290351070e05b83310c5202e454c806580ca3fb20d9c0b7017202120d4c0b701722b8c624829f1a6d05ae05b80b9189e34f414f8ae880cb019414f96851a6d03563148e2f00d645aa063c3590d4e2bb205bc0b7018e03540b58ac903662f3c2eb96ab06ae34f400181a9086639620d9c0b7018e03540b58ac90a6a34f41ac81a90e3e1fc469a851b280d06a620a828e82d7031c17e93a481ab031c17893a4818f0bbc17d80c705f205ac186878d182e29f414e8c05067a30841b08b2b20c2075c09d8c491aba51f44828e2101aa044c44b8895104e237c225827702b22e5a0b5c2f9018e0bec15185ed15ce0cdc2e5820305de2aac52689d32a4a4d1457140c7816e34e414080b71a72031c6c785d72cae0d4c5f28d870a4e1fc407140c795ca02dc69c82f918960bec2f68d8d018e0ca49a28d872ace0bbc5ba8d01041601bc39f91b2818f02dc69c82f918960c1419e8d1d049205ac063883282d71c4457293f706222f940d496451b0e2dd4950895a818f02dc69c82fb1b1a226c063816b031b14d45f2416bac8a361cab88b74818f02dc69c8441018e2f94b2292a0818f14b4a2b8d86816f0dbc05b82a505560a9c06393a505fa05ac14482f1135a3402063c32d0656363c2eb8be4816f327405b86cd157902de1b780c7038602dc0b7c53515d102de1b780c7038605641958289031a2b949d28c9d06be0d6417882fd2d522aac0b7884302760c3c0d982ad016e1b22063c36f274a327433580c704aa2af2063d4550166031a12acae50bae2ba4305836f06ae06349d2822706061c4419682f105fa3a8c0b7852f0d0a440c2e8418d86de0764144416f86de05ac0e78113274a327433580c702de0a9c0ee82a51a0209540e1832b02b25a8c42187eb015a063212ac1130bae04c46c782891302501a0b7c66b193a0dbc9d281cf018e05ac5558abd02de299c2eb8ae92b7a0a220b7c66b193a0dbc9d281cf018e2af40b586c52cfa074c19596a3107e20ec3ef816f0e9604ac144940702764f4a0b7c611092a132457440c784aa0d040b7835d018d0aae1a0875d19390a9e68782a51a3902e617c8331000a0bc417e865902424f543668441066211bca2d8203188a0d5c14780b91b1233fc6c58b731b72346a05cc2a70172159caab8ceb065a3412153c52916f10a3e69b8cef1a76159c5ad428996b62dd41528a4c81db1cfc0764273882e4562118c045008d0896983846e843b3e541058fbf26ae08a47d2420b832652620f8c5c90b9a0c320cfd5012b3905d60228a488203160408080fe822b4b0402340fd8b2e179203bc227008e08cc0f8404780ee067c9d58115043a12ec267924102ea488ca2d82d72272491c008819f022a02147ee821d005e08d42c881fd0ff2208402392470cce47a407e82b082eb067c03b8115043a2074a9c411580ee09c40cf821d0b6600441138005022a3f7403582412272491c995917728b60cfc02687f9100a21dc10582d702ea131c1df82610032095438384cf22f6490416091e9094653620bac077043a09040cf945b02e904564b7954280ef44e410e85c3033e0e94008806b265601dc1138005048a09047ee9177067e1fe4402870705f20cc4a8c929500e20f64976886311c6551c37686c128e101de03b913900220874035932b033e02147ee833f0ffa207c7aa938d22ee491c92283a52a72045453e8c050662036413988d920c6464cb628265189e1cfc90741158c6e170c03883d900fa2a3415588650e7e1e2cb234077a272004410e806b2656067c0428fdd067e20043e08f5522ee01349c685c3074a1efc03b83d92a721c1c42f8863061a21ac44c8903022a29dc599421d8cb200443218231044a490c008840f043a089c83182712272224c3fe881f055203647ee823f094108c60cf8dc7046209949079139044a095492180110c86087411392450b02))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc26d818d013a019422b832508e24d9407c85311d15063626d8177031a27cc269806513860e5422c8551008d06ce0d581a3a6ca03020c9c005230204840ed40f397822f6458f94c917f903c68df884729fd023e259808f0586443a000c08504ca3a3c02282c305a20b3c0d980f1000203cc20b9413056e4efc08b93652636561411a94a68003064c0008f7f04f642920c9d16504f6403a000c0451d1e03cc9718193041601141ff840b00023e547fc8229022e3e94459931a800308d48ac9585224e44346788677000103c613c82e709ae03c48f191c32172447c079903f041633c449840f183de068c07841ef882e47120d1c0f3082e23e46db91a52aaa0b5c0d141b38e0e00ac168916b0696011413281b327620d440f7852f010507be9b283ed03dd06ce36f82cf05a20b0c02280851a960b9c26b895703660a6a148c66b07250a3e3358776830319ac0c0428d8cd64f72144c66b0b810a0e3358770850319ac4ae42778cd632fa130c66b064d04a63358128819319ac06441af8cd606ba121c66b145108f6335869e847719ac49a41458cd60512013c66b004d07ce335857c83df098405c41bf8c4e14e20d9c4e10e0e00ac23b41a38cd238f47b6419789c61a4a0c6ca57023229ba0bed67f024f05f48d08085007a4f840c684290e96048c0938268831b01ac2a893e11286014c02a8dc70a9e3ab409189c104d20ec42388a990c46068a0bec2d3234212dc5df953505a210cc197416784de059c7ea417980d60b520b7c03f020d059e20b80451f99057e0af816723024baa0b3c34f268a069a0afc06b02bd00d68c0803482b70d64097c7532cd601ac71740eb94f2402a066c2ef007e01dc066812f010a11ac0328c3115922d6c697815b00de02f407587cb0f92203c98f816702de02847df8fb5083610047ab84f71f723294992931b07d658220b7c0cd025e01dc01f846b1a5e30c45648b5b00de02f4032815b01d61f2c40787c9263e0cdc0b3c03f186201941018283047a32942e18242825f04bc8cf80cd16b60334097919f1592056c69b803f1862019403785d71a7a1e243f38ac9007e30c403781ee825f0bbc0668bcf159200fc618806516b601bc9a980cd16b634dc95988992ae20bcc69d40cd807e01941b780cd025e06ec0b38c4915c62dcc037817d256621041bd82f308a5059e1b7812f037600fc032807708d6059c0b78179256621046ff819682f301940bc8b1d25ca2f7a0bcc06502f24d4a0b7c2f302ce01dc235812f007e01940b78be7163a1c2a0b7c03f00ee11ac0b38af5025e019428f823b16e235941488d8282cf1e940978a6702ce147c2988ae106762b720b3c16f14cd04be01f80cd025e31245718b7300de237403282f31b1237fc42187cf0a8e039a097c06500ee11ac0b3818d05e604bc3c881b30a8e2b120d9c18d03ba019403b846b02ce0bcc0978dff107e1f7c01f81ad017a2db44fa8c42831b059c03b846b031a065e179812e831b059c574878b00ca29340ec837b10764c7c03b846b15b61e9436f818d022e028415a418d807e29f40329389066e108c54a417d80ca4d4c5f1417980ca06cc5b6806f188504be01f8065061a2b9c6c88b771c8e35aa066c06509f500fe5b1803f15d2033405496ab015a2fa2066cb6305fa3644066806515d207746ff88430f9e0c54220800529724604a008cc1124605e45bc403f800a52e48c080cd0f1614d401f8a9912461844097832904d24ffcb1a817d1a820794162899282fb0c5422080cd00ca299c0be8bae825f0014a5c9181007e248c32e8535019a1e2c032837510764c7c09796ab04d6299c5d78bdf0492187a097c005007e2a6431194b92302248c18a865d0a6a03343c5844101524c6c097835714ce4f345d7412f80ca0114097403f8a6a03343c58315088201940c680a9032e1b3427d8065007d065e0668535032e07cc19681be83e703343c58005044e18dc0328375236a08c4888883b0b021c9c3fd87b10ba616842cf8495037f14a468d4197862a11045b180cd06de01941ab8308831b0c542208b63019a0dbc03296ab061103365b182f92cde033417c82fd062a0d5c22082f1051d0336002865d05f2033403b87a503523294564815b15325aac40b80a9032e34d20adc1d716b5041e0ad835902b6041c0718d8f06ae14cc5f2415b82b6363c0c6816717ca1c7c6c081070a36038a0c6c15b1b1e5a9c08384ec82b7041c29780e2820f01940838125a54207ca083cae509c23634032812517ca418469c818d1c9a20fc46f88850fbe20ec5ba81d3020e36040ad967d06be127c26d8d7b027a20e412893bd08fa58842258069017a21620c6c12517ca041c2908d80824b2b942708d8d20c234e45ba806502ce363c4fc89fb024a136c6bd412583b237fc41f88df110a1f7c42293bd00de0d12083c1bf020e0bb46c74107837e136c6bd8ae5031a138408381251a71041e5ba8d8d0f0a04f4032836f04ee041c0b142779b1a1e145ba81d713f227ec0328d3926f23ec441f884500de0d320dfcae51b0e11740df42739eaa253c8354267811a512212ac2cd09d908c612a8231242109569148045083a4172118c417245108b6a2d82059ace11bc03b4201acb2129c25990e883cf248c0f541c3a832079c02f407783860c5450b80770101070e11881c3082e004418a8081046a) (ReplayFast.packedGroup 6 0x20414f809b160a0cdc07880150b161e14ae083210db605249d6965d117609fc13440f1814a02d49a280c7802a0c0205ac0ab0102029400a825b19be057c8cf8085168a4bdc67081d502ce1e141778c8f043a1b1409d873f2b5502ae04080a506a24d14055941b153d02ae0528351268a00548c58081016a0a8c5a3806f018e2504648844108a227c466380ab160902d6040801523162a8452280b5151e031e1778350816b172c4f8822f1945029605280b506960d6429a8082816b02941a58357016902961a5835706b20294063829f175a14d474e40dd889e0192063c0a506b20d041ab94470652297c5528a910a661b9406384db0a5a096a063ca932b3220ec0e9801515461e4454d86c3092a18442968a9f1532170c75440a586b20d041ab801505260a5474e80a515762b5c3c2871102b2031c36386c301ba38ac12d40dd852a0a4ca238a7715960a4c2f4824d0135031e1ab8293014a0a541ac8e9d0a66518c063835906ae38aa069cad702be2c4a068c71106ca20b41d5827527ed031e26d825a817f136c54d40b5971e2e5414c8a5c8107310460982991519005617d808103c61c1c05a833705e61f3405c8085017e504c00a83910966020ca8f8476817f1c1c38089ec816b02d400a9538816b0bec00a8701010a01144db93b1010227b439e820a812b0114b5540938402011a00ac707016a005404a80c5012615e4880806104ee0bec17996ab04d622ec16a8c03253e3a7460a81bb172a0924194834106ca02ec09d8c1f0e2215ea05ac7a10cae189c2bc910100c2073c05a82fb2d5614f406840b58f42195c00a9101010a189c04a80c52302018422084dd097e0194b4793df14c2201c66580d901ba034c39e8c5b1672109463740158f42195c31180150479025638380948137292c14a8b3c812b1e8432b833705e6436a049c7a10532025403b809300c902560e0809481332034102409585320264603809500c90266383814c812b01844df829906de09dc6098085254a01c40b383571d2a14b44d084df1816509c43340938882113c97792c9180d010e00082688063486438380050006010c01884ed02061e9483080950df500c6018945700bd00c604d8099000a1c1c18082c5275a024c0db80308137001402187070c5224b4180812b22e902662da800500063a3c110409796f2313c0378ae8812b00149af809481274fd4275407995d201e40268b131572026452d80971622222c53b8af301362bf44328443072a0be454680932c09026e57495d909b62c0204bc8e70d8a025c74040798132227c5898a5b161a097cab8404d8132239c4398ab912662c4c497832915b2544c52d8333107e026c41395d30fbe04ec0ec879111ce1b141b1815302aa551c37480bf01ea0134982802d0b4a160c33480790f7a208430987f728761c4c1de409b866620fc3ef813b03b21e444609547162205542e185cf079e0f5c5469551161a1e9432e81a915e63ebc552409996260ca4422834b15b20ccc52d40978b922ba2048c23907ca5054080408f9b6a004201dc2850c55007e35b86ab09d2175c00f403982d200ec01c401f800209a404d954101221adc78482c70d561a8c35a806b02b600040478769281a1c6c00f9345012e086c0638300812f091c4a2401fa6f6026c4f186b50d4607d435b8f0902b6007c0e8821b018e0c4a047c2c70d461ad43a8879d03a2023c8f0936b08ee0e3a048c6b71e120b1c35186b500d6056c00080fb0e3a261472e8323056605940de826107320a3c51b862f136206aa047d2a108ee0c9200fc15b05120a041da94c10355002609193e080030d5c02282d10002007c0b78009044e0b3c1948ba9011e0d2c1ac82fd0c1634f46c88d05135a2de2047c2f10001007e004801f1d5a0004123826502ea0bc4a28401f859e00241ad8ead0002089c74785c300d609044a3801f011e07f43fc87ff100a22f40488fc11262352c096841711ee1cf48b391b92012157433280ff0d2618743c6861909e50246002812529b60014a6e84db108e05dc22b801119e209e2047d11f22263c3c3048cf10e19007e004800100d6251c12082cf06b63ab411382651d1e0ca4054816f003e447c84a91132242023c7c2401f80d607f43fc8877012242c48e2801f29b6537426380f08123352c6ec401f83fa20043e087f9100a1ebc8e19189216246e48b38fb5201217dc1c2804f1bc64be430e88fb04560504048814f07ed00261ac834b0011003e2388aef008d002604c8009003e00f400780450002099474782fd05e204840609365012e0634123409785fa0484060936504820f0cb048471034a019404b80b481330024ac680008013007c01e8029008a00041328e8f05a20bf417880090242026412381a30325063603294510319064ead18065031b11c47f44099824209040d1818d2a3203e409c92950c6a594c04c418d89420a2c3b6877526b214fc03281a515de02d6acf8047079206c2004c009000a09040609365094206aa004c2f1044e091c05a93651232030431b803f0a2a561c5308ccb0bee002205ac46f00ca51447f4402b8056048204cc4db1d15007e05a804500023a3c17e8099031a0bc467e89c303d20484060801f047e090410a8551132e01920c6c37d05ea33f44e14099816a0b441a5804500020bf404e8099059e09940c9809d0cfa)) (q (ReplayFast.packedGroup 6 0x9c02b8bdb00a601540028ead0086012c028ca9903ca2704b1a404b80420034014953500863ab401e8027062a01840029181040a071c2758051284a0e62014d1a1001b0084022800d005201fc13c4029862a001401f820514922a6426d804a801b0c54010806128460014090815b007e0294000800d14c200743a180ab163200a421f9483073209a2055c6d9000200740c580a917f21ea45fd92b528fd00a618a802100c20014a5c80ab09d5003618a8021014a0014213800d016602c40bd849f0cfa089c5db82472b0a2b3486c400d814a0c542178427004201840908001007e0014a11873502b602a400682270c6e030c014958502ae07fc3fe881f01aa09c49e382a905ba1d5c95a855681ab001448c40c38002277a052c315004201840908204804300842ba80a501aa0c54135825904de001412382150186081416884eb11760604112940881ab0084052823f0459030e00580210aea029400294b923020814a04891129062eca03fc315000a109c31b8a4902dd008691680210016030c06a826f04d60014123807f037a06dca55895f0ac215ac06d407f800a01fca5c891080ff001412391810f420bfc33f82f7050e01fc1a381e881ab03740208de701a903960c4873d1161037613580210c0e0352061c00523020c5454c87a50cba188c06180d5aa6a23a2061c26b04de091c4fb855100fe52ac0e58a2102a101fe143831713ad01deac78f95079e002c8a3400d800a003403b807f018608c40008d688187003419492c1034101fe002800d00ee29e46f78d68801b001403b8a792972460432c800d0c6e05bc12393771492561c03f815b000204cc2148061005608c401c84eb11a6127c0768ccb096e13640de897b14e501fe31b816f000a003432c807714f2091c9bb9322801b001432c94b9018608140a6807f007a13ac00694e880ff13ac00681c700fe014474394830732010ca74400daa6a01040a2800c8187001403b8a990cba54d4b388a7880ef001403b91df0186048432e802b09c2512468940c380ee0014a5c91810cb208fc8c2863702de089c10281c711a6107c0a6945b09d618bc26391df018653ec25a84b70916499c92794e90b3607cc2ed83ff000252f48ce94e724ed030e743862d2b1653a203bc005201618dc0b780d501ba493c53083d300ee109c06194e9040a1e9408740dd800a24a496090f5000a01140729161016e4a3c31b816f044e287440087d9022605840c484b12512047c99d84b500e248144ce8a6b08d20bf4a4140d5800a18dc0b780d514c2011406240d5800a49dc005968c81a709c469540c7880e4962062ca7901ca101c93b40a58f4a06a204ec06d1c7e35bc42e409b8b921e3404d88cb11ce528a04dc7d10fc61fd40d69444811f0274996405d80ba2a9a044c58f291d020e00a938a800f001c8074063947e3cca02dd577011e42da011c023011252e48c08063014a09a49ff826f0152034c08080c700b6031495280830ebe58d454c825b256a0192041c0230112016c052873b00c6034c04180c71a3e3d5404d806480b7031c68f80a500c6008c04480d30e76016c1498a3f04161d0c74e40c7814a018c0118089018e034e13793ff04d252e43d3853905de189407b9635058e0aec15e859b02390226011806300b6029400a835123164d140428081052e0a5452b82ef2826082c20689408047037407880a527fe09bc9e580a500d6005407d82d5055a09bc0ad826900c6016c07f8f4501122afc18e806501d60dbc9a287a72832559c0e68103052a035403b86510f023cac26a8023024604ac39f80d3021a2c32095d6191641048e031821d046a19da011c023045e059a06ac0a501d64d1406a4103861a040c08684412592050a086c5c300ee556432886bd0f01040e5438b3328d23062075c0ff00d60054052826901d609ba080c05b002a0c342c5829315ad03fe00a811681f72f449ab40f1814a005406e8269233e5aac001806b022e03ae70a8f4481bb00542f640ab83321362031c0a500c5026e53087430039016e00a805b01560204052809b153e4d1413493ff04de02d40358117272a098c06e8085056e4cd48af8abf2a3d0376035826f27fe4d5c5e8874d279502d63d29181066e2a6401a821f0ce658e4747409b80b602ac052809b025e2a9204dc01500b601942a58081014a026cb528aa30f1e152c2e78d1f05de29145498c6100ea14940b392d10dca0cb454d8a910db609ccb2e409b802a016c55180650102173c0558a8f0d8a14b452f919f15261154247405b81560204052801500b6026c0af82ef04de02a4032846300e602d46738b492c22324a05ac921256a2cea04dc08101362c1419b805b03be152c14f80a5002a09a49ff8065022e3ac423182631e5a32aa04dc05b014a02ac04d935705de152c040829f034e01ac1718e9d05aa1d34af0409b81560204052918101361e9c8cf94190a7200d40da810d0c46005c747826c8137016c055854b01020a7c98b879b0a523a7202dc0ab0102029400a80b5268a162c04d805b15322ec4032813500e6173c075405b81020a7c05280b5268a2cf404d93bf00b6170c7aa80f101020a7c05280b5268a02ac53b8ca7002a162c3d2815b1d3a1e14ae0832101ba19b403b84db0aa21944084409b81020a7c05280b5268a02ac04d812f1969026e05280b5268a) (q (ReplayFast.packedGroup 6 0x14c042807d09be0cdc6e5803514910426042964500a6175c0838d3d15d2025c0138035004a3ed420d86ae80bb00d44cd4053ac8a175c0a1813300a6136c0f28357059204c4b4580b308661d2c46b876d00b9014e2eb814305fa014a067c0a3054a296a029c05300065aaa029c05306ae0422029c5d7019e014c1ab93d1086602544ce89f280a7014c07141098bae050c0f2813304de02cc134843326e601ac08482472d1643443a587790c5a13a2084c0b303ca084c142823b09d1033e2eb8ad916d602740998143021208449b2945b019e33ec12b82131a9a0544094828304ca11a2084c5d70286053c1788cfa819f175c5b58ad903ae0274099814303ca05ec10880cf28b618cc67d8203042605440b68109025a3bac0898bdd033904260f281cb093e1e8c08484df00ca5a244e5814b072a01c48d0854082a304cc0a1806511ae04fc26f812c829f175c04e8b6b15b201743d1812d027e019202ec1e5014a154a009c035004e004c00881070c7e10348e040138022017400982e681e7182c0134005800a03ca007c005001d041e00281068197001406540c1800a03020a6c00515dd038e00280e28293001410b40d7800a035a0a3c00506d505160028c0e81f3001407c4143800a4ec20a0c005156104e6002917a826b00143db4133800a04e2097c0050f5500960028024825b0014a054083800a020a095c0050c69049600292ec82470014a8c4121800a2f2a08fc0051f6d04760029294822300142f6410f800a2b0a086c0051961040e0028b468203001456a40ff800a29ba07dc0051abd03de0028b5081e3001467140eb800a2c3a06ec005162103560028aa0819b001464f40c5800a3372061c005177102d60028c90815700145b340a7800a353a052c00508e1028e0028b8a813b00146b04099800a3432045c00519c901fe0028dba80f7001466c4035804e00d40508411002100d60228929000a10742088011080a412c6e2904914620c7c815807f01163d5ca8183cf006a404c23884b100f6107c04e8754811b18fc013407f883a414a03ec0052a710186002847680bf0794a2c4057800a0492029c2a515f9014600280a2806b4b0401a403f882e009e01392c1133604140134035820a266a013c0271f7e00ac8e1803523be00fc49883d30b66004438385e50cc209e201fc03523be447c015806b23c6470c81f90b8806b00ac8e1911f004e3efc1cf8a02805742e40229051031209bc12e802b09620b448f1402b804e082c88f81c9005642e2013d465010a089c85c91df223e00dc728953523be42e4013803523860e7c13c8f49249a472a01ad11f0392021411390b9074201148f1826f20a212c40c4802ba6760b0c8d440278022099c1734017908e2b1c11a8aac801b124c26889ce800b009c015800d000a18dc137803f002e100c6f5819f004601941c193d506ae01c42b94017807e1964006826b006a014454c8623002e014c9608551242e066a00bc03f0cb21104006826f000a274c00b80cc80a72a643118625230200ac0d784df2d2a13841cd95cf02b9005e01f8053001a00ac00291c9018a02042e7801680a300fc0028205037e05340284035807e4604a5c803480a700fc8c094b9001a09bc0028023002a248c12a89d2807f00ac0068005007e0284513947900be0ff44918022807f01ac006826f0056001431b84031bd654dc4a3802300ca37dc19f827106ae01f43fe8573103e01c41544035924600ac0058098805700ac3138035007e1e8432b403f805600d40df803f0cba0014028c2550601012e53d8075149500fe0158035007e110421381bf004e003400283012646033201fc659006b00341378359001a00d4015870708d609ac1cc9483006a00341358399007e1dcc35e826f06521c1c050802b08d6110403585c3000a503c1a582cf071627cc4cd8daf24b62b445f8817f1a8d00fe006803504de1c1c329802b084e11ac313878104d6029c1cc831909fa3b7ca01403582d600aa018cacf08aa1164569402b801a385a014c08d2681009e0028084801b001404281e3001a01ac000802700c20b5413481170052194c32893950882056c00284ed08d64d1498d8301019a2afc172820d0866055c5e3876f25a900a600680270ca619449ca806100d600142228117005200041348f4503c60b5455f831d0f023cac26d8da880530004013800d00c201ac9ca8117000a11140ad81eb08d615449a2951f09b61b34082931b17a2127415a81572b0a1dbc5c98229294e3e942008f9e804f0034383811728f2000451381e704d23d14018806b157e00140e1830080432b2469e8d3b1a662f4c5ad401780ea01cc52c400d8cb2018400b8005001a071c29c83010a7a081402284ed0d72009c0018001037206d42758269073210fc0c284cf02220a32006c65900c2005c27584ed000a00341808001040a00a40598005285600849578273028d00a600b80450cb201840ad84ed000a1ae41808205141a009e27594832c06109c1da8242802f005c0028080802f1e949c480050002009c00b80b504d1009e3d2800500690086b45828c801b0004a0c4005801a008418a80050052091c01f93e5004e2a640158cf280530084756823f007a041400080052a6a46840218b1912f62f6c028802780420c54006806109d9003601081050042003401e80292a6a) (ReplayFast.packedGroup 6 0x32402a831b27a1006ea9a801b00ae0044028806f27c2010c756800900b2017c2ee401b847e019400d805927c22d840c3925e8043089c010829f05425aac1378341136e01d2001c0a7009e1b9400180af0a5e32d2027c003009e32cc5498b3d021a329409f8053190d013e270804f0156013c00180a7013a32d2027c003014e32ba001c04f000601745a4404f800601ec02782b900d9013e59f8003815e000c03d8aa500ba0282001c05d0116026c28e80b3015a14d400180b509b601ec51682a50f2a060c5da8379009d02d603d8a2d197102ce29a86e500f602b415281d90a32000c516868b1cc21b14644805380a60bc4040400380ba2eec0018cda815b02b4372853314be000c28c8a9c80070d5c21980032a4102b602e8aa3015a297c05f8e67152902b60c1851d153902866738a2d1981026e03d809b153e28b465d409b99be022e04d80a080bb022c04e805c811702b404580b3153d02b603d82a500ae02b427086e4815b14bc045c36f22e601ec0458aa50266338401281dd275e11944218b4b0f9e01c49a981091779022e19496a719c20ca4b538b4b02120ca4b538025154a01c403d8465177a02b4357407b80f602bc045409d86b2027203dc535018602ec05a81830a3a01ea05ac0530102040c05e86e501e21a2c3c580d503ba0bc405a945d00e205ba05ec05305fa020205dc0c501571cac02ec0a70a5204cc295805d1779028605580a08167138429786e4814314a4673409dad4e026e04d80530102175c17c809d1759026e04d85d70a562eea04dc0a10166026c0f081028137555c0f085d701860cac04d40b388ba0282055c0a7014214a465a808b0266119c1ef8b4a814f014c17c8080814314a455285d714be02761ac85270fe21b9204dc0cd00a602041a082f1016a159c0814053844e0214040809b00a601cc0118087806a135a029c0af00a628f46604053820e021c01180f300a5026e01180d5015e03cc55240878046015a03ac0ff021e037441e810080d340940b090888053011413783290e0e01f40a085c305f226dc178834104ba0194014812328b6021c03a809b16a61c445b5402981421c1c02289b701fa167408b817300fa089ca7792bd252601ac0a08597013a01a4014827d127e029c13880da814f029c8ac917f049e1a72053c045083a045204ec25d00ca01c4022826b0e0e05cc13783410bba097403289b700fa0be4b5594ef0282053406084a1200210147f9409b80ea02ac5ae8b4d0f1a185c279407580da266415c80f68097182c012403180e601d403640218042005404e4021804200c40428021026a0444040804b020202cc083404b8042021409a81110136019402580a68137008404281350222020404d8ad71a7602ce03980a6813700840598ad31a6e026c5b240b38042047c63081350a9a232444b876311be3a02053c0611ffd027602b802180420204025884b1591012e04080730095008604e80af00420094270852f1a61008604e8021072a005405784e1028e009a04ec085026a044480584170043027404080a7004217341ee886510c621843e888e3118602cc04e80a7015e020456c871701ce10747f040b38b9a1e1c3058fe10c8e020c3b18e80804302bc04080250a5e34c426d84e1026a0082053c45708be2b2204ec0af013a029c29780e2814f13840558101029202040838073015e027407d81350f0a4b4426d80a6816306247b3406d80da02bc52d406d80da14d4520406d80da175c52d406d80da0d5c2978a51026210cc28e8a5280db14a452a404f83ba0dec41f88df110a1f7c09e93bd2c4220e412894a50842013c03685c5075e1f5496c40af86b21d4c00f826e8147173c040408d808e190c8e08645011902666f1875503ae56ec71f94e32a3a02f436192bf26de03a204bc133013a04b405180990d9a04844d6407f8b12039203cc24705d202ba037c0351aa101a613782fd05e201e2012cb7900d2009408382fb0d362ba40eb810705f20bec1778c4f1b2234142e592ce804b01a4574810700ca34f43ca8025028501a604b806905f234f2034cae900d2041c0328795124e20fc44288df01623644037807f1afa20e412894a52c42199c1bc885880ff01bc6bb807f09b6362a037c0b11b220194083806f0c322ba4493883b263e23c441f88df104e4d0c3ca80bb012e075c50082f11a0a0e0409d95d30412132c346816305b217ec4a540b195d2041c493883f0fbe075c03f8d8b09be13846be8d7701ae4cba037c025020e02c469e8795012e01fc6c5806500de3644059816309c235dc06bc11901ad01be08380b11a7a01fc6c58065270201bc06bc05317d101be08385c715d202c469e8927107e237c41387df00d2025c03780b327a60bc468286c507020b7ca488eab0f764ce2059c13b05e23412058c2f9012d01fe2a5806500ad017602b80538bae014cb22810902260174589807f1ac636443ca807108ca050a02ec1132c8a014c2eb805d013a2b6469e84650135017602981370bae044c08480d703b20dec094864d270225340a28053006a175c57480110212035c08981d906f6210c3e781e500ba02a405880b3280209e4660842906ae5a2c148414383b20dec41f87df131504de2eb80248253175c029811301ba04dc08341138bae028c5bc8a5b2c8a2dac08482b91719042617e80810212)))) (q (q (ReplayFast.packedGroup 6 0xb5400984172825004e2f187651e11003e0028001069609ac1248020800b009c00680110012078c002826f05aa011403584171b6d00160068027000a000401a807d0012540c20d8db6801b0014040400780620202002c1e30086003c004800505a2059c0038f7f00223f240068593044e0e54085933a800b003c002801d002d003e0f1800f00d6004c021400f800a004416a8001001e007e120801984d60d040c8400f801e010a009c2d1001a164c0038005044e0044004839507aa34fc79a81952409003e00882d50002003400283d529d100360218007000a00241138011001a041400082d500d6091c5db921321aa2984287924b031639d2006c0050012001c7f1802f044e07e43fc8821001a170c035925303c6006486a400d800e009c00280091fc600bc11381f90ffa207c01d8043001e4c1c991400783c6105c00282270012001c0098023003a3dcc1688167003e01ac0088fc30b1a0bf417c840503163f6c73a8253267610a47ef8fa9093e19d41cc84fd025e1e0400680788047001420880468027105c009401d80220072009c0070022004c035801d80020b52009c023044e0024002803912a61ff440f801d0026470401d82f9000a0024123820305e24704134801123da08c416a8007044e00e44a987ff106e20043ec858d05fa1d0c202818b067248ec73a811b26760dc48f0808f258610ac924849f003e13fc33a88bf025a148c2a88d0a8077001411380090172011c046891901c22f0a009c005044e002401c89530ff61ec4003801d0ffa207c00982690076004416a80230ffe20dc025801f0c821d0c0c58339019e024403880dc80971104008801d05aa1a1400380a9044e0024002803912a61fec3d888010f821fe43d7858d080a46ec72d8a49013246e201dd1ad0712482c72d8156802700141138009002602e4023891901c2034a011c005003a004416a86850b1a01ac869820f2196089c004803912a61ff440f8247216224641388d2b01c2011c9bb867c803b0004003c00704dd005e0048818800f001c00b841b000a103408a94e9048202941a0945b29e9005e00382d1044e0024002803912a61fe441080170be600660088005103654bc1818019048206441354019800a53a200bc007000a434c80c8241081209ac7d090cc800f00240028819000e0f5402140078012170c1238203000a107419482f105fa0be40fb8019208d00160f18045044e00a4004801d000a402c77788010fb23dfc01b80111f9203d47b2826f05a2005c0034005803a00140228009005210747b14005808a09bc00e80290012091c10182f105fa0be419482d1006a1904b5589b7000a025c00480230e7a02c2011c41d1ea100760228227005e07e440087d90052004400e826f05a2008c846920521ea4a3c07a80168057092403a402385a200740158023009600ec06c87550016031a025d025080e4392011c2d1003a00ac011803b01b21d542c3822705e20bf417c8011136e013400581890a5e4cec8f9403b8b0e00740158227005e07e43ff88bd0ff220843d780290012091c10180112122416403484b10cd254bc7b684b50a1e1a5c071871120e21cdc31d88a129c5008e00e802b0052002412382f9204a03643aa96ab136e09ac1a090dd049201d49bb805a803b09bc00e80291ad1007601a8641065200a4004824704060bc417e82f900335aac4db80050a6a025a00bc4b129c90046008804511750046008822700fa0074008822700aa005c36694f0802f00240088db70586018c10582c713da1cfc1628947031e1ffc45e8089044e005c01d8235046e4012008c08105e2007436694f1058609bc011824128b60b1c4a382fd058a002409c82c101de00649ac952b02f6029402880110126011c0328f3f1bb9008e01180808077012c0274023803a1b34004801d274253c4163859b048e084c16282c304de4ffc134867300760afc4f0828d0086002417c93a1004602bc4f99269040d008e71c8e54803b007403e801d0046012c0138009058a0b1c4a3818f0ffe20dc161804f093e42bc423817100aa1434a78830300ae0dbc19a80810e7e27b202bc68100aa02041808a63066e16e49d3405585c60862027c009190a36dc040404b801201f452493270431007602182fd05f20bc416282c7055a007402585c300a6352a025c00912320c1a00ec2c705860ab417882f905fa002416280390096002448c8a491996298400e80530c8203b2025c2fd0b86045c0278009055a0bc417c82fd00a6009c16282c7128e063c3ff8837117a00e4161826f04d23d1418184170095014e091811d02561c0ca3481248097000c1b2800900a6012c47a80ed0e7e199433186191f96065a025d1c500963f92029c02700963f8a027c2fd0b860be417882c3055a00240b3804b004e105c8d6404b824604740958071024a1c0a024c06100be38e2021c065020e009c057804a8083028c041401b824e0182004c1e30466020411f801b0082018405294d12a6a516c2b1925f1d5a0024021805f1e89010600d80410466020411f94652a6a562c79b94d1009202dc2b181fb0ff22014022826b24be23a4961805104e2264408a9339049500f60dd8003024604ac08e80f90266032c09d86c50f0a03442ea401ba34208cc040823f1a3e519400d8061014a1544a2d817d038a00f49f080431d5a) (ReplayFast.packedGroup 4 0xbe41788009007a006600180a4802b0024032801527c2016404f807900ae006420b8046803345ac17882f9000a190420b806901c61cf404b80010091005611f801904dd0026021800905a259fc134804500de01c48d095b8801300c40138037002a021c037802d008a008c45d8008802b00c40138037002a011401188bb006600260048034802b009c01c80711b8e018a002c70122e60bf400a807f000a009203fc2fd002a001c03ec085010d0016002802680c3018403640638836008a010c06301c2037c010405384e2014a01ec27100790016002938e80ef001403b407b84e2246203cc005044501c60028f0680df00140f6406d800a140a034c0052901018e00295728007516c001405f800a561a02ec6cd0005016e00283d080af0014ab64055800a5512028c0052ac5013e002958e809b00141e2404b800a4472023c005227900ee0029160807300148894037800a425201ac005221d00c60029120805f00147c94023800a40aa010c0051ea50076002902e802f00148514013800a456c39e9158802300149498f971ed23d4c0048f86801f001400683cf205e452489180092135003600290372146458c8928009896201fa002c01103c600340078179000a078c0088009046a08dc10583911f8e163401b80f525ba20043ec800f04de)) (q (ReplayFast.packedGroup 3 0xb02006c00900d60bc417c8009048200a400285c3001a019400782d5055a014c00c400f8002002a006c03f0071002e004826f0052007a004c00d05f20bc4123800900ca002c02d806d00a2011404a807b28a226dc010805d0055002e006800900ca004c022967f1176002c00780770075003e949800f0021002e0058013801a091c004806500be013c9bb8054801b0034004806507420b44b3f91a104d256e400d809e801b019c00a8045047e22ec51c801300760c7c00b80330019004e178804504d6092413783412d5626dc17c800900ca00140118051012e01d400980df07960072011c04504de0d04b558005136e) (q (ReplayFast.packedGroup 2 0x2403280050222000c003400b800200240328005022201040409061066e021417787cd00c1002602180050002044402580050002020405181f101d601cc03e4007800e00ba001c0850003078c004806b001a001400481390052170c17c800b048a090417882e700ca013400082d5055a014c02e80031c1e) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33576 : (runProg 6 (evenMask 217) (s33576,get4 s33576 0) p33576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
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
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h46 h72 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z6867 u118 118),(R u1 Z4 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4587 u100 100),(R Z7621 u118 118),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1930 38),Z5192,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2739 113),(R Z6035 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3706,Z7019,(R (R Z190 u72 72) u100 100)⟩,⟨Z1153,(R Z4777 u72 72),Z7822,Z1153⟩,⟨Z2105,Z5311,Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R Z6230 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3976 u72 72) u76 76),(R Z7181 u82 82),(R u65 Z437 65)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z4893 u72 72),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2340,(R Z5614 u100 100),Z2340,Z2340⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6559,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u46 Z678 46),(R Z4216 u100 100),Z7382,(R u46 Z678 46)⟩,⟨Z1659,(R Z5040 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z5780 u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z6747,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,Z6895,(R u65 Z29 65)⟩,⟨Z966,Z4676,Z7712,Z966⟩,⟨Z1996,(R Z5248 u100 100),Z1996,Z1996⟩,⟨Z2829,Z6090,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7047 u82 82),(R u65 Z233 65)⟩,⟨Z1200,(R Z4810 u72 72),Z1200,Z1200⟩,⟨(R u46 Z2141 46),Z5452,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2997,Z6298,Z2997,Z2997⟩⟩,⟨⟨(R Z483 u26 26),(R Z4028 u72 72),(R (R Z7214 u82 82) u88 88),(R Z483 u26 26)⟩,⟨Z1494,(R Z4919 u76 76),Z1494,Z1494⟩,⟨(R u46 Z2358 46),Z5690,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3163 127),Z6605,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4344,(R Z7486 u118 118),(R Z722 u110 110)⟩,⟨(R Z1762 u100 100),Z5069,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2596 49),Z5847,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3295 127),Z6772,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,Z6931,(R u65 Z65 65)⟩,⟨(R u92 Z1005 92),(R (R Z4733 u72 72) u76 76),Z7748,(R u92 Z1005 92)⟩,⟨Z2030,Z5267,Z2030,Z2030⟩,⟨Z2872,Z6131,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z315 15),Z3826,Z7119,(R u15 Z315 15)⟩,⟨Z1287,(R Z4845 u72 72),Z1287,Z1287⟩,⟨(R u108 Z2178 108),(R Z5472 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3023 63),(R Z6379 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4080 u76 76),(R Z7256 u82 82),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4959 u76 76),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5726,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u46 Z3196 46),(R Z6667 u118 118),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u79 Z749 79),Z4456,(R Z7528 u88 88),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),Z5124,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,(R Z5899 u88 88),Z2645,Z2645⟩,⟨Z3357,(R Z6805 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,Z6993,(R u65 Z129 65)⟩,⟨Z1063,(R Z4755 u72 72),Z7781,Z1063⟩,⟨Z2047,Z5295,Z2047,Z2047⟩,⟨Z2912,(R Z6182 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z372,Z3861,Z7146,Z372⟩,⟨(R Z1366 u28 28),(R (R Z4863 u72 72) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2280 108),Z5505,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3073,Z6494,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z633 15),Z4140,(R (R Z7290 u82 82) u118 118),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5006 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z5751,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3239 63),Z6725,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4540,(R Z7565 u88 88),(R u15 Z768 15)⟩,⟨(R u38 Z1874 38),(R Z5152 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2686,Z5986,Z2686,Z2686⟩,⟨Z3437,Z6845,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z6873,(R u1 Z12 1)⟩,⟨Z935,Z4632,(R Z7632 u118 118),Z935⟩,⟨(R u38 Z1934 38),Z5215,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2750 u118 118),Z6050,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z194,Z3722,(R Z7025 u118 118),Z194⟩,⟨(R Z1176 u88 88),(R Z4781 u72 72),(R Z7840 u118 118),(R Z1176 u88 88)⟩,⟨Z2110,(R Z5433 u100 100),Z2110,Z2110⟩,⟨Z2976,Z6250,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),(R Z3990 u72 72),(R Z7192 u82 82),(R u65 Z447 65)⟩,⟨Z1464,(R Z4898 u72 72),Z1464,Z1464⟩,⟨(R Z2344 u110 110),Z5643,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3124,Z6566,Z3124,Z3124⟩⟩,⟨⟨(R u46 Z689 46),Z4236,(R Z7401 u88 88),(R u46 Z689 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z5784 u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R Z6753 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z6901 u82 82),Z35⟩,⟨Z971,Z4692,(R Z7730 u118 118),Z971⟩,⟨Z2006,Z5254,Z2006,Z2006⟩,⟨(R u127 Z2841 127),(R Z6096 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z3773,Z7058,Z247⟩,⟨(R Z1205 u22 22),(R Z4827 u72 72),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2145,Z5457,Z2145,Z2145⟩,⟨Z3003,Z6326,Z3003,Z3003⟩⟩,⟨⟨Z492,(R Z4040 u72 72),(R Z7226 u82 82),Z492⟩,⟨Z1500,(R Z4926 u76 76),Z1500,Z1500⟩,⟨(R u46 (R u38 Z2362 38) 46),Z5704,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨Z3175,(R Z6623 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z731 15),Z4360,(R (R Z7499 u88 88) u118 118),(R u15 Z731 15)⟩,⟨Z1785,Z5089,Z1785,Z1785⟩,⟨(R u49 Z2608 49),Z5852,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3300 127),Z6783,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z6950 u88 88),Z88⟩,⟨Z1023,(R (R Z4739 u72 72) u76 76),Z7756,Z1023⟩,⟨(R u38 Z2034 38),(R Z5273 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2882,Z6139,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z341 79),Z3831,(R Z7126 u118 118),(R u79 Z341 79)⟩,⟨(R u90 Z1320 90),(R (R Z4849 u72 72) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2209,Z5486,Z2209,Z2209⟩,⟨(R u63 Z3031 63),(R (R Z6395 u88 88) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4092 u76 76),(R Z7264 u82 82),(R u79 Z557 79)⟩,⟨(R u86 Z1535 86),(R Z4964 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5735,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,Z6706,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z754 79),Z4496,(R Z7536 u88 88),(R u79 Z754 79)⟩,⟨Z1822,Z5134,Z1822,Z1822⟩,⟨Z2664,Z5955,Z2664,Z2664⟩,⟨Z3392,(R Z6816 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3665,Z7000,Z146⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4760 u72 72),Z7795,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2055,Z5299,Z2055,Z2055⟩,⟨(R u49 Z2921 49),(R Z6195 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z377,Z3866,Z7152,Z377⟩,⟨(R u92 Z1376 92),(R (R Z4867 u72 72) u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5587,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6527 u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4160,(R Z7313 u88 88),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5010 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z5765 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R Z6731 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4550,Z7590,(R (R Z810 u72 72) u76 76)⟩,⟨Z1911,(R Z5156 u100 100),Z1911,Z1911⟩,⟨(R Z2696 u100 100),Z5998,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3454,Z6849,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z6884 u82 82),(R u65 Z21 65)⟩,⟨Z948,Z4648,Z7694,Z948⟩,⟨(R u46 (R u38 Z1938 38) 46),Z5220,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨Z2806,Z6066,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3749,(R Z7036 u118 118),(R u1 Z211 1)⟩,⟨Z1181,(R Z4801 u72 72),Z1181,Z1181⟩,⟨Z2121,Z5440,Z2121,Z2121⟩,⟨(R Z2987 u26 26),Z6259,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z455,(R Z4006 u72 72),(R (R Z7204 u82 82) u88 88),Z455⟩,⟨Z1471,(R Z4902 u72 72),Z1471,Z1471⟩,⟨(R u46 (R u38 Z2350 38) 46),Z5656,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u63 Z3128 63),Z6578,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,Z4247,Z7445,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5060,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z5788 u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),(R Z6757 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R Z6909 u82 82),(R u1 Z39 1)⟩,⟨Z977,Z4708,Z7738,Z977⟩,⟨Z2015,(R Z5258 u100 100),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6103 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3799,(R Z7085 u88 88),(R u86 Z281 86)⟩,⟨(R Z1259 u26 26),(R Z4832 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u46 Z2155 46),Z5461,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u90 Z3007 90),(R Z6358 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4046 u72 72),(R (R Z7246 u82 82) u118 118),(R u90 Z504 90)⟩,⟨Z1516,(R Z4932 u76 76),Z1516,Z1516⟩,⟨(R u46 (R u38 Z2366 38) 46),(R Z5710 u100 100),(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u46 Z3185 46),Z6629,(R u46 Z3185 46),(R u46 Z3185 46)⟩⟩,⟨⟨(R u15 Z738 15),Z4424,(R Z7515 u88 88),(R u15 Z738 15)⟩,⟨Z1789,Z5094,Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z5864,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,Z6792,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R Z6957 u88 88) u118 118),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R (R Z4744 u72 72) u76 76),Z7767,(R Z1046 u22 22)⟩,⟨Z2039,Z5286,Z2039,Z2039⟩,⟨Z2891,Z6158,Z2891,Z2891⟩⟩,⟨⟨(R Z349 u72 72),Z3847,Z7131,(R Z349 u72 72)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4854 u72 72),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u108 Z2218 108),Z5491,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3050 127),Z6410,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4104 u76 76),(R (R Z7270 u82 82) u118 118),(R Z586 u28 28)⟩,⟨(R u86 Z1540 86),(R Z4988 u76 76),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u108 Z2498 108),Z5741,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R (R Z3227 u110 110) u118 118),Z6713,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4514 u100 100),(R (R Z7544 u88 88) u118 118),(R u15 Z760 15)⟩,⟨Z1830,Z5140,Z1830,Z1830⟩,⟨Z2669,(R Z5962 u82 82),Z2669,Z2669⟩,⟨Z3399,Z6832,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3686,(R Z7007 u118 118),Z159⟩,⟨Z1129,(R Z4766 u72 72),Z7805,Z1129⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5303,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2940 113),(R Z6203 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R Z7161 u118 118),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z4881 u72 72),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u46 Z2300 46),Z5601,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3099,Z6539,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),Z4174,Z7344,(R u79 Z657 79)⟩,⟨Z1621,(R (R Z5016 u76 76) u100 100),Z1621,Z1621⟩,⟨(R u113 Z2533 113),(R Z5770 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),Z6737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4568 u100 100),Z7596,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),Z5176,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,Z6019,Z2700,Z2700⟩,⟨Z3463,Z6855,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6891,(R u65 Z25 65)⟩,⟨Z960,Z4660,Z7702,Z960⟩,⟨(R u46 (R u38 Z1942 38) 46),Z5243,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u63 Z2815 63),Z6074,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R Z7043 u82 82),(R u65 Z225 65)⟩,⟨Z1190,(R Z4806 u72 72),Z1190,Z1190⟩,⟨Z2133,Z5447,Z2133,Z2133⟩,⟨(R Z2991 u26 26),(R Z6286 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z472,(R Z4018 u72 72),(R (R Z7208 u82 82) u88 88),Z472⟩,⟨Z1482,(R Z4909 u76 76),Z1482,Z1482⟩,⟨(R u46 Z2354 46),Z5662,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u127 Z3152 127),(R Z6595 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z718,Z4324,Z7452,Z718⟩,⟨Z1758,Z5065,Z1758,Z1758⟩,⟨(R u113 Z2575 113),Z5825,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z6765 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R Z6915 u82 82) u118 118),(R u1 Z44 1)⟩,⟨Z986,Z4720,Z7742,Z986⟩,⟨Z2025,Z5263,Z2025,Z2025⟩,⟨Z2860,Z6118,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z302 15),Z3814,(R (R Z7093 u88 88) u118 118),(R u15 Z302 15)⟩,⟨(R u90 Z1265 90),(R Z4837 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2166 108),(R Z5468 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3011 90),(R Z6367 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4056 u76 76),(R Z7250 u82 82),(R u15 Z513 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4936 u76 76),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2401,(R Z5714 u100 100),Z2401,Z2401⟩,⟨Z3190,Z6651,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z744 79),Z4440,(R Z7522 u88 88),(R u79 Z744 79)⟩,⟨Z1810,Z5099,Z1810,Z1810⟩,⟨(R u113 Z2633 113),Z5871,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,(R Z6798 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z6969 u118 118),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),(R (R Z4749 u72 72) u76 76),(R Z7774 u118 118),(R u86 Z1053 86)⟩,⟨(R u38 Z2043 38),Z5290,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6166,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z365,Z3857,Z7138,Z365⟩,⟨Z1355,(R Z4858 u72 72),Z1355,Z1355⟩,⟨Z2241,Z5500,Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6426,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4114 u76 76),(R (R Z7276 u82 82) u118 118),(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5001 u76 76),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2514 49),Z5747,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),Z6721,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4528,(R Z7551 u88 88),(R u15 Z764 15)⟩,⟨(R Z1839 u44 44),Z5145,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2673,Z5970,Z2673,Z2673⟩,⟨Z3418,Z6839,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z164,Z3699,Z7013,Z164⟩,⟨Z1136,(R Z4772 u72 72),Z7816,Z1136⟩,⟨Z2083,Z5307,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6222 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3885,(R Z7172 u118 118),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z4886 u72 72),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2314,Z5606,Z2314,Z2314⟩,⟨Z3108,Z6543,Z3108,Z3108⟩⟩,⟨⟨Z669,Z4188,(R Z7360 u118 118),Z669⟩,⟨Z1630,(R (R Z5020 u76 76) u100 100),Z1630,Z1630⟩,⟨(R u113 Z2537 113),(R Z5774 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),Z6741,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4577 u100 100),Z7611,(R (R Z885 u22 22) u26 26)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z5188,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u49 Z2717 49),Z6027,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3488,(R Z6861 u118 118),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z6868,(R u1 Z5 1)⟩,⟨Z917,(R Z4588 u100 100),Z7622,Z917⟩,⟨(R u38 Z1931 38),Z5211,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2743 113),Z6042,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3716,(R Z7020 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1154,(R Z4778 u72 72),(R Z7830 u118 118),Z1154⟩,⟨Z2107,Z5312,Z2107,Z2107⟩,⟨Z2961,(R Z6231 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R Z3978 u72 72),(R Z7185 u82 82),(R u65 Z440 65)⟩,⟨Z1447,(R Z4894 u72 72),Z1447,Z1447⟩,⟨Z2341,(R Z5615 u100 100),Z2341,Z2341⟩,⟨(R u108 Z3114 108),(R Z6562 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u46 Z681 46),Z4224,(R Z7386 u118 118),(R u46 Z681 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z5781 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R Z6748 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,Z6898,(R u65 Z30 65)⟩,⟨Z967,Z4680,Z7715,Z967⟩,⟨Z2001,Z5251,Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6091,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R Z7050 u82 82),(R u65 Z237 65)⟩,⟨Z1201,(R Z4811 u72 72),Z1201,Z1201⟩,⟨(R u46 Z2142 46),Z5453,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u90 Z2998 90),Z6310,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4032 u72 72),(R Z7218 u82 82),(R Z484 u26 26)⟩,⟨Z1495,(R Z4920 u76 76),Z1495,Z1495⟩,⟨(R u46 (R u38 Z2359 38) 46),Z5692,(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u127 Z3164 127),Z6606,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4348,(R Z7488 u118 118),(R Z723 u110 110)⟩,⟨(R Z1763 u102 102),Z5070,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2597 49),Z5848,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),Z6776,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z6945,(R u65 Z66 65)⟩,⟨Z1006,(R (R Z4734 u72 72) u76 76),Z7751,Z1006⟩,⟨(R u38 Z2031 38),(R Z5269 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2875,Z6134,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z318 15),Z3828,Z7120,(R u15 Z318 15)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4846 u72 72),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2182,Z5481,Z2182,Z2182⟩,⟨(R u63 Z3024 63),(R Z6390 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4082 u76 76) u100 100),(R Z7258 u82 82),(R u79 Z550 79)⟩,⟨(R u90 Z1532 90),(R Z4960 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5730,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u46 Z3197 46),Z6670,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4476 u100 100),(R (R Z7529 u88 88) u118 118),(R u79 Z750 79)⟩,⟨Z1817,Z5127,Z1817,Z1817⟩,⟨Z2647,Z5915,Z2647,Z2647⟩,⟨Z3359,Z6808,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z6994,(R u65 Z130 65)⟩,⟨Z1075,(R Z4756 u72 72),Z7784,Z1075⟩,⟨Z2048,Z5296,Z2048,Z2048⟩,⟨(R u49 Z2914 49),(R Z6183 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z374,Z3862,Z7149,Z374⟩,⟨(R u92 Z1369 92),(R (R Z4864 u72 72) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5506,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3082,Z6510,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),Z4144,(R Z7291 u82 82),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5007 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z5752,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),Z6728,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4544,(R (R Z7566 u88 88) u118 118),(R u79 Z787 79)⟩,⟨(R u38 Z1879 38),(R Z5153 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2691,Z5990,Z2691,Z2691⟩,⟨Z3439,(R Z6846 u118 118),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z6881 u118 118),(R u1 Z18 1)⟩,⟨Z938,Z4636,Z7688,Z938⟩,⟨(R u46 (R u38 Z1935 38) 46),Z5216,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u38 Z2767 38),Z6062,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3724,Z7026,(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R Z4782 u72 72),Z7841,(R Z1177 u88 88)⟩,⟨Z2112,Z5436,Z2112,Z2112⟩,⟨Z2977,Z6254,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R Z3992 u72 72),(R Z7195 u82 82),(R u65 Z449 65)⟩,⟨Z1465,(R Z4899 u72 72),Z1465,Z1465⟩,⟨(R Z2345 u110 110),Z5649,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3125 63),Z6567,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u46 Z690 46),Z4240,(R Z7404 u88 88),(R u46 Z690 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z5785 u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R Z6754 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R (R Z6903 u82 82) u88 88),(R u1 Z36 1)⟩,⟨Z973,Z4696,(R Z7732 u118 118),Z973⟩,⟨Z2007,Z5255,Z2007,Z2007⟩,⟨(R u127 Z2846 127),Z6098,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3774,Z7067,(R u38 Z256 38)⟩,⟨(R Z1208 u22 22),(R (R Z4828 u72 72) u100 100),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2146,Z5458,Z2146,Z2146⟩,⟨(R u90 Z3004 90),(R Z6342 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4042 u72 72),(R Z7240 u82 82),(R u90 Z495 90)⟩,⟨Z1503,(R (R Z4927 u76 76) u100 100),Z1503,Z1503⟩,⟨(R u46 (R u38 Z2363 38) 46),Z5706,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨Z3177,(R Z6624 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z732 15),Z4362,(R Z7500 u88 88),(R u15 Z732 15)⟩,⟨Z1786,Z5090,Z1786,Z1786⟩,⟨(R u49 Z2609 49),Z5853,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3316,Z6784,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R Z6951 u88 88),(R u1 Z89 1)⟩,⟨Z1038,(R (R Z4740 u72 72) u76 76),(R Z7757 u118 118),Z1038⟩,⟨Z2035,(R Z5274 u100 100),Z2035,Z2035⟩,⟨Z2883,Z6143,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z343 79),Z3832,Z7128,(R u79 Z343 79)⟩,⟨(R u90 Z1321 90),(R Z4851 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2212 u44 44),Z5487,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6398 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4096 u76 76),(R Z7265 u82 82),(R Z562 u76 76)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z4965 u76 76),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2454,Z5736,Z2454,Z2454⟩,⟨(R (R Z3224 u110 110) u118 118),Z6707,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z757 79),Z4500,(R (R Z7537 u88 88) u118 118),(R u79 Z757 79)⟩,⟨Z1824,Z5135,Z1824,Z1824⟩,⟨Z2665,Z5957,Z2665,Z2665⟩,⟨Z3394,Z6817,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z149,Z3680,Z7001,Z149⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4761 u72 72),(R Z7796 u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2064,Z5300,Z2064,Z2064⟩,⟨(R u49 Z2927 49),(R Z6198 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z378,Z3868,Z7155,Z378⟩,⟨Z1381,(R Z4877 u72 72),Z1381,Z1381⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5588 u100 100),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6534,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4164,(R Z7317 u88 88),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5011 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z5766 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),Z6732,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4552,Z7591,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1917,Z5169,Z1917,Z1917⟩,⟨(R Z2697 u100 100),Z6006,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3456,Z6850,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R Z6887 u88 88),(R u65 Z22 65)⟩,⟨Z949,Z4652,(R Z7695 u118 118),Z949⟩,⟨(R u46 (R u38 Z1939 38) 46),Z5221,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R u63 Z2808 63),Z6067,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3756,(R Z7037 u82 82),(R u1 Z212 1)⟩,⟨Z1187,(R Z4802 u72 72),Z1187,Z1187⟩,⟨Z2122,Z5441,Z2122,Z2122⟩,⟨(R Z2988 u26 26),Z6270,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z459,(R Z4008 u72 72),(R (R Z7205 u82 82) u88 88),Z459⟩,⟨Z1478,(R Z4903 u72 72),Z1478,Z1478⟩,⟨(R u46 Z2351 46),Z5659,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3139 63),Z6579,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z708,Z4248,Z7446,Z708⟩,⟨Z1712,Z5061,Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z5820,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R Z6761 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z6910 u82 82),(R u1 Z40 1)⟩,⟨Z980,Z4712,(R Z7739 u118 118),Z980⟩,⟨Z2016,Z5260,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6106,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3800,(R Z7088 u88 88),(R u86 Z290 86)⟩,⟨(R Z1260 u26 26),(R Z4834 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2156,Z5462,Z2156,Z2156⟩,⟨Z3008,(R Z6362 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z505 90),(R Z4047 u72 72),(R Z7247 u82 82),(R u90 Z505 90)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4933 u76 76),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u46 Z2367 46),(R Z5711 u100 100),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3186,Z6631,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z741 15),Z4428,(R Z7519 u88 88),(R u15 Z741 15)⟩,⟨Z1791,Z5095,Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z5865,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3323,(R Z6795 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R Z6958 u88 88),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R (R Z4746 u72 72) u76 76),(R Z7768 u118 118),(R Z1048 u22 22)⟩,⟨Z2040,Z5287,Z2040,Z2040⟩,⟨Z2902,Z6159,Z2902,Z2902⟩⟩,⟨⟨Z356,Z3848,Z7134,Z356⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4855 u72 72),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u108 Z2219 108),Z5492,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),Z6411,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4106 u76 76),(R Z7271 u82 82),(R (R Z588 u28 28) u44 44)⟩,⟨(R u86 Z1541 86),(R Z4991 u76 76),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2504 u110 110),Z5742,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6714 u82 82),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4516 u100 100),(R Z7546 u88 88),(R u15 Z761 15)⟩,⟨Z1831,Z5141,Z1831,Z1831⟩,⟨Z2670,(R Z5963 u82 82),Z2670,Z2670⟩,⟨Z3412,Z6836,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3688,Z7008,Z160⟩,⟨Z1130,(R Z4767 u72 72),(R Z7806 u118 118),Z1130⟩,⟨(R (R Z2080 u72 72) u102 102),Z5304,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2943 113),(R Z6207 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,Z7162,(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4882 u72 72),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u46 Z2303 46),Z5602,(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u108 Z3100 108),Z6540,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4176,Z7350,(R u79 Z658 79)⟩,⟨(R Z1627 u28 28),(R (R Z5017 u76 76) u100 100),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2534 113),(R Z5771 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),Z6738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4572 u100 100),(R Z7603 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z5177,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),(R Z6022 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3464,Z6856,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,Z6892,(R u65 Z26 65)⟩,⟨Z961,Z4664,Z7706,Z961⟩,⟨(R u38 Z1943 38),Z5245,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2820 63),Z6075,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R Z7044 u82 82),(R u65 Z226 65)⟩,⟨Z1191,(R Z4807 u72 72),Z1191,Z1191⟩,⟨Z2134,Z5448,Z2134,Z2134⟩,⟨Z2992,(R Z6287 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z480 u26 26),(R Z4020 u72 72),(R (R Z7209 u82 82) u88 88),(R Z480 u26 26)⟩,⟨Z1490,(R Z4910 u76 76),Z1490,Z1490⟩,⟨(R u46 Z2355 46),(R Z5668 u100 100),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u127 Z3153 127),Z6598,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4328,Z7458,(R Z719 u110 110)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5066,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5835,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u127 Z3292 127),Z6768,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R Z6916 u82 82),(R u1 Z45 1)⟩,⟨Z989,Z4724,Z7745,Z989⟩,⟨Z2027,Z5264,Z2027,Z2027⟩,⟨Z2866,Z6119,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z308 15),Z3816,(R Z7094 u88 88),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),(R Z4838 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2171,(R Z5469 u100 100),Z2171,Z2171⟩,⟨Z3012,(R Z6370 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z518 15),(R Z4064 u76 76),(R Z7251 u82 82),(R u15 Z518 15)⟩,⟨(R u90 Z1527 90),(R Z4953 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5715 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3192,Z6662,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z745 79),Z4444,(R Z7523 u88 88),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),Z5100,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),Z5872,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R Z6799 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z6970,(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R (R Z4750 u72 72) u76 76),Z7776,(R u86 Z1057 86)⟩,⟨(R u38 Z2044 38),Z5291,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6170 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z366,Z3858,Z7142,Z366⟩,⟨Z1356,(R (R Z4860 u72 72) u100 100),Z1356,Z1356⟩,⟨(R u108 Z2269 108),Z5501,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3063 127),Z6438,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4116 u76 76),(R Z7277 u82 82),(R u15 Z622 15)⟩,⟨(R u86 Z1546 86),(R (R Z5002 u76 76) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2515 49),Z5748,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z6722,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4532,(R (R Z7555 u88 88) u118 118),(R u15 Z765 15)⟩,⟨(R Z1843 u44 44),Z5146,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2678,(R Z5974 u88 88),Z2678,Z2678⟩,⟨Z3420,Z6840,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z165,Z3701,(R Z7014 u118 118),Z165⟩,⟨Z1141,(R Z4773 u72 72),(R Z7817 u118 118),Z1141⟩,⟨Z2084,Z5308,Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z6223 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3886,(R (R Z7174 u82 82) u88 88),(R u1 Z424 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4887 u72 72),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2315,Z5607,Z2315,Z2315⟩,⟨(R u108 Z3109 108),Z6546,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z671,Z4196,Z7363,Z671⟩,⟨(R Z1631 u28 28),(R Z5033 u76 76),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2538 113),(R Z5776 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),Z6742,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4579 u100 100),Z7612,(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1927 38),Z5189,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2718 49),Z6030,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3489,Z6862,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z6871,(R u1 Z8 1)⟩,⟨Z922,Z4624,(R Z7630 u118 118),Z922⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z5212 u100 100),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u113 Z2744 113),(R Z6045 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3719,Z7021,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1167,(R Z4779 u72 72),Z7831,Z1167⟩,⟨Z2108,Z5431,Z2108,Z2108⟩,⟨Z2965,(R Z6238 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z3980 u72 72),(R (R Z7186 u82 82) u118 118),(R u65 Z441 65)⟩,⟨Z1452,(R Z4896 u72 72),Z1452,Z1452⟩,⟨(R Z2342 u110 110),(R Z5616 u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6563 u118 118),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z683,Z4228,(R Z7395 u118 118),Z683⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z5782 u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z6899 u118 118),(R u65 Z32 65)⟩,⟨Z969,Z4684,Z7717,Z969⟩,⟨Z2002,Z5252,Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R Z6094 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,(R (R Z7051 u82 82) u118 118),(R u65 Z238 65)⟩,⟨Z1202,(R Z4812 u72 72),Z1202,Z1202⟩,⟨(R u46 Z2143 46),(R Z5454 u100 100),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u90 Z3001 90),Z6311,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4034 u72 72),(R Z7224 u82 82),(R Z485 u26 26)⟩,⟨Z1496,(R Z4922 u76 76),Z1496,Z1496⟩,⟨(R u46 Z2360 46),Z5698,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3165 127),Z6607,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4352,(R Z7491 u88 88),(R u15 Z728 15)⟩,⟨Z1765,Z5071,Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z5850,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3298 127),(R Z6777 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z6946 u88 88),(R u65 Z68 65)⟩,⟨(R u92 Z1016 92),(R (R Z4736 u72 72) u76 76),(R Z7752 u118 118),(R u92 Z1016 92)⟩,⟨(R u38 Z2032 38),(R Z5270 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2878,Z6135,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z320 15),Z3829,Z7121,(R u15 Z320 15)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4847 u72 72),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2187 u110 110),Z5484,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3025 63),(R Z6391 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4084 u76 76) u100 100),(R Z7262 u82 82),(R u79 Z551 79)⟩,⟨(R u90 Z1533 90),(R Z4962 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5731,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,(R Z6702 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),Z4484,(R Z7530 u88 88),(R u79 Z751 79)⟩,⟨Z1819,(R Z5128 u100 100),Z1819,Z1819⟩,⟨Z2652,Z5951,Z2652,Z2652⟩,⟨Z3372,Z6812,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3660,Z6998,Z139⟩,⟨(R u86 Z1110 86),(R Z4757 u72 72),(R Z7785 u118 118),(R u86 Z1110 86)⟩,⟨Z2049,Z5297,Z2049,Z2049⟩,⟨(R u49 Z2917 49),(R Z6190 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z375,Z3863,(R Z7150 u118 118),Z375⟩,⟨(R u92 Z1371 92),(R (R Z4865 u72 72) u100 100),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5507,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3092 u44 44),Z6522,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z643,Z4148,(R (R Z7292 u82 82) u118 118),Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5008 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z5763 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3242 63),(R Z6729 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4546,(R Z7586 u118 118),(R u79 Z788 79)⟩,⟨(R u38 Z1880 38),(R Z5154 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2694 u100 100),Z5991,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3446,Z6847,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z6882,(R u65 Z19 65)⟩,⟨Z940,Z4640,Z7689,Z940⟩,⟨(R u38 Z1936 38),Z5218,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2770 38),Z6063,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3742,(R Z7034 u118 118),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z4783 u72 72),(R Z7842 u118 118),(R Z1179 u88 88)⟩,⟨Z2113,Z5437,Z2113,Z2113⟩,⟨Z2979,Z6255,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z450 65),(R Z4000 u72 72),(R (R Z7200 u82 82) u118 118),(R u65 Z450 65)⟩,⟨Z1466,(R Z4900 u72 72),Z1466,Z1466⟩,⟨Z2347,Z5651,Z2347,Z2347⟩,⟨(R u63 Z3126 63),Z6570,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z692,Z4244,Z7422,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5056 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z5786 u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),(R Z6755 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z6907 u82 82),(R u1 Z37 1)⟩,⟨Z974,Z4700,Z7733,Z974⟩,⟨Z2009,Z5256,Z2009,Z2009⟩,⟨(R u127 Z2847 127),Z6099,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3793,Z7072,(R u38 Z262 38)⟩,⟨Z1235,(R Z4830 u72 72),Z1235,Z1235⟩,⟨(R u46 Z2153 46),Z5459,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3005,Z6346,Z3005,Z3005⟩⟩,⟨⟨(R u90 Z502 90),(R Z4044 u72 72),(R Z7241 u82 82),(R u90 Z502 90)⟩,⟨Z1504,(R Z4929 u76 76),Z1504,Z1504⟩,⟨(R u46 Z2364 46),Z5707,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3182,Z6626,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z735 15),Z4364,(R Z7512 u88 88),(R u15 Z735 15)⟩,⟨Z1787,Z5091,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z5854,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,Z6790,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R Z6952 u88 88),(R u1 Z91 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z4741 u72 72) u76 76) u100 100),Z7758,(R Z1044 u22 22)⟩,⟨Z2036,(R Z5275 u100 100),Z2036,Z2036⟩,⟨Z2884,Z6146,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z344 79),Z3842,Z7129,(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),(R Z4852 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2214 u44 44),Z5488,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3042,(R Z6399 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z567,(R Z4098 u76 76),(R Z7266 u82 82),Z567⟩,⟨(R u90 Z1538 90),(R Z4980 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2479 u44 44),Z5737,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3225 u118 118),(R Z6710 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z758,Z4504,(R Z7538 u88 88),Z758⟩,⟨Z1825,Z5136,Z1825,Z1825⟩,⟨Z2666,Z5958,Z2666,Z2666⟩,⟨Z3395,Z6829,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3683,Z7002,Z152⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4764 u72 72),(R Z7801 u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5301,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2930 49),(R Z6199 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z379,Z3874,(R Z7156 u118 118),Z379⟩,⟨Z1393,(R Z4879 u72 72),Z1393,Z1393⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5595,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6535,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4168,Z7331,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5013 u76 76) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z5767 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),Z6733,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4560 u100 100),Z7594,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z5173,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2698 u100 100),Z6007,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3460,Z6853,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,Z6888,(R u65 Z23 65)⟩,⟨Z950,Z4656,Z7696,Z950⟩,⟨(R u38 Z1940 38),Z5236,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2811 63),Z6070,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R (R Z7039 u82 82) u88 88),(R u1 Z213 1)⟩,⟨Z1188,(R (R Z4803 u72 72) u100 100),Z1188,Z1188⟩,⟨Z2130,Z5442,Z2130,Z2130⟩,⟨(R Z2989 u26 26),Z6282,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z463,(R (R Z4010 u72 72) u100 100),(R (R Z7206 u82 82) u88 88),Z463⟩,⟨Z1479,(R Z4904 u76 76),Z1479,Z1479⟩,⟨(R u46 Z2352 46),Z5660,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3140 63),Z6591,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z711,Z4252,Z7450,Z711⟩,⟨(R u38 Z1723 38),Z5062,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2569 113),Z5823,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R Z6911 u82 82),(R u1 Z41 1)⟩,⟨Z982,Z4716,Z7740,Z982⟩,⟨Z2019,Z5261,Z2019,Z2019⟩,⟨Z2855,Z6110,Z2855,Z2855⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3810,(R Z7089 u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 Z1262 90),(R Z4835 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2164 108),Z5463,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u90 Z3009 90),(R Z6363 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4048 u72 72),(R Z7248 u82 82),(R Z507 u76 76)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4934 u76 76),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u46 (R u38 Z2368 38) 46),(R Z5712 u100 100),(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨Z3188,(R Z6647 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z742 79),(R Z4432 u100 100),(R (R Z7520 u88 88) u118 118),(R u79 Z742 79)⟩,⟨Z1808,Z5096,Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z5866,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,(R Z6796 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z6961,(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),(R (R Z4747 u72 72) u76 76),Z7769,(R u86 Z1051 86)⟩,⟨(R u38 Z2041 38),Z5288,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2906 u118 118),(R Z6162 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z359,Z3849,(R Z7135 u118 118),Z359⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4856 u72 72),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u108 Z2223 108),Z5493,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),Z6414,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4108 u76 76),(R Z7272 u82 82),(R (R Z590 u28 28) u44 44)⟩,⟨Z1542,(R Z4999 u76 76),Z1542,Z1542⟩,⟨(R u49 Z2509 49),Z5743,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3229 u110 110) u118 118),Z6715,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z762 15),Z4524,(R Z7549 u88 88),(R u15 Z762 15)⟩,⟨Z1834,Z5143,Z1834,Z1834⟩,⟨Z2671,Z5966,Z2671,Z2671⟩,⟨Z3413,(R Z6837 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z161,Z3691,Z7009,Z161⟩,⟨Z1133,(R Z4769 u72 72),Z7807,Z1133⟩,⟨(R (R Z2081 u72 72) u100 100),Z5305,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u113 Z2946 113),(R Z6210 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7170 u118 118),(R u1 Z414 1)⟩,⟨(R u92 Z1425 92),(R Z4883 u72 72),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u46 Z2304 46),Z5603,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u108 Z3105 108),Z6541,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4180,Z7352,(R u79 Z659 79)⟩,⟨(R Z1628 u28 28),(R (R Z5018 u76 76) u100 100),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2535 113),(R Z5772 u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),Z6739,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4574 u100 100),Z7604,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5183,Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z6023 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z6857,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,Z6893,(R u65 Z27 65)⟩,⟨Z964,Z4668,(R Z7710 u118 118),Z964⟩,⟨(R u46 (R u38 Z1944 38) 46),Z5246,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R u63 Z2824 63),Z6078,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7045 u82 82),(R u65 Z227 65)⟩,⟨Z1192,(R Z4808 u72 72),Z1192,Z1192⟩,⟨Z2135,Z5450,Z2135,Z2135⟩,⟨Z2994,Z6290,Z2994,Z2994⟩⟩,⟨⟨Z481,(R Z4024 u72 72),(R (R Z7212 u82 82) u88 88),Z481⟩,⟨Z1491,(R (R Z4911 u76 76) u100 100),Z1491,Z1491⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z5669 u100 100),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u127 Z3154 127),Z6599,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4330 u100 100),(R Z7459 u118 118),(R Z720 u110 110)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5067,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2594,Z5844,Z2594,Z2594⟩,⟨(R u127 Z3293 127),Z6769,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R Z6918 u88 88),(R u65 Z62 65)⟩,⟨(R Z995 u28 28),Z4728,(R Z7746 u118 118),(R Z995 u28 28)⟩,⟨Z2028,Z5265,Z2028,Z2028⟩,⟨Z2870,Z6126,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),Z3820,Z7106,(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R (R Z4839 u72 72) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2176 108),(R Z5470 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3018,(R Z6373 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),(R Z4076 u76 76),(R Z7254 u82 82),(R u15 Z519 15)⟩,⟨(R u86 Z1528 86),(R Z4955 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5716 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u46 Z3194 46),Z6663,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u79 Z747 79),Z4452,(R Z7524 u88 88),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z5101,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),Z5879,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,(R Z6803 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z6989,(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),(R Z4751 u72 72),Z7779,(R u86 Z1058 86)⟩,⟨(R u38 Z2045 38),Z5293,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2910 u88 88),(R Z6174 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z367,Z3859,(R Z7143 u118 118),Z367⟩,⟨Z1357,(R (R Z4861 u72 72) u100 100),Z1357,Z1357⟩,⟨(R u108 Z2271 108),Z5503,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3068,(R Z6442 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),(R Z4120 u76 76),(R (R Z7281 u82 82) u118 118),(R u15 Z630 15)⟩,⟨Z1553,(R Z5004 u76 76),Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z5749,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3236 63),Z6723,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4536,(R Z7556 u88 88),(R u15 Z766 15)⟩,⟨(R Z1844 u44 44),Z5147,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2680,Z5978,Z2680,Z2680⟩,⟨Z3432,Z6841,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3703,Z7015,(R (R Z188 u72 72) u76 76)⟩,⟨Z1142,(R (R Z4774 u72 72) u100 100),Z7820,Z1142⟩,⟨Z2095,Z5309,Z2095,Z2095⟩,⟨(R u113 Z2955 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3966,(R Z7177 u82 82),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4888 u72 72),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2338,(R Z5611 u100 100),Z2338,Z2338⟩,⟨(R u108 Z3111 108),Z6547,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z676,Z4204,Z7370,Z676⟩,⟨(R u92 Z1644 92),(R Z5034 u76 76),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2540 113),(R Z5778 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),Z6745,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4580 u100 100),(R Z7616 u118 118),(R Z887 u22 22)⟩,⟨(R u38 Z1928 38),Z5190,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2719 49),Z6031,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,Z6863,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R Z6872 u118 118),(R u1 Z9 1)⟩,⟨Z934,Z4628,Z7631,Z934⟩,⟨(R u46 (R u38 Z1933 38) 46),Z5214,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u113 Z2745 113),(R Z6046 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3721,Z7024,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1168,(R Z4780 u72 72),(R Z7832 u118 118),Z1168⟩,⟨Z2109,Z5432,Z2109,Z2109⟩,⟨Z2966,Z6242,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),(R Z3984 u72 72),(R Z7187 u82 82),(R u65 Z446 65)⟩,⟨Z1453,(R Z4897 u72 72),Z1453,Z1453⟩,⟨(R Z2343 u110 110),Z5635,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u108 (R u92 Z3117 92) 108),(R Z6564 u118 118),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z688,Z4232,(R Z7397 u118 118),Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5052 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z5783 u100 100),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),(R Z6751 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z6900,(R u65 Z34 65)⟩,⟨Z970,Z4688,(R Z7721 u118 118),Z970⟩,⟨Z2004,Z5253,Z2004,Z2004⟩,⟨(R u127 Z2840 127),(R Z6095 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R Z7052 u82 82),(R u65 Z239 65)⟩,⟨(R Z1204 u22 22),(R Z4826 u72 72),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2144,Z5456,Z2144,Z2144⟩,⟨Z3002,Z6318,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z491 90),(R Z4036 u72 72),(R (R Z7225 u82 82) u118 118),(R u90 Z491 90)⟩,⟨Z1497,(R Z4925 u76 76),Z1497,Z1497⟩,⟨(R u46 Z2361 46),Z5700,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3166 127),(R Z6622 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4356,(R Z7494 u88 88),(R u15 Z730 15)⟩,⟨Z1770,Z5072,Z1770,Z1770⟩,⟨(R u49 Z2607 49),Z5851,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3299 127),Z6778,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z6949 u88 88),(R u65 Z70 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4738 u72 72) u76 76),Z7753,(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2033 38),(R Z5272 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2880,Z6138,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z340 79),Z3830,Z7125,(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4848 u72 72),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2189,Z5485,Z2189,Z2189⟩,⟨(R u63 Z3030 63),(R (R Z6394 u88 88) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4090 u76 76),(R (R Z7263 u82 82) u118 118),(R u79 Z556 79)⟩,⟨(R u86 Z1534 86),(R Z4963 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5734,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3210,(R Z6703 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z752 79),Z4488,(R Z7532 u88 88),(R u79 Z752 79)⟩,⟨Z1821,Z5131,Z1821,Z1821⟩,⟨Z2658,Z5954,Z2658,Z2658⟩,⟨Z3378,Z6815,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3661,(R Z6999 u118 118),Z141⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z4758 u72 72) u100 100),(R Z7794 u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2050,Z5298,Z2050,Z2050⟩,⟨(R u49 Z2920 49),(R Z6194 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z376,Z3864,Z7151,Z376⟩,⟨(R u92 Z1375 92),(R (R Z4866 u72 72) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5508,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R Z3093 u28 28),(R Z6526 u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4152 u100 100),(R Z7310 u88 88),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5009 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z5764 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z6730,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4548,Z7589,(R u79 Z794 79)⟩,⟨Z1897,(R Z5155 u100 100),Z1897,Z1897⟩,⟨Z2695,Z5994,Z2695,Z2695⟩,⟨Z3451,Z6848,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R Z6883 u118 118),(R u65 Z20 65)⟩,⟨Z941,Z4644,Z7690,Z941⟩,⟨(R u38 Z1937 38),Z5219,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2775 u22 22),Z6064,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3745,Z7035,(R u1 Z206 1)⟩,⟨(R Z1180 u88 88),(R Z4800 u72 72),(R Z7852 u118 118),(R Z1180 u88 88)⟩,⟨Z2115,Z5439,Z2115,Z2115⟩,⟨Z2986,Z6258,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),(R Z4004 u72 72),(R (R Z7202 u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1470,(R Z4901 u72 72),Z1470,Z1470⟩,⟨(R u46 Z2349 46),(R Z5653 u100 100),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u63 Z3127 63),Z6575,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4246,Z7444,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5058,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z5787 u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R Z6756 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z6908 u82 82),(R u1 Z38 1)⟩,⟨Z976,Z4704,Z7734,Z976⟩,⟨Z2010,Z5257,Z2010,Z2010⟩,⟨(R u127 Z2849 127),(R Z6102 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3794,(R Z7084 u88 88),(R Z268 u22 22)⟩,⟨(R Z1256 u26 26),(R Z4831 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u46 Z2154 46),Z5460,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u90 Z3006 90),(R Z6350 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z503,(R Z4045 u72 72),(R Z7245 u82 82),Z503⟩,⟨Z1510,(R Z4930 u76 76),Z1510,Z1510⟩,⟨(R u46 (R u38 Z2365 38) 46),(R Z5709 u100 100),(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨Z3184,Z6627,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z737 15),Z4368,(R Z7514 u88 88),(R u15 Z737 15)⟩,⟨Z1788,(R Z5092 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z5863,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,(R Z6791 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R Z6956 u88 88),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R (R Z4743 u72 72) u76 76),(R Z7766 u118 118),(R Z1045 u22 22)⟩,⟨Z2037,(R Z5276 u100 100),Z2037,Z2037⟩,⟨Z2885,Z6147,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z346 79),Z3843,Z7130,(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4853 u72 72),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u108 Z2217 108),Z5490,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3049 127),Z6406,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z576,(R Z4100 u76 76),(R Z7269 u82 82),Z576⟩,⟨(R u90 Z1539 90),(R Z4985 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u108 Z2497 108),Z5740,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R Z3226 u110 110),(R Z6711 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z759 15),Z4508,(R Z7539 u88 88),(R u15 Z759 15)⟩,⟨Z1828,(R Z5138 u100 100),Z1828,Z1828⟩,⟨Z2667,Z5959,Z2667,Z2667⟩,⟨Z3397,Z6830,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3684,Z7006,Z158⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4765 u72 72),Z7802,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5302,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R Z6202 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z3875,Z7157,Z406⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4880 u72 72),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2295,(R Z5598 u100 100),Z2295,Z2295⟩,⟨(R (R Z3097 u28 28) u44 44),Z6538,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4172,Z7343,(R u79 Z656 79)⟩,⟨Z1606,(R (R Z5014 u76 76) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R Z5768 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),Z6735,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4564 u100 100),(R Z7595 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),Z5175,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2699 u100 100),Z6018,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3462,(R Z6854 u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z6890,(R u65 Z24 65)⟩,⟨Z951,Z4658,Z7698,Z951⟩,⟨(R u46 (R u38 Z1941 38) 46),(R Z5237 u100 100),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u63 Z2814 63),Z6072,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R Z7042 u82 82),(R u65 Z221 65)⟩,⟨Z1189,(R Z4805 u72 72),Z1189,Z1189⟩,⟨Z2131,Z5443,Z2131,Z2131⟩,⟨(R Z2990 u26 26),Z6283,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z470,(R (R Z4012 u72 72) u100 100),(R (R Z7207 u82 82) u88 88),Z470⟩,⟨Z1481,(R Z4906 u76 76),Z1481,Z1481⟩,⟨(R u46 (R u38 Z2353 38) 46),Z5661,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u127 Z3151 127),(R Z6594 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z714,Z4320,(R Z7451 u118 118),Z714⟩,⟨Z1736,(R Z5063 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2570 113),Z5824,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),(R Z6763 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R Z6914 u82 82),(R u1 Z43 1)⟩,⟨Z983,Z4718,Z7741,Z983⟩,⟨Z2024,Z5262,Z2024,Z2024⟩,⟨Z2859,(R Z6114 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z300,Z3813,(R Z7092 u88 88),Z300⟩,⟨(R u90 Z1264 90),(R Z4836 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2165 108),(R Z5466 u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z3010 90),(R Z6366 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z512,(R Z4052 u76 76),(R Z7249 u82 82),Z512⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4935 u76 76),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u46 Z2371 46),(R Z5713 u100 100),(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨(R u46 Z3189 46),(R Z6648 u118 118),(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨(R u79 Z743 79),Z4438,(R Z7521 u88 88),(R u79 Z743 79)⟩,⟨Z1809,Z5098,Z1809,Z1809⟩,⟨(R u113 Z2632 113),Z5870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R Z6797 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z6964,(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),(R (R Z4748 u72 72) u76 76),Z7773,(R u86 Z1052 86)⟩,⟨(R u38 Z2042 38),Z5289,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6163 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z360,Z3854,Z7136,Z360⟩,⟨Z1341,(R Z4857 u72 72),Z1341,Z1341⟩,⟨(R u108 Z2224 108),Z5497,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),Z6418,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R Z4112 u76 76),(R Z7275 u82 82),Z618⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5000 u76 76),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2511 49),Z5746,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R Z6717 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4527,(R (R Z7550 u88 88) u118 118),(R u15 Z763 15)⟩,⟨Z1837,Z5144,Z1837,Z1837⟩,⟨Z2672,Z5967,Z2672,Z2672⟩,⟨Z3417,Z6838,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z162,Z3697,Z7010,Z162⟩,⟨Z1135,(R Z4771 u72 72),(R Z7815 u118 118),Z1135⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5306,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2947 113),(R Z6211 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3883,Z7171,(R u1 Z415 1)⟩,⟨(R u92 Z1429 92),(R Z4885 u72 72),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2313,Z5605,Z2313,Z2313⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6542,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4184,Z7355,(R u79 Z660 79)⟩,⟨(R Z1629 u28 28),(R (R Z5019 u76 76) u100 100),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2536 113),(R Z5773 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),Z6740,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4576 u100 100),(R Z7610 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1925 38),Z5186,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2707 49),Z6026,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,Z6860,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,Z6894,(R u65 Z28 65)⟩,⟨Z965,Z4672,Z7711,Z965⟩,⟨Z1977,Z5247,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6079,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7046 u82 82),(R u65 Z232 65)⟩,⟨Z1199,(R Z4809 u72 72),Z1199,Z1199⟩,⟨Z2136,Z5451,Z2136,Z2136⟩,⟨(R u90 Z2995 90),(R Z6294 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4026 u72 72),(R (R (R Z7213 u82 82) u88 88) u118 118),(R Z482 u26 26)⟩,⟨Z1493,(R Z4918 u76 76),Z1493,Z1493⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z5671 u100 100),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u127 Z3162 127),Z6604,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4332 u100 100),Z7473,(R Z721 u110 110)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5068,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2595 49),Z5846,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3294 127),Z6771,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,Z6929,(R u65 Z63 65)⟩,⟨(R u92 Z1004 92),Z4732,Z7747,(R u92 Z1004 92)⟩,⟨Z2029,Z5266,Z2029,Z2029⟩,⟨Z2871,Z6130,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z314 15),Z3823,Z7118,(R u15 Z314 15)⟩,⟨(R u90 Z1271 90),(R Z4841 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2177 108),(R Z5471 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3019 63),(R Z6378 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4078 u76 76),(R (R Z7255 u82 82) u118 118),(R u15 Z524 15)⟩,⟨Z1530,(R (R Z4956 u76 76) u100 100),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5725,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R Z6666 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),Z4454,(R Z7525 u88 88),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5116,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z5883,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R (R Z6804 u88 88) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,Z6992,(R u65 Z128 65)⟩,⟨(R u86 Z1059 86),(R Z4753 u72 72),(R Z7780 u118 118),(R u86 Z1059 86)⟩,⟨(R u38 Z2046 38),Z5294,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6178 u82 82) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z369,Z3860,Z7144,Z369⟩,⟨(R Z1364 u28 28),(R (R Z4862 u72 72) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2274 108),Z5504,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,Z6446,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z632 15),Z4124,(R Z7282 u82 82),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5005 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z5750,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),Z6724,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4538,(R (R Z7564 u88 88) u118 118),(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),(R Z5149 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2684,Z5979,Z2684,Z2684⟩,⟨Z3434,Z6842,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3704,Z7016,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1148,(R Z4776 u72 72),(R Z7821 u118 118),Z1148⟩,⟨Z2104,Z5310,Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3974 u72 72) u76 76),(R Z7178 u82 82),(R u65 Z434 65)⟩,⟨(R u92 Z1438 92),(R Z4891 u72 72),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2339,(R Z5613 u100 100),Z2339,Z2339⟩,⟨(R u92 Z3112 92),Z6558,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z677,Z4208,(R Z7381 u118 118),Z677⟩,⟨(R Z1656 u88 88),(R Z5039 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2541,(R Z5779 u100 100),Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R Z6746 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4584 u100 100),Z7617,(R Z888 u26 26)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z5191,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u113 Z2738 113),(R Z6034 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,Z6866,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33576 ok33576)
