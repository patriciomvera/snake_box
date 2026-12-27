import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s37260 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 9002812825677532119052) (lf 155653)) (node (lf 1400995) (lf 819734300642705424) (lf 120953259130948) (lf 1400995)) (node (lf 43435743043599) (lf 981877083783987240) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566565) (lf 122606552924196) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624254603) (lf 878307490117713936) (lf 828743699860488212) (lf 13624254603)) (node (lf 1400973) (lf 8855301925681393827856) (lf 1400973) (lf 1400973)) (node (lf 50033349713947) (lf 1008906378532257846) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 1004423675128807474) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893651) (lf 837761900606865448) (lf 1098968476817063972) (lf 1677893651)) (node (lf 93694038668630720082395158) (lf 1116994970222805016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304993) (lf 1117015860944044116) (lf 15101304993) (lf 15101304993)) (node (lf 3219847) (lf 115455701016658) (lf 3219847) (lf 3219847))) (node (node (lf 10537361557) (lf 1080971125435793466) (lf 7248330800) (lf 10537361557)) (node (lf 1581213) (lf 7600923335263932383260) (lf 1581213) (lf 1581213)) (node (lf 16846250155) (lf 105012756086796) (lf 16846250155) (lf 16846250155)) (node (lf 3375413) (lf 1098976173398310920) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3457393) (lf 909804095509413900) (lf 1597579)) (node (lf 127005875314855) (lf 7600761199080276983824) (lf 1098989367538286666) (lf 127005875314855)) (node (lf 16175079569) (lf 819750795330633774) (lf 16175079569) (lf 16175079569)) (node (lf 8121147447) (lf 860285396503117862) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 107213658325016) (lf 990873288056553492) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 9298167898639304491024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 8265069188806141919290) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 105015709335608) (lf 1056879) (lf 1056879))) (node (node (lf 1677910035) (lf 1080956280485314600) (lf 91264163119142) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 131948912214040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 9298240000213807661152) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 134153237332076) (lf 3293453) (lf 3293453))) (node (node (lf 270351) (lf 1080971125838446656) (lf 828760194950823986) (lf 270351)) (node (lf 11806492703664705568816) (lf 1116978477548601372) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16175194319) (lf 1004418175020449804) (lf 16175194319) (lf 16175194319)) (node (lf 3408193) (lf 990907372917112840) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 6567779561946705330196) (lf 11074117765)) (node (lf 31338833174537) (lf 8264898028930557345808) (lf 31338833174537) (lf 31338833174537)) (node (lf 981902380672499858) (lf 9150449847353957941294) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621122665) (lf 122606955561002) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7600842263877932630150) (lf 123158389325848) (lf 1098959680724336660) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 1134992876326060056) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057693) (lf 963875879145603136) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 14966128708) (lf 2056383) (lf 2056383))) (node (node (lf 84626873552489231146975240) (lf 981880387217866798) (lf 91266713714726) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 7084306414808068325404) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315693637) (lf 105015708942344) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 801722100888010760) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 119859854393428) (lf 990893079265837112) (lf 1826971)) (node (lf 11953940565910645915652) (lf 7084333443002902364200) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577312605488510992432) (lf 860285395295158292) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3375437) (lf 8117234002149041668108) (lf 3375437) (lf 3375437)))) (node (node (node (lf 22541129293829) (lf 89619861536784) (lf 828743699055116308) (lf 22541129293829)) (node (lf 11342758052) (lf 8264961079325340647440) (lf 11342758052) (lf 11342758052)) (node (lf 12544308438262509764628) (lf 8855446057362144362542) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056315) (lf 122609640030256) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 878307490923020316) (lf 801730898189238308) (lf 1204243)) (node (lf 7852204083) (lf 1080959575597105176) (lf 7852204083) (lf 7852204083)) (node (lf 1826911) (lf 9298167925027583557696) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 12818677830) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 107214598209590) (lf 1098976173398310960) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 9150368772665060474908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66527500754985) (lf 12818645000) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162407) (lf 1098968476816801800) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 1117012567442522202) (lf 1098979471933636664) (lf 6509830161)) (node (lf 1053962173196812426) (lf 837761895305265192) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 122605479493652) (lf 16577880243) (lf 16577880243)) (node (lf 3424599) (lf 747674511205515276) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 7748461250260765179916) (lf 77978150488493595035746308)) (node (lf 11342749829) (lf 79170474541072) (lf 134148204068932) (lf 11342749829)) (node (lf 13893197967) (lf 1134999473396285480) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028083) (lf 990896932388569124) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 963877532305375248) (lf 8117396136133673811988) (lf 13624369291)) (node (lf 26941189349415) (lf 9150512881256066826256) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357895706) (lf 8855446061760190873654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 122607492759602) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1677893637) (lf 864783491928686632) (lf 909817291930681380) (lf 1677893637)) (node (lf 101717107957927) (lf 963875879145439256) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 1135043453861691476) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 1099000918718709842) (lf 3326211) (lf 3326211))) (node (node (lf 10805813397) (lf 927848738507571264) (lf 111057654333488) (lf 10805813397)) (node (lf 138551351525532) (lf 8265006121918684200988) (lf 138551351525532) (lf 138551351525532)) (node (lf 8389533805) (lf 1004400582834143244) (lf 8389533805) (lf 8389533805)) (node (lf 3359031) (lf 101162049536008) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3277173) (lf 909804097791148044) (lf 1089541)) (node (lf 8486322024707362447522) (lf 8264843985735028801552) (lf 9003002015344788996178) (lf 8486322024707362447522)) (node (lf 63227757764691) (lf 9297978763947629002798) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130803) (lf 105014501081126) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 107214866432024) (lf 8117477200926966628372) (lf 3154255887)) (node (lf 35737416622097) (lf 756690501989793816) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555816989) (lf 8855446063959214129210) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 12818366532) (lf 1007711) (lf 1007711))) (node (node (lf 3691175955) (lf 1134999476013858856) (lf 7453313359374526644262) (lf 3691175955)) (node (lf 3825655833) (lf 1080983764853276696) (lf 3825655833) (lf 3825655833)) (node (lf 1925315) (lf 14965850175) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 738667307118723080) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 1135014321366990912) (lf 97863783186482) (lf 778267)) (node (lf 12953526433) (lf 8265123215508996046876) (lf 12953526433) (lf 12953526433)) (node (lf 16040911055) (lf 76972794044428) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 120953527566344) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 7748371182666264117268) (lf 1006706695)) (node (lf 26940786647049) (lf 6715398548333900709904) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995625029) (lf 9150512897748741242926) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 105014769844266) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 26939175854089) (lf 136347495456792) (lf 747687702660694052) (lf 26939175854089)) (node (lf 63225878437907) (lf 864783491727163416) (lf 63225878437907) (lf 63225878437907)) (node (lf 8389369885) (lf 1116998268757901376) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 134153237332036) (lf 1958111) (lf 1958111))) (node (node (lf 10330428900450345598984) (lf 1008901980485607470) (lf 990885382684278826) (lf 10330428900450345598984)) (node (lf 136902151184567) (lf 8855193845887406506012) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778560549) (lf 6375899144) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 945837291111350280) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 131954482479188) (lf 101162318086200) (lf 1564815)) (node (lf 12027736546106338197510) (lf 8855220874082240544808) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17181843694) (lf 81370236370964) (lf 17181843694) (lf 17181843694)) (node (lf 3440975) (lf 738667307924226060) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740061028098481635332) (lf 756683904920084496) (lf 945837291111579668) (lf 9740061028098481635332)) (node (lf 32438747488267) (lf 7084387473004291375120) (lf 32438747488267) (lf 32438747488267)) (node (lf 16577650899) (lf 9298239972726016966702) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 14966161456) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 801730900873592868) (lf 5570453523)) (node (lf 3825508373) (lf 864791188308672536) (lf 3825508373) (lf 3825508373)) (node (lf 778319) (lf 1008919572671791182) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 134148203995206) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 990893079265738800) (lf 14698373275)) (node (lf 16845856947) (lf 819740899725983772) (lf 16845856947) (lf 16845856947)) (node (lf 13282160193960349040680) (lf 14966161416) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162411) (lf 91266444738568) (lf 3162411) (lf 3162411))) (node (node (lf 15100813469) (lf 1117015863829921888) (lf 120952453644356) (lf 15100813469)) (node (lf 5033730061) (lf 9297996775047603634216) (lf 5033730061) (lf 5033730061)) (node (lf 9224480056519836713138) (lf 860278799299035172) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3391835) (lf 765688909446594572) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 9002839847275296391180) (lf 1335429)) (node (lf 1368103) (lf 1080943082922508304) (lf 120953527566406) (lf 1368103)) (node (lf 1974479) (lf 8855446054063609479208) (lf 1974479) (lf 1974479)) (node (lf 138555110105330) (lf 90166933577764) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140957189) (lf 1080953530431176720) (lf 81368558632980) (lf 1140957189)) (node (lf 91277957943849737030778894) (lf 1134986279256752144) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410684874907) (lf 9298239977124063477814) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599005) (lf 101161445654584) (lf 16980599005) (lf 16980599005))) (node (node (lf 83418980732527781374738436) (lf 92369916166184) (lf 9003001990056021557284) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 1116998268757737496) (lf 135802102669479) (lf 135802102669479)) (node (lf 843811) (lf 9298167937122211463254) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 120959097733212) (lf 3211529) (lf 3211529))) (node (node (lf 14832378013) (lf 963877535526600768) (lf 1098993765584617520) (lf 14832378013)) (node (lf 516151) (lf 7896134290838605381660) (lf 516151) (lf 516151)) (node (lf 7584211047) (lf 76972189843468) (lf 7584211047) (lf 7584211047)) (node (lf 3522871) (lf 115454224400392) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 9002956940865608237068) (lf 4630585349)) (node (lf 1384489) (lf 6420223621556246741008) (lf 120953527664732) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 8264979110216524578862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 1004423674323501094) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 107215269134360) (lf 8117513229723985657876) (lf 5301985295)) (node (lf 62126769446953) (lf 864776894657298456) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389369947) (lf 9298239979323086733370) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 111057050353732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 837765199141748782) (lf 909818389160558630) (lf 14429642899)) (node (lf 66524279136281) (lf 1117015860944044056) (lf 66524279136281) (lf 66524279136281)) (node (lf 1597603) (lf 122604941836296) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 76970377445384) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 990889781536456754) (lf 1319067)) (node (lf 565315) (lf 8855446047466539712540) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 122604942622732) (lf 1974385) (lf 1974385)) (node (lf 3260741) (lf 6051198665889813790732) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 9002749779680795328532) (lf 4765048839)) (node (lf 57727112224777) (lf 7895990169053459496976) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734814781461) (lf 1008901980485746734) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130805) (lf 105015708942384) (lf 16712130805) (lf 16712130805))) (node (node (lf 10035172900632860393480) (lf 138551552344088) (lf 90164517273636) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 1080956277062172696) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103053766813) (lf 8855401031261475225664) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 111057050353734) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 1116988376039227438) (lf 828755797172748330) (lf 3959660571)) (node (lf 1116998273120780456) (lf 6862972507520915324956) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7449944167) (lf 14965850120) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 1098959680723648520) (lf 3473695) (lf 3473695))) (node (node (lf 2214830105) (lf 1008923975214694486) (lf 909828287046959160) (lf 2214830105)) (node (lf 7181295691) (lf 7084369471799921393704) (lf 7181295691) (lf 7181295691)) (node (lf 7986896947) (lf 945837291984273428) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 7453223273088327909388) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2885787659) (lf 878297594512916496) (lf 1098959680723877908) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 8855274904083629555728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843415) (lf 7600923349557583544374) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 105015306387506) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 828752498369429540) (lf 14161191059)) (node (lf 1387139474911428628) (lf 1116992771199516696) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1827023) (lf 9150593980134220103758) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 111063493050442) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 1135014320695902262) (lf 4698177584) (lf 18143888187405)) (node (lf 138001260109979) (lf 9150404801462079504412) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925227) (lf 666609717040283660) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 4698013704) (lf 3359023) (lf 3359023))) (node (node (lf 1008911880453062800) (lf 1117024659922944112) (lf 990902974870536260) (lf 1008911880453062800)) (node (lf 7315628101) (lf 8043645199630836695080) (lf 7315628101) (lf 7315628101)) (node (lf 8121131123) (lf 860285396368900132) (lf 8121131123) (lf 8121131123)) (node (lf 3539291) (lf 909804095509233676) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 990868890010025996) (lf 1335431)) (node (lf 100617059377319) (lf 6420169578360718196752) (lf 990902975675990090) (lf 100617059377319)) (node (lf 16174932113) (lf 9298239969427482083368) (lf 16174932113) (lf 16174932113)) (node (lf 2023543) (lf 1098983323445657636) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 1134996725959720976) (lf 81370840334356) (lf 10537246859)) (node (lf 855780147877691534) (lf 8265123208911926280208) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 8265006138411358617658) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549853) (lf 909832140437930040) (lf 16980549853) (lf 16980549853))) (node (node (lf 10000416900) (lf 981877088682983464) (lf 765703199339659302) (lf 10000416900)) (node (lf 7010591510958326464662) (lf 1117005965339246616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 9298167939321234718810) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 12818677864) (lf 3326217) (lf 3326217))) (node (node (lf 14832345229) (lf 1008911880586788928) (lf 7248609328) (lf 14832345229)) (node (lf 1564855) (lf 963856087936303132) (lf 1564855) (lf 1564855)) (node (lf 7449927759) (lf 122604942311436) (lf 7449927759) (lf 7449927759)) (node (lf 3506491) (lf 134148203773960) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 76973062553612) (lf 2483200005)) (node (lf 57727112241189) (lf 7600815242275805528080) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 864786791604420654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 1099000915765919782) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 13086916632) (lf 990873288862040084) (lf 13892722831)) (node (lf 11216124835161333678120) (lf 981870486713761816) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 68725987057749) (lf 8043708263219759530048) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 120952655151172) (lf 2105567) (lf 2105567))) (node (node (lf 963870385950048390) (lf 95668451049518) (lf 1098969576328691750) (lf 963870385950048390)) (node (lf 3825541145) (lf 1135043453861691416) (lf 3825541145) (lf 3825541145)) (node (lf 7852597349) (lf 122606552645640) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 76973061799944) (lf 3490073) (lf 3490073))) (node (node (lf 1826977) (lf 1117005970372755534) (lf 1098976173398786098) (lf 1826977)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 70926084186217) (lf 860277698713649172) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211591) (lf 666609715228344332) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13745036271623) (lf 107214597963811) (lf 7748380189865518874644) (lf 13745036271623)) (node (lf 57728185999369) (lf 9297942718657935556624) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045589) (lf 8855401021365870575662) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283577) (lf 14965833776) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035244966473436856328) (lf 878297595318222876) (lf 90166933192740) (lf 10035244966473436856328)) (node (lf 1089973376418857106) (lf 837765192095219736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135030266232520860) (lf 9150566950839874437184) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 120952655151174) (lf 8658067521) (lf 8658067521))) (node (node (lf 85232590957988797898440714) (lf 878304194132918326) (lf 93465736970282) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 7895990175650529263644) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 122609640030216) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 828752495148040200) (lf 3195173) (lf 3195173))) (node (node (lf 2214797329) (lf 1135024766928781398) (lf 990893080071340088) (lf 2214797329)) (node (lf 129207314768011) (lf 8855256902879259574312) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 105013293416468) (lf 16846332147) (lf 16846332147)) (node (lf 3391829) (lf 6789149493632830849036) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033517067) (lf 837759150552727568) (lf 7748434233061047418900) (lf 5033517067)) (node (lf 12550758539) (lf 864770298930003984) (lf 12550758539) (lf 12550758539)) (node (lf 16644833494) (lf 9150449851752004452406) (lf 16644833494) (lf 16644833494)) (node (lf 16846250171) (lf 122607492448306) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 945846087204765732) (lf 14161240211)) (node (lf 1387172460662915092) (lf 102260219002904) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 12987084341976450695200) (lf 1117010363385823316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9482761497348356702400) (lf 122609103372362) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10478164982626875818004) (lf 963877535123947578) (lf 6979878960) (lf 10478164982626875818004)) (node (lf 16980123835) (lf 8264979100320919928860) (lf 16980123835) (lf 16980123835)) (node (lf 7181262891) (lf 860278797688422412) (lf 7181262891) (lf 7181262891)) (node (lf 3178801) (lf 134148203610120) (lf 3178801) (lf 3178801))) (node (node (lf 352291) (lf 1135043458626453624) (lf 990907372917112900) (lf 352291)) (node (lf 1495254456089526340) (lf 9298023796645367906344) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 8389599349) (lf 90166329376804) (lf 8389599349) (lf 8389599349)) (node (lf 3408225) (lf 76973062094860) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 828739301813977100) (lf 90119)) (node (lf 1466531) (lf 837748699420622864) (lf 120953527566404) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1008898681950863400) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389566549) (lf 909832139095752740) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476787339) (lf 927848735286345744) (lf 828743699994705940) (lf 11476787339)) (node (lf 1351821) (lf 9150449830861283524624) (lf 1351821) (lf 1351821)) (node (lf 67626072694811) (lf 1080963973643927606) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 105015306682418) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46731190509587) (lf 878304193193394216) (lf 1098968476817080356) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 1135009369000722456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17248821469) (lf 1135030259721961556) (lf 17248821469) (lf 17248821469)) (node (lf 3227907) (lf 115461539594322) (lf 3227907) (lf 3227907))) (node (node (lf 10537361549) (lf 1116999922454822970) (lf 134148203790384) (lf 10537361549)) (node (lf 2072769) (lf 864776895999770652) (lf 2072769) (lf 2072769)) (node (lf 15772246187) (lf 122604942131212) (lf 15772246187) (lf 15772246187)) (node (lf 3391797) (lf 101159633616904) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3482023) (lf 76973062275084) (lf 1335443)) (node (lf 100617059360903) (lf 702640712344371216) (lf 1098989367538319434) (lf 100617059360903)) (node (lf 131956429406352) (lf 8264961095818015064110) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986896951) (lf 1004400584578973734) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 95668450738200) (lf 81371108786196) (lf 1171471)) (node (lf 35737416622121) (lf 9150666003643397701648) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555817045) (lf 1008908577555513402) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 101162049855544) (lf 1056863) (lf 1056863))) (node (node (lf 1677910023) (lf 1080971124227833896) (lf 91266444820518) (lf 1677910023)) (node (lf 1515577) (lf 136347495596056) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 9298276029010826690656) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 134148204101727) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 1116998271643877440) (lf 828760195219259442) (lf 778273)) (node (lf 11806492703664705568800) (lf 1134992876326518812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194287) (lf 990868890211549196) (lf 16175194287) (lf 16175194287)) (node (lf 3440961) (lf 115455969345544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 6789140490831622602772) (lf 11074183301)) (node (lf 57728185999399) (lf 8855193839290336739344) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089988771729391762) (lf 9298023799943902789678) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 105014769532970) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 131952334995480) (lf 1098959680724369428) (lf 1187857)) (node (lf 3691405331) (lf 783718697226534936) (lf 3691405331) (lf 3691405331)) (node (lf 8389369941) (lf 981890277923520576) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 12818677828) (lf 2023663) (lf 2023663))) (node (node (lf 10330320810210796666888) (lf 981891932828155950) (lf 801734195516145706) (lf 10330320810210796666888)) (node (lf 66524816023577) (lf 756690504942682140) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693605) (lf 101161445556232) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 828743699054886920) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 123151745450019) (lf 101162049634360) (lf 1237135)) (node (lf 56630687948871) (lf 783718699776720936) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577380161132323242032) (lf 105013293121556) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3391821) (lf 666609717644263436) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541666230281) (lf 107212047581200) (lf 81368424251412) (lf 22541666230281)) (node (lf 12349415590) (lf 8855256889685120040976) (lf 12349415590) (lf 12349415590)) (node (lf 1761367) (lf 9150593962542034059310) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 122610311200816) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 927831143905607708) (lf 801730898323456036) (lf 1812111379)) (node (lf 3422855189) (lf 1116988373152940056) (lf 3422855189) (lf 3422855189)) (node (lf 794719) (lf 9150666030031676768320) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 7248535622) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 101159633616944) (lf 14698111123)) (node (lf 11585104751532957843482) (lf 9297942725255005323292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 62129454227497) (lf 6980100104) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211559) (lf 91262686642184) (lf 3211559) (lf 3211559))) (node (node (lf 6510092321) (lf 1135026965952036954) (lf 1098979471933669432) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 8264979106917989695528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1098983322371915796) (lf 16846315731) (lf 16846315731)) (node (lf 3490135) (lf 6789167508031340363788) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 8117396131735627300876) (lf 1106053)) (node (lf 15369314469) (lf 963849490866044944) (lf 134148204101700) (lf 15369314469)) (node (lf 16040714383) (lf 8265105207707556298792) (lf 16040714383) (lf 16040714383)) (node (lf 139104933028069) (lf 990882084351082532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 981891930814890000) (lf 828743702276407316) (lf 13624500363)) (node (lf 61026184060971) (lf 1008885487811330064) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510733439179) (lf 9150593966940080570422) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498824900700) (lf 1098983324385181746) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5704458261) (lf 927833893154439208) (lf 9002956954059747770404) (lf 5704458261)) (node (lf 101717107957911) (lf 981890277923356696) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 8265123247394833252438) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 120959097700444) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682645) (lf 105564055699520) (lf 111057922768944) (lf 121506840682645)) (node (lf 1564735) (lf 8855301932278463594524) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314408036) (lf 828739303625916428) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408183) (lf 101162317971464) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3252619) (lf 9002920912068589207564) (lf 872488965)) (node (lf 8486285992611741450374) (lf 8855139796094808195088) (lf 115455969525842) (lf 8486285992611741450374)) (node (lf 47834460741651) (lf 7084387489496965791790) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130791) (lf 122606687125542) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 105557411520536) (lf 909808495569223700) (lf 5301739535)) (node (lf 62126769446959) (lf 783712100156669976) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869909) (lf 9150593969139103825978) (lf 6241869909) (lf 6241869909)) (node (lf 974959) (lf 6375915588) (lf 974959) (lf 974959))) (node (node (lf 3691175943) (lf 1135014319756378152) (lf 8117396146029278461990) (lf 3691175943)) (node (lf 8120639543) (lf 1117012562409111576) (lf 8120639543) (lf 8120639543)) (node (lf 1925283) (lf 134153237332063) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 747674506507681800) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 113262784577614) (lf 1098976173398458418) (lf 188431)) (node (lf 17248559289) (lf 8855419025868775440412) (lf 17248559289) (lf 17248559289)) (node (lf 16040911023) (lf 122604942589964) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 1098999263142838280) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 8117306064141126238228) (lf 1543577607)) (node (lf 57727649128485) (lf 6862972500923845558288) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327672045651) (lf 9298086850338686091310) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872496543863466164280) (lf 122606955888682) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26939175837705) (lf 136352529055768) (lf 747687705076613156) (lf 26939175837705)) (node (lf 102816619585683) (lf 92364614205464) (lf 102816619585683) (lf 102816619585683)) (node (lf 105181121531399715726983196) (lf 1135012667535818816) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958079) (lf 134148203995204) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345582600) (lf 1008913530592428078) (lf 828755794488393770) (lf 10330428900450345582600)) (node (lf 136901614297257) (lf 9150341751067296202780) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443547813) (lf 14965833736) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 990873288056143880) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 136352529055828) (lf 1098979471933358136) (lf 1826959)) (node (lf 12027736550504384708614) (lf 9150368779262130241576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 909808494965243924) (lf 1990771) (lf 1990771)) (node (lf 3457359) (lf 6567779557548658819084) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740061028098951421956) (lf 756694357259911184) (lf 990873288056373268) (lf 9740061028098951421956)) (node (lf 58827831894059) (lf 837748701165731856) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134423) (lf 9298276001523035996206) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 134153237332016) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 981891931620196380) (lf 9002812838871671652388) (lf 10134659219)) (node (lf 7852204069) (lf 100061195714584) (lf 7852204069) (lf 7852204069)) (node (lf 1843423) (lf 8265105228598277226574) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 134155384815686) (lf 17249050849) (lf 17249050849))) (node (node (lf 8043618171440365453450) (lf 1080963977066709046) (lf 101162049536048) (lf 8043618171440365453450)) (node (lf 12550758555) (lf 8043600157037493141532) (lf 12550758555) (lf 12550758555)) (node (lf 13282196222757368004648) (lf 134153237331976) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195179) (lf 91266713174024) (lf 3195179) (lf 3195179))) (node (node (lf 12953329809) (lf 1117015865977405536) (lf 7248330820) (lf 12953329809)) (node (lf 7315628107) (lf 7600923341861002149928) (lf 7315628107) (lf 7315628107)) (node (lf 2007157) (lf 1004393987374891044) (lf 2007157) (lf 2007157)) (node (lf 3440987) (lf 801717702841729036) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 76970512121868) (lf 1597573)) (node (lf 30239724216359) (lf 1116971880478343184) (lf 1098999263142838342) (lf 30239724216359)) (node (lf 1695889) (lf 9150593959243499175976) (lf 1695889) (lf 1695889)) (node (lf 136355885498596) (lf 105014367191076) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1946296333) (lf 1080971122617221136) (lf 909808493555908628) (lf 1946296333)) (node (lf 96218744414351) (lf 8265105194513416765456) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855771) (lf 9298276005921082507318) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 122607895085112) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85771907383428) (lf 107213658685480) (lf 90167202086948) (lf 85771907383428)) (node (lf 100617327796375) (lf 1135012667535654936) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 9298239994716249522262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 120953527591004) (lf 3227913) (lf 3227913))) (node (node (lf 10537312397) (lf 981890282822516800) (lf 120953259130928) (lf 10537312397)) (node (lf 516143) (lf 8265069172313467502620) (lf 516143) (lf 516143)) (node (lf 7584211023) (lf 122604942295052) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 120952453627912) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 990868890815528972) (lf 1409392645)) (node (lf 26940786663461) (lf 6715371526736136437776) (lf 1098999263142936668) (lf 26940786663461)) (node (lf 102158438002440724053245970) (lf 8855274920576303972398) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 105014501408806) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 113262784528408) (lf 945837292588253204) (lf 9731956875)) (node (lf 62125695639569) (lf 927827290380009496) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241869853) (lf 9298276008120105762874) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 122609103093828) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 945847186716393510) (lf 12282159239)) (node (lf 4362543145) (lf 1135030259721961496) (lf 4362543145) (lf 4362543145)) (node (lf 8929278100447367282850) (lf 81370235961352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 909804095508938760) (lf 3408153) (lf 3408153))) (node (node (lf 1319063) (lf 1008919579315667022) (lf 990889781804892210) (lf 1319063)) (node (lf 581699) (lf 9150593952646429409308) (lf 581699) (lf 581699)) (node (lf 62129856946281) (lf 1098983321835044876) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293509) (lf 666609713886167052) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 747678905225494548) (lf 11208351879)) (node (lf 31339370061833) (lf 8264925050528321617936) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327135158293) (lf 1080959575597416494) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 122607894986800) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035244958226898321416) (lf 756694358065217564) (lf 90164651491364) (lf 10035244958226898321416)) (node (lf 837769598262853778) (lf 1116985074618007576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103322218653) (lf 9298122889031309770816) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 115455096930374) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 93465468239914) (lf 6107144219)) (node (lf 136352328261814) (lf 7084333436405832597532) (lf 136352328261814) (lf 136352328261814)) (node (lf 7986815079) (lf 111063492804616) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 747687700647411720) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 9002920936257845018680) (lf 2214830097)) (node (lf 5302214667) (lf 819747496795750440) (lf 5302214667) (lf 5302214667)) (node (lf 8255332403) (lf 990896931314827284) (lf 8255332403) (lf 8255332403)) (node (lf 3195219) (lf 738667311950757900) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2885804043) (lf 819734300642795536) (lf 6789203541226405904404) (lf 2885804043)) (node (lf 12550791339) (lf 9150422809263519252496) (lf 12550791339) (lf 12550791339)) (node (lf 16711950551) (lf 864791189650931766) (lf 16711950551) (lf 16711950551)) (node (lf 16846315739) (lf 97862910771250) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 828752498637864996) (lf 12013723795)) (node (lf 1387172460663029796) (lf 1135007169977434136) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1843297) (lf 9298167932724164952142) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 122609103339594) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129237020685) (lf 864793393975787578) (lf 111055641018416) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 9297978754052024352796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 1004384090159480844) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 120952453464072) (lf 3457327) (lf 3457327))) (node (node (lf 1335331) (lf 1117024662070427760) (lf 111057654333508) (lf 1335331)) (node (lf 6241689613) (lf 8265006128515753967656) (lf 6241689613) (lf 6241689613)) (node (lf 68727329415253) (lf 860288694903832612) (lf 68727329415253) (lf 68727329415253)) (node (lf 3178845) (lf 945832893065068556) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 76972793823244) (lf 1597575)) (node (lf 96218610196615) (lf 6715317483540607893520) (lf 990902975944425546) (lf 96218610196615)) (node (lf 1974497) (lf 9298275998224501112872) (lf 1974497) (lf 1974497)) (node (lf 8121147507) (lf 1098968476817285156) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940485) (lf 1135014318145765392) (lf 81371108769812) (lf 9731940485)) (node (lf 1071961176664260774) (lf 9298140877041540218896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 8855301948771138011194) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 945860937456959544) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85771907383428) (lf 981891932425502760) (lf 801731996492890150) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 1135020364117164056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 9298239996915272777818) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 7248609375) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 1008911876090257472) (lf 134148204068912) (lf 8117288054694580748428)) (node (lf 1564847) (lf 981870486714220572) (lf 1564847) (lf 1564847)) (node (lf 7449731119) (lf 909832137485139980) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 7248330760) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 1098955282677825548) (lf 4630683653)) (node (lf 31339370061863) (lf 756683907872915472) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410953375891) (lf 7896071250339426730030) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 860285396771553322) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 117658683621400) (lf 990873289130475540) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 1008892084880637976) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332555767837) (lf 8265069192104676802624) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 122610311200836) (lf 2105535) (lf 2105535))) (node (node (lf 13745439023113) (lf 107214061338670) (lf 91266713436198) (lf 13745439023113)) (node (lf 8120639529) (lf 6420223628153316507676) (lf 8120639529) (lf 8120639529)) (node (lf 7047258181) (lf 105014769303560) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 1098955282677071880) (lf 3522841) (lf 3522841))) (node (node (lf 1269911) (lf 1135020366734786638) (lf 101159767932984) (lf 1269911)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 860278798225293332) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260743) (lf 666609715362562060) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541129293831) (lf 123158389325859) (lf 9002758786880050085908) (lf 22541129293831)) (node (lf 101716168335525) (lf 6863008529720864587792) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135043605) (lf 9298122879135705120814) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114361) (lf 12818366512) (lf 16712114361) (lf 16712114361))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 90167201628196) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 864786790262095896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266232520860) (lf 9298140903429819285568) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 122610311200838) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 828760191729549360) (lf 10537361555)) (node (lf 32439015923739) (lf 8043564128240474112028) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 120959097602056) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 90164517175304) (lf 3227941) (lf 3227941))) (node (node (lf 4362346521) (lf 1008926176385433690) (lf 990893080339775544) (lf 4362346521)) (node (lf 1053962173398212802) (lf 9150404808059149271080) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 81370840555540) (lf 16443662547) (lf 16443662547)) (node (lf 3424597) (lf 747674508521160716) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597722763) (lf 878304191582781456) (lf 801722104512135188) (lf 9597722763)) (node (lf 15772115115) (lf 7896071233846752313360) (lf 15772115115) (lf 15772115115)) (node (lf 1794139) (lf 9298023804341949300790) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1004418177570586674) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 783718705078321192) (lf 990882084149559332) (lf 14161436819)) (node (lf 1499191) (lf 981886979388424216) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 1008926169741606996) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 1098989372571549770) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875817996) (lf 981891933633462330) (lf 7248314416) (lf 10478164982626875817996)) (node (lf 1532061) (lf 8855274910680699322396) (lf 1532061) (lf 1532061)) (node (lf 16040943819) (lf 1004393985764278284) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 828760191729549320) (lf 3211569) (lf 3211569))) (node (node (lf 417827) (lf 702640708586242064) (lf 115455700910148) (lf 417827)) (node (lf 1495254456089526284) (lf 927833887852838952) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 66528306045013) (lf 122606552907812) (lf 66528306045013) (lf 66528306045013)) (node (lf 3440993) (lf 1098955282677366796) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 828739301948194828) (lf 155655)) (node (lf 1351717) (lf 864770297587499024) (lf 1098999263142838340) (lf 1351717)) (node (lf 12322920488879339913230) (lf 1080956277062533160) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852564565) (lf 945860936114782244) (lf 7852564565) (lf 7852564565))) (node (node (lf 13624270987) (lf 107212048072720) (lf 7453313349478921994260) (lf 13624270987)) (node (lf 11409850508) (lf 9298023783451228373008) (lf 11409850508) (lf 11409850508)) (node (lf 104575551798932480008470554) (lf 8265105215404137693238) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227619436) (lf 105015306715186) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1946361877) (lf 864783491727163427) (lf 8117477209723059650596) (lf 1946361877)) (node (lf 93696104730989123407855638) (lf 927847081589604376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2105569) (lf 1117024657037197396) (lf 2105569) (lf 2105569)) (node (lf 3285391) (lf 115455969452114) (lf 3285391) (lf 3285391))) (node (node (lf 14832345243) (lf 1135014320964337722) (lf 945866977925742640) (lf 14832345243)) (node (lf 16980123805) (lf 7896071240443822080028) (lf 16980123805) (lf 16980123805)) (node (lf 1126030764498567338) (lf 860285394758287372) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424565) (lf 909828284765110280) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3506545) (lf 8117477196528920117260) (lf 1597587)) (node (lf 127005875364007) (lf 7895909104260166680592) (lf 990907373722501202) (lf 127005875364007)) (node (lf 1728595) (lf 8855256906177794457646) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 860288695038050342) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973579) (lf 107214061027352) (lf 1098959680724058132) (lf 1140973579)) (node (lf 26941189333009) (lf 9298239956233342550032) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510321755) (lf 1080966172667183162) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 105015709368376) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 1116985077504344104) (lf 91266713255974) (lf 3691192343)) (node (lf 4362543159) (lf 138546787287064) (lf 4362543159) (lf 4362543159)) (node (lf 1892515) (lf 9298276037806919712880) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 134155384815724) (lf 3408145) (lf 3408145))) (node (node (lf 221207) (lf 1116999922857476160) (lf 97861233049650) (lf 221207)) (node (lf 11806492703664705503264) (lf 8043744272225569259548) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040943823) (lf 1004423672578670604) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 1098993765584617480) (lf 3473729) (lf 3473729)))) (node (node (node (lf 90169886736517) (lf 3441021) (lf 738671707312914452) (lf 90169886736517)) (node (lf 57727112241161) (lf 9150341744470226436112) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970752647314) (lf 927837186387722286) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515496) (lf 1004423674591936554) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9346855575561) (lf 131954482479128) (lf 747687701318516772) (lf 9346855575561)) (node (lf 3959840787) (lf 819747494782369816) (lf 3959840787) (lf 3959840787)) (node (lf 6241820701) (lf 1008911876090396736) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 7248535620) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345598996) (lf 1008901980485435427) (lf 93463052156970) (lf 10330428900450345598996)) (node (lf 66524279021593) (lf 7895963154052764991516) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852564549) (lf 122607894986760) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 81368424022024) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 123151745450051) (lf 101162318069816) (lf 1564823)) (node (lf 12027736550504854511682) (lf 7895990182247599030312) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132323209264) (lf 81370236354580) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3359055) (lf 666609717912698892) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9739988966106397196292) (lf 734172510832263184) (lf 81368558469140) (lf 9739988966106397196292)) (node (lf 12349415588) (lf 9150404794865009737744) (lf 12349415588) (lf 12349415588)) (node (lf 12618104422856248672278) (lf 9298167915131978907694) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 12818645040) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 927848736091652124) (lf 8117369123332002562084) (lf 3422724115)) (node (lf 7852154917) (lf 1135002771930857496) (lf 7852154917) (lf 7852154917)) (node (lf 778331) (lf 9298239982621621616704) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 14966161478) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 101159767834672) (lf 12550627467)) (node (lf 12550824107) (lf 7084369465202851627036) (lf 12550824107) (lf 12550824107)) (node (lf 66528037642281) (lf 12818677768) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 828753594659684360) (lf 3227943) (lf 3227943))) (node (node (lf 10805813393) (lf 1080987066810892384) (lf 111055641034820) (lf 10805813393)) (node (lf 6241738821) (lf 8855274917277769089064) (lf 6241738821) (lf 6241738821)) (node (lf 16846315699) (lf 1098959680724262932) (lf 16846315699) (lf 16846315699)) (node (lf 3539287) (lf 765688907030675468) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 828739304229896204) (lf 1138821)) (node (lf 15369281669) (lf 981863889643962384) (lf 990902974870536262) (lf 15369281669)) (node (lf 1071978770998050958) (lf 8855401018067335692328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 1004423674189283364) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 1008895936393117712) (lf 828743702544842772) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1080943082922999824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003542139083) (lf 9298167919530025418806) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 1099000916571226162) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946329093) (lf 927848736896958504) (lf 990882084955062308) (lf 1946329093)) (node (lf 135802102669491) (lf 1008911876090232856) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 8855446079352376918102) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 120953259155548) (lf 3383707) (lf 3383707))) (node (node (lf 10805813389) (lf 107215269298240) (lf 990907372917112880) (lf 10805813389)) (node (lf 532543) (lf 9150449837458353291292) (lf 532543) (lf 532543)) (node (lf 1957999) (lf 1004403881369075724) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 1098979471933243400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 8117513225325939146764) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 9150287701274697891856) (lf 1098993765584797778) (lf 8486322021408760414342)) (node (lf 63228026216531) (lf 837765193840148526) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 1004413778718703654) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723147) (lf 105564055535640) (lf 909808495837659156) (lf 5301723147)) (node (lf 62125695688721) (lf 819740897712504856) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605909) (lf 9298167921729048674362) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 14965850180) (lf 974943) (lf 974943))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 828753597881057318) (lf 5838921751)) (node (lf 35737953558553) (lf 1135026961187029016) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990851) (lf 105012755791880) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 76969035268104) (lf 3277077) (lf 3277077))) (node (node (lf 778263) (lf 963883583041880142) (lf 1098976173398474802) (lf 778263)) (node (lf 1153027620231119008) (lf 9150566931048665137180) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040714415) (lf 105012756578316) (lf 16040714415) (lf 16040714415)) (node (lf 3178821) (lf 7248609288) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 738671709728833556) (lf 2617319431)) (node (lf 31338833158153) (lf 7084333429808762830864) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995624981) (lf 963865983540953134) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 1098983323848310826) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 26940249612297) (lf 138546786885656) (lf 801730896981262372) (lf 26940249612297)) (node (lf 133603213631667) (lf 981877083783626776) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218715) (lf 8043744292016778559552) (lf 139103322218715) (lf 139103322218715)) (node (lf 1827007) (lf 134155384815684) (lf 1827007) (lf 1827007))) (node (node (lf 1269787) (lf 1080959579020197934) (lf 7453313361573549899818) (lf 1269787)) (node (lf 136902151184553) (lf 9297915703657241051164) (lf 136902151184553) (lf 136902151184553)) (node (lf 16376438948) (lf 12818366472) (lf 16376438948) (lf 16376438948)) (node (lf 3408159) (lf 81370839941128) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627507527822) (lf 138551552344148) (lf 8117477220718175928376) (lf 8191210140627507527822)) (node (lf 1663051) (lf 9297942731852075089960) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 1004413777510744084) (lf 7852679251) (lf 7852679251)) (node (lf 3490127) (lf 6789140486433576091660) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1138699) (lf 878294295977984016) (lf 81370840170516) (lf 1138699)) (node (lf 10994736881380318601250) (lf 7896044212248988041232) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 135804116164759) (lf 837769591886659638) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599019) (lf 134148203995184) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 1008892084880695324) (lf 828752495953510436) (lf 10403094675)) (node (lf 7852204053) (lf 1008906378532012056) (lf 7852204053) (lf 7852204053)) (node (lf 1827035) (lf 8265123242996786741326) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 990902975072010314) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 1080971125167358006) (lf 101162317971504) (lf 1286173)) (node (lf 16845856939) (lf 8264961085922410414108) (lf 16845856939) (lf 16845856939)) (node (lf 13282196226605860044840) (lf 134148203995144) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309867) (lf 101158828245000) (lf 3309867) (lf 3309867))) (node (node (lf 15100813457) (lf 1135030262339436640) (lf 134148203790404) (lf 15100813457)) (node (lf 6241738765) (lf 864783493069537320) (lf 6241738765) (lf 6241738765)) (node (lf 68727597867123) (lf 860280998322323492) (lf 68727597867123) (lf 68727597867123)) (node (lf 3473755) (lf 828739301008605196) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 909804095509397516) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1134986279256260624) (lf 8117513259410799607882) (lf 88859811084653856798556166)) (node (lf 16175079631) (lf 9298167911833444024360) (lf 16175079631) (lf 16175079631)) (node (lf 138554908754148) (lf 90167202013220) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9887580933094851559428) (lf 1116982327450206224) (lf 945837291111743508) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 8855401004873196158992) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407790235) (lf 7600923351756606799930) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050869) (lf 105015709057080) (lf 17249050869) (lf 17249050869))) (node (node (lf 85771907383428) (lf 963862690173468712) (lf 1098968476817358884) (lf 85771907383428)) (node (lf 135801968418983) (lf 113255335444504) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 8855446081551400173658) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 122610311331932) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 981891934036115520) (lf 120953527566384) (lf 121506572181645)) (node (lf 1581247) (lf 9150512887853136592924) (lf 1581247) (lf 1581247)) (node (lf 7584210991) (lf 105012756267020) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 6979878920) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 990868891083964428) (lf 2483134469)) (node (lf 31338833174565) (lf 6862945479326081286160) (lf 1098999263142969436) (lf 31338833174565)) (node (lf 102158438020455122562727954) (lf 9150422825756193669166) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 122606687453222) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 5637431320) (lf 945837292856688660) (lf 9731956871)) (node (lf 62126769446929) (lf 85767544340504) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605853) (lf 927847081992372288) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 115461539381316) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 91266444984358) (lf 14429642887)) (node (lf 4362543129) (lf 1117024657037197336) (lf 4362543129) (lf 4362543129)) (node (lf 1876069) (lf 105014366601224) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 990868890009567240) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 1080977171206242382) (lf 9003001997752602951730) (lf 1319055)) (node (lf 614467) (lf 9298167905236374257692) (lf 614467) (lf 614467)) (node (lf 62129856946225) (lf 1098955282677751820) (lf 62129856946225) (lf 62129856946225)) (node (lf 3342661) (lf 6567707499954620760076) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 6567788569145960087572) (lf 11208417415)) (node (lf 57728186064937) (lf 8855220860888101011472) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327672045637) (lf 1116988373153251374) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130745) (lf 12818350128) (lf 16712130745) (lf 16712130745))) (node (node (lf 10035244966473436872716) (lf 878294296783290396) (lf 909817289648767012) (lf 10035244966473436872716)) (node (lf 1089973376620322978) (lf 1134999473395925016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138553499295962) (lf 8265123235300205346880) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067569) (lf 122609640030278) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127819) (lf 1135002774548742190) (lf 93465736675370) (lf 6107127819)) (node (lf 136351858475176) (lf 7600842270470639566876) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274567) (lf 115461539381256) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 90163174998024) (lf 3522847) (lf 3522847))) (node (node (lf 4362346525) (lf 1080981571400237142) (lf 945857084065988664) (lf 4362346525)) (node (lf 7181393995) (lf 7896026211044618059816) (lf 7181393995) (lf 7181393995)) (node (lf 7718199347) (lf 990873288258060308) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 9002749775282748817420) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2885902347) (lf 819744752043212816) (lf 801722102096216084) (lf 2885902347)) (node (lf 11745452171) (lf 9297996761853464100880) (lf 11745452171) (lf 11745452171)) (node (lf 2040023) (lf 8265006136212335362102) (lf 2040023) (lf 2040023)) (node (lf 16846315707) (lf 122607492431922) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 9002839860469435924516) (lf 14161207443)) (node (lf 1387172460663029780) (lf 864793387331960856) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1585337444088922204) (lf 1008923970718318676) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17248952513) (lf 111063493083210) (lf 17248952513) (lf 17248952513))) (node (node (lf 10477894764999764770828) (lf 878307492936286266) (lf 115454224400432) (lf 10477894764999764770828)) (node (lf 1581243) (lf 7084387479601361141788) (lf 1581243) (lf 1581243)) (node (lf 7315742763) (lf 860277698176778252) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 6979715080) (lf 3506479) (lf 3506479))) (node (node (lf 303139) (lf 1135039058432458864) (lf 111057922768964) (lf 303139)) (node (lf 7315431437) (lf 8855301938875533361192) (lf 7315431437) (lf 7315431437)) (node (lf 8389566579) (lf 828752497765449764) (lf 8389566579) (lf 8389566579)) (node (lf 3318163) (lf 990868890009862156) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 76973062258700) (lf 1204363)) (node (lf 127005338443943) (lf 6862891436130552741904) (lf 9003002010946742485066) (lf 127005338443943)) (node (lf 1843345) (lf 6863008546213539004462) (lf 1843345) (lf 1843345)) (node (lf 8121147495) (lf 1099000915631702052) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537279629) (lf 107212852920344) (lf 1098959680724041748) (lf 10537279629)) (node (lf 1071961176664260750) (lf 8855446040869469945872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 9150449853951027707962) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 1004418177973239864) (lf 1056891) (lf 1056891))) (node (node (lf 10470203524) (lf 1008898686447255592) (lf 828753594659766310) (lf 10470203524)) (node (lf 9076653869361651925142) (lf 119852807913496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 9298276025712291807322) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 14966161512) (lf 3244301) (lf 3244301))) (node (node (lf 270363) (lf 1008913531800387648) (lf 134148204101680) (lf 270363)) (node (lf 1581121) (lf 1008892084881096732) (lf 1581121) (lf 1581121)) (node (lf 16175194347) (lf 909804096918732812) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 111057922768904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 1098955282677858316) (lf 4630814725)) (node (lf 26940786663433) (lf 7895963147455695224848) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092909203) (lf 8265006131814288850990) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 860288695306485802) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 117660831105048) (lf 9003001981259928535060) (lf 11745222791)) (node (lf 11216124835161333628944) (lf 1080949679992307736) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8389402717) (lf 9150512907644345892928) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 12818645060) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 963865988708352046) (lf 9002956955159259398182) (lf 18143619751945)) (node (lf 8120639513) (lf 6715371533333206204444) (lf 8120639513) (lf 8120639513)) (node (lf 7047258149) (lf 14965669896) (lf 7047258149) (lf 7047258149)) (node (lf 3244315) (lf 738671705165299720) (lf 3244315) (lf 3244315))) (node (node (lf 1269903) (lf 1135020368882270286) (lf 909828284765208632) (lf 1269903)) (node (lf 6778691653) (lf 6715398561528040243240) (lf 6778691653) (lf 6778691653)) (node (lf 70926084153393) (lf 105013292957716) (lf 70926084153393) (lf 70926084153393)) (node (lf 3293511) (lf 7453151215494289850380) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541666164743) (lf 123156241842243) (lf 765693303735009300) (lf 22541666164743)) (node (lf 101166412513444) (lf 7084369458605781860368) (lf 101166412513444) (lf 101166412513444)) (node (lf 12544200348022960848916) (lf 8265123225404600696878) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249018041) (lf 14965850160) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805715085) (lf 878304192388087836) (lf 1098968476816900132) (lf 10805715085)) (node (lf 3825623077) (lf 95663149137944) (lf 3825623077) (lf 3825623077)) (node (lf 138553297944732) (lf 8855446067257749012544) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 12818645062) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 878307492667850806) (lf 97861098684464) (lf 10537361547)) (node (lf 11584834533905444192282) (lf 8264925057125391384604) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16577781927) (lf 120952655151112) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 990882084149297160) (lf 3309861) (lf 3309861))) (node (node (lf 6509830169) (lf 1080983768276009050) (lf 9003002001051137835064) (lf 6509830169)) (node (lf 981897982089117834) (lf 9297978760649094119464) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 105013293449236) (lf 16443662515) (lf 16443662515)) (node (lf 3359063) (lf 747674508655378444) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10403029131) (lf 864770297587589136) (lf 801722104780570644) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8043645186436697161744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398278219) (lf 8265069186607118663734) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 990896933328093234) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 90166933356580) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1008908577555300376) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922144) (lf 1117012562409111636) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3187075) (lf 990907373118521426) (lf 3187075) (lf 3187075))) (node (node (lf 10478164980977407000588) (lf 1008913531397734458) (lf 134148203774000) (lf 10478164980977407000588)) (node (lf 2072763) (lf 9150422815860589019164) (lf 2072763) (lf 2072763)) (node (lf 16040943787) (lf 860280996711710732) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 97861098684424) (lf 3244337) (lf 3244337))) (node (node (lf 1351843) (lf 756683904919994384) (lf 115455969345604) (lf 1351843)) (node (lf 1695823) (lf 8265069178910537269288) (lf 1695823) (lf 1695823)) (node (lf 8121131109) (lf 105014366879780) (lf 8121131109) (lf 8121131109)) (node (lf 3473761) (lf 6789203536828359393292) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155659) (lf 3195235) (lf 7453313345080875483148) (lf 155659)) (node (lf 10773348921001831055364) (lf 927820693310210064) (lf 7248609348) (lf 10773348921001831055364)) (node (lf 16040714443) (lf 1116985074618368040) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187077582389332) (lf 1004418176631062564) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476885643) (lf 963859940119330832) (lf 7748461254658811691028) (lf 11476885643)) (node (lf 1433647) (lf 8265069165716397735952) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 8265123229802647207990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 97863783407666) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 46731190542357) (lf 864783498371137576) (lf 909817291662245924) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 105558753935384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843361) (lf 1135039055815114836) (lf 1843361) (lf 1843361)) (node (lf 3293443) (lf 122609640243282) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 927847087293972544) (lf 990902974870536240) (lf 88521223348365)) (node (lf 2072733) (lf 8043645193033766928412) (lf 2072733) (lf 2072733)) (node (lf 7584194661) (lf 801717705861644300) (lf 7584194661) (lf 7584194661)) (node (lf 3506485) (lf 990893079265738760) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 909804097522712588) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 8043483056850111528976) (lf 990907373990936658) (lf 6715398561535624495238)) (node (lf 50033618231379) (lf 9150404811357684154414) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 1004403883113906214) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 107214597963800) (lf 7748542319452104507412) (lf 1140973575)) (node (lf 62125695688745) (lf 9298275985030361579536) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057755) (lf 8265105217603160948794) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 122607895412792) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 1116999921246863400) (lf 828753595465138214) (lf 5838675991)) (node (lf 3825655849) (lf 1008926169741606936) (lf 3825655849) (lf 3825655849)) (node (lf 1990891) (lf 12818571332) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 666609712007053320) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 1135012670153392192) (lf 97863514751026) (lf 221199)) (node (lf 96718788228421268019740704) (lf 8265105201110486532124) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943791) (lf 105012756545548) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 120953259130888) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3473789) (lf 738671707447132180) (lf 1105927)) (node (lf 31339370061861) (lf 9297915697060171284496) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056095482002) (lf 8265069182209072152622) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 105014769811498) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 26939175854093) (lf 136350381572120) (lf 6789149506826970382372) (lf 26939175854093)) (node (lf 7718002739) (lf 837761893560287256) (lf 7718002739) (lf 7718002739)) (node (lf 68725718556701) (lf 1080969471202066496) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 14966161476) (lf 2023615) (lf 2023615))) (node (node (lf 10330428896601853558792) (lf 1008901984982138926) (lf 909820588183650346) (lf 10330428896601853558792)) (node (lf 106115288719529) (lf 8264898035527627112476) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564517) (lf 12818350088) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 81368558239752) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 123158389325908) (lf 1098979471933341752) (lf 1826967)) (node (lf 12027664488512300269574) (lf 8264925063722461151272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132188991536) (lf 122605479165972) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3408207) (lf 9002677717688710758412) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740061023700435124228) (lf 878287698908119056) (lf 909808493555744788) (lf 9740061023700435124228)) (node (lf 1400875) (lf 9297978747454954586128) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 9150666020136072118318) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 12818677808) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 107212853379100) (lf 801730900605157412) (lf 5570207763)) (node (lf 7852154901) (lf 837769590141796376) (lf 7852154901) (lf 7852154901)) (node (lf 778327) (lf 9298276011418640646208) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 134153237332038) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111115) (lf 1008906383028650038) (lf 909828284765110320) (lf 14698111115)) (node (lf 12550824091) (lf 7600878299267658596380) (lf 12550824091) (lf 12550824091)) (node (lf 13282196226605860044900) (lf 7248535560) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 91264028819464) (lf 3309863) (lf 3309863))) (node (node (lf 12953329821) (lf 1080987068958376032) (lf 115454224416836) (lf 12953329821)) (node (lf 7315480645) (lf 9150422822457658785832) (lf 7315480645) (lf 7315480645)) (node (lf 16309182643) (lf 1099000914557960212) (lf 16309182643) (lf 16309182643)) (node (lf 3359067) (lf 7453250294686092181516) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 828739304498331660) (lf 1204357)) (node (lf 1026913085091496068) (lf 1008885487810838544) (lf 1098993765584617542) (lf 1026913085091496068)) (node (lf 1843407) (lf 9298122875837170237480) (lf 1843407) (lf 1843407)) (node (lf 1135043461982863588) (lf 105014367158308) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957195) (lf 1008913528579162128) (lf 9002839851673342902292) (lf 1140957195)) (node (lf 91277957943850287122137102) (lf 1116971880478834704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733373595) (lf 9150666024534118629430) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 105015709040696) (lf 16980599029) (lf 16980599029))) (node (node (lf 5704491029) (lf 92364614205475) (lf 990882085223497764) (lf 5704491029)) (node (lf 101717107859607) (lf 1080969471201902616) (lf 101717107859607) (lf 101717107859607)) (node (lf 843843) (lf 9150593984532266614870) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 120953527566399) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 963875884313002048) (lf 115455969345584) (lf 121506840682637)) (node (lf 516155) (lf 9298023790048298139676) (lf 516155) (lf 516155)) (node (lf 7584211051) (lf 105012756250636) (lf 7584211051) (lf 7584211051)) (node (lf 3506487) (lf 111055641018376) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 945832894541742092) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9297861653864642740240) (lf 1098993765584830546) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 7896044228741662457902) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 1004418176765280294) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723143) (lf 105557613084696) (lf 9002920916466635718676) (lf 5301723143)) (node (lf 35737416572945) (lf 837755296490422296) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133398294557) (lf 9150666026733141884986) (lf 51133398294557) (lf 51133398294557)) (node (lf 909407) (lf 111063492804676) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 878301994572759086) (lf 828753598149492774) (lf 12282159251)) (node (lf 66524816023607) (lf 1080987063388209176) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990819) (lf 76972189384712) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 828739301008310280) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 981897981551394894) (lf 9002956961756329164850) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 9298140883638609985564) (lf 1597507) (lf 1597507)) (node (lf 8855513644349823500462) (lf 76973062479884) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195205) (lf 134148204101640) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 738671709997269012) (lf 4764803079)) (node (lf 57728185999397) (lf 783705505637187600) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135158341) (lf 981880382318870574) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125199416) (lf 105015306240048) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 82208726765350394861289480) (lf 138546787147800) (lf 828752495148138532) (lf 82208726765350394861289480)) (node (lf 133602945163411) (lf 1008898681950502936) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709890977949) (lf 8265105220901695832128) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 111063492804678) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378251) (lf 1080971124630487086) (lf 8117396148228301717546) (lf 1946378251)) (node (lf 105565532897448) (lf 6715398554930970476572) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892455) (lf 6375915528) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 81371108376584) (lf 3440927) (lf 3440927))) (node (node (lf 1318945) (lf 981902379597906006) (lf 909828286778523704) (lf 1318945)) (node (lf 6107553867) (lf 6863008542915004121128) (lf 6107553867) (lf 6107553867)) (node (lf 7852679219) (lf 945860935041040404) (lf 7852679219) (lf 7852679219)) (node (lf 3539279) (lf 738667309266403340) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1006739467) (lf 783715955024183312) (lf 81371108605972) (lf 1006739467)) (node (lf 10994736874783047434250) (lf 8264979093723850162192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951382) (lf 9150422830154240180278) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 860288695843356722) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 1008892084880957468) (lf 7453313358275015016484) (lf 12013707411)) (node (lf 7852040213) (lf 1080963973643681816) (lf 7852040213) (lf 7852040213)) (node (lf 1827031) (lf 8855446074954330406990) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 1004423676739420234) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 1116999922186387510) (lf 1098979471933243440) (lf 15944730714125)) (node (lf 138001260109995) (lf 8855256896282189807644) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196226605860028456) (lf 860268902083624972) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326251) (lf 4563795976) (lf 3326251) (lf 3326251))) (node (node (lf 15101075617) (lf 1135030264486920288) (lf 945866977925742660) (lf 15101075617)) (node (lf 7315480589) (lf 7896071247040891846696) (lf 7315480589) (lf 7315480589)) (node (lf 66528306159701) (lf 122606552743972) (lf 66528306159701) (lf 66528306159701)) (node (lf 3490139) (lf 76970377740300) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 945832893065232396) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 6198808649475800924176) (lf 9002956974950468698186) (lf 88859811120682653817520134)) (node (lf 15101190289) (lf 9150666016837537234984) (lf 15101190289) (lf 15101190289)) (node (lf 138555110105316) (lf 122606553235492) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731940491) (lf 1116999919636250640) (lf 990873288056537108) (lf 9731940491)) (node (lf 131403384938639) (lf 9298122862643030704144) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 864793388674187322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 122607895101496) (lf 17249050845) (lf 17249050845))) (node (node (lf 10470203538) (lf 963877533915988008) (lf 1098968476817391652) (lf 10470203538)) (node (lf 135801968320663) (lf 1008919572671741976) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 9150593986731289870426) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 1099000919389798492) (lf 3293449) (lf 3293449))) (node (node (lf 14832345237) (lf 1008911876090232867) (lf 1098999263142838320) (lf 14832345237)) (node (lf 1564859) (lf 9298086840443081441308) (lf 1564859) (lf 1564859)) (node (lf 7449960527) (lf 76972189859852) (lf 7449960527) (lf 7449960527)) (node (lf 3440955) (lf 7248314376) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 9003001976861882023948) (lf 4630618117)) (node (lf 22542605918217) (lf 7084306408210998558736) (lf 134148204101736) (lf 22542605918217)) (node (lf 102158438020456222074355730) (lf 9297996778346138517550) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 1098983323579875366) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 5637693464) (lf 9002956945263654748180) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 963856087935844376) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321749) (lf 7896134310629814681664) (lf 6510321749) (lf 6510321749)) (node (lf 2105583) (lf 122609640030276) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 927848737299611694) (lf 91266713419814) (lf 14429905047)) (node (lf 8120705081) (lf 1135039055815114776) (lf 8120705081) (lf 8120705081)) (node (lf 7315726437) (lf 90166329114632) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 76972793364488) (lf 3473689) (lf 3473689))) (node (node (lf 1564833) (lf 1080977173353726030) (lf 1098976173398753330) (lf 1564833)) (node (lf 680003) (lf 9150666010240467468316) (lf 680003) (lf 680003)) (node (lf 62129856913457) (lf 1099000914021089292) (lf 62129856913457) (lf 62129856913457)) (node (lf 3162439) (lf 6789068428839538032652) (lf 3162439) (lf 3162439)))) (node (node (node (lf 91269532598407) (lf 3506559) (lf 747678906567671828) (lf 91269532598407)) (node (lf 57727649128457) (lf 9150368766067990708240) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132995510293) (lf 1135002771931168814) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018101) (lf 6375899184) (lf 17249018101) (lf 17249018101))) (node (node (lf 10035244966473436872712) (lf 783715955829489692) (lf 990882084149395492) (lf 10035244966473436872712)) (node (lf 1089971177395601554) (lf 819750793317302296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123160135155868) (lf 8855419045659984740416) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067553) (lf 120959097602118) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 9003001993354556440618) (lf 6107389979)) (node (lf 136352328261800) (lf 783712102706954268) (lf 136352328261800) (lf 136352328261800)) (node (lf 7047274535) (lf 115455096930312) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 801730896981164040) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 1117010368419266646) (lf 9002956965054864048184) (lf 6509830173)) (node (lf 129207314800843) (lf 8264961092519480180776) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 1004423673115541524) (lf 16577896691) (lf 16577896691)) (node (lf 3293523) (lf 747674507178983436) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5033385995) (lf 878301992559493136) (lf 801722102230433812) (lf 5033385995)) (node (lf 15772016811) (lf 7600923328666862616592) (lf 15772016811) (lf 15772016811)) (node (lf 2040033) (lf 8855301946572114755638) (lf 2040033) (lf 2040033)) (node (lf 16846250203) (lf 105015306403890) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 909817289648930852) (lf 12013756563)) (node (lf 1387172460260261908) (lf 927843783054671896) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1585320401457348640) (lf 1080981565829988436) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17248821441) (lf 111057922941002) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127537679366701088780) (lf 107214866645050) (lf 120952453627952) (lf 85837127537679366701088780)) (node (lf 12953542813) (lf 837755298235498524) (lf 12953542813) (lf 12953542813)) (node (lf 8255266891) (lf 1004392886252634124) (lf 8255266891) (lf 8255266891)) (node (lf 3522863) (lf 7248150536) (lf 3522863) (lf 3522863))) (node (node (lf 319523) (lf 1135039060579942512) (lf 1098989367538040900) (lf 319523)) (node (lf 7315628045) (lf 9150449844055423057960) (lf 7315628045) (lf 7315628045)) (node (lf 68727597867093) (lf 105014366863396) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375457) (lf 76972793659404) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1098955282677530636) (lf 1335435)) (node (lf 100616656707719) (lf 7084252365015470014480) (lf 111057923014730) (lf 100616656707719)) (node (lf 1974417) (lf 7084369475098456277038) (lf 1974417) (lf 1974417)) (node (lf 8121147479) (lf 1004396186532397094) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 92369915805720) (lf 945837291111759892) (lf 10537246853)) (node (lf 1071961176664227982) (lf 9150593946049359642640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 9298023806540972556346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 1004423675531460664) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 91264028901414) (lf 1237015)) (node (lf 9076653869361651826838) (lf 123151745450008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 9150666047623862812768) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 134153237332072) (lf 3260685) (lf 3260685))) (node (node (lf 270359) (lf 1080969474624847936) (lf 828760192534904882) (lf 270359)) (node (lf 11806208975238511067168) (lf 1080949679992766492) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16175194343) (lf 945832893937762316) (lf 16175194343) (lf 16175194343)) (node (lf 3375425) (lf 1098989367538040840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 738671705970737172) (lf 10000375941)) (node (lf 57727649128487) (lf 8043537100045640073232) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089990970954113218) (lf 8855301942174068244526) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440393833) (lf 105014769516586) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892968591) (lf 119859854393368) (lf 81371109064724) (lf 13892968591)) (node (lf 1466419) (lf 1116978477548142616) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 9298086860234290741312) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 6980100164) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 963877534318641198) (lf 9003001991155533185062) (lf 31337759285257)) (node (lf 35737953443865) (lf 6862945485923151052828) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852630117) (lf 105015306240008) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 81367081844744) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 117660831105108) (lf 945857082321043512) (lf 1564827)) (node (lf 5704818693) (lf 6862972514117985091624) (lf 5704818693) (lf 5704818693)) (node (lf 13577380161132323242088) (lf 81370236190740) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342663) (lf 7748299120674179547148) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271621) (lf 138551552344099) (lf 801722100888240148) (lf 13745036271621)) (node (lf 101166412513444) (lf 819734302656217104) (lf 101166412513444) (lf 101166412513444)) (node (lf 12544308438262509879316) (lf 8855419035764380090414) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284664) (lf 115455096930352) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87970662170764) (lf 864780749122306076) (lf 6789203550022498926628) (lf 87970662170764)) (node (lf 3825623061) (lf 1008901980485435416) (lf 3825623061) (lf 3825623061)) (node (lf 138553499295900) (lf 9150593972437638709312) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034753) (lf 6980100166) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 97863783039024) (lf 14698127515)) (node (lf 11585104751532957909034) (lf 8855220867485170778140) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135255904018598) (lf 122610311200776) (lf 135255904018598) (lf 135255904018598)) (node (lf 3326245) (lf 90166933094408) (lf 3326245) (lf 3326245))) (node (node (lf 4362346513) (lf 1080983770423492698) (lf 101162318364728) (lf 4362346513)) (node (lf 1053955576127045770) (lf 7084387486198430908456) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 81371108990996) (lf 16577880275) (lf 16577880275)) (node (lf 3408215) (lf 747674510937079820) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476770955) (lf 864780748316999696) (lf 9002812830075578630164) (lf 11476770955)) (node (lf 1400997) (lf 8265006115321614434320) (lf 1400997) (lf 1400997)) (node (lf 67626072694859) (lf 963870381587464246) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 990889780932476978) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 878301994170105896) (lf 90167201792036) (lf 1220629)) (node (lf 65424633258007) (lf 1080966172666970136) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843421) (lf 1080987063388209236) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 1004423677276291154) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875768844) (lf 1080966176089964602) (lf 120952453644336) (lf 10478164982626875768844)) (node (lf 16980074653) (lf 9297996768450533867548) (lf 16980074653) (lf 16980074653)) (node (lf 16846250187) (lf 1004396184787566604) (lf 16846250187) (lf 16846250187)) (node (lf 3309873) (lf 97863783038984) (lf 3309873) (lf 3309873))) (node (node (lf 1368227) (lf 783705503086870544) (lf 1098993765584617540) (lf 1368227)) (node (lf 61028197556295) (lf 963862685006069800) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121131093) (lf 90166329393188) (lf 8121131093) (lf 8121131093)) (node (lf 3490145) (lf 801717704049704972) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p37260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c899527589da49d21d6c1ef07594c6e1dd931aa6ab078496b52a78dca4a9a975c57925d54b0e1dc92c2a58b0ee496252cb8bce4b2a955c3b925554a061019280a54b0e3c95252b987724ae294bc3b3252d49de1cd9276a4a71344929429b87360a6a150c39b0541083e0fe820e881b13c4206449789da125a1f1c3b907c50f761dc83dc87b70ee41ed431b87320c6a18fc399063d0c861cc8320887f0eec21f4373872e0dca116c1ff045908a60ff8228845f07fc11742d384060b4a16bc20305ad111e1dd844688830eec220422783fe089a237c4ef08dd0c661cc8318863b0e6418e42db84060b6a16ac20305a90b6610182d884fb080413e43df87720f7a1f0c3b907c111161dd8444893f13b424f449b89da126a24cc4ed09311276276849ca62f0eec98b53538a964b3a94fc203253d4a0e1cc9282a6a305149a7c7fb0e6b20cc39a429d844e08b42ad829c8e9b1d340d7534d80760f02972d2e507814d2e290860e8fc720043f1478d90661e329a4c05303994d1e2d185c8a0af089c114800b0a2a083a784d0571e114d162ae865e82cf059c93a53438d9e0a5c0e640bd817a02ec01343c187620f029a0c523003608aa899c4e30dca13e282cc6e50976041c89e92bf2679110e1dd8442a0af415c82c845b2265415e229844f20ad4cfe25d932ca67b075499dc15102f14ce622991f8a66f116c22991faa66b059c05981cc8fbf1b74273932b084e1f9c3f4884f10861fdc3ef84f9033e1192999c6dd097644f4998c1d7265f200c0bc87498f561d22996c1e3263d4cae0ab8669084e121a27ec4e309f94ca62cf859d0a654c9e3fd8831906620c289ec4e303ae12ec27c502b87ce0fd48155139a17a48142289228a0b71ad435e869a8887179c2214f09a0b644f422891389bcf379c78484511d9946468be907108a24642221c0fb08854c9649388cb00c6225a991c4c5096e2eca990c09314254c7e27186e509f24aa41d2531d8aea01c4289826f10161dbe3ce876ea63703c4222531989de13ac23c531789da13bc21f53158aba156c3675313855a3102988c3bb01e2110a951c6e925454c3e1dd8442a61b1554027856b00d24c2e40887178fea1c5a984c0a9051d4c1e36985f90d0d0a7e1cd829ea60b14ec2b55303819628c451b82ab14854c0614d92fb8b56169c299503583f201c413843ad8dee0eb280ad01525f640641f39034a5f7405497d83e520394bfe29d83c0a5fb07f412d831d045d4bee1f59015a05240941f89014a5f3010c08952f784ae08f47ef52f59ed63ddc11f8faca5e71b5434352f1a23e09148bc52ef872e17642ee8372a5db0fb41f49202a5d707e403c82708f671fd43d952e98a96183a973c6990c214b963da872f8f3a1cba7d0cfa11f56113c7c952e387e20fcc79c52e18a3e148433e52df821e05e296ec59507260ab4054828ca5b72104421881ca5b31b641d152d789c61b8427d52d58ed21d5a969c66b0dce1b3a968c07904dd4b3e0fe8043041d4b3615382b114994b2e07d8446860b0e4418252c98e221eba953c38d254d4b1e0139255059e0c72962c08107b94b0e0af815d07b91dc64278770a583138c27d8177257f1fe495ec8430e811ede3db87c48cd719b43358532a57715ec2d7422b83fe08aa95cc08107bd4ade1ca86f106920eb295ac57f07be0f6c00f86730a654ace1ca83aca563069c06a52af82a61222956c595054e1712955c08107c14aa63d387ff90021ffa953c1e3074d4a96334815706c14a8e2ce86cea54313b41cb867b0d9d4a7e2f380fb05ad4a7605b929b83d6037a94cc5d70a6618ac30952978ab201441e55295846e4a4e0fa929180ce4a3e3ac8711907a1c42946c6e90d354a2e3ee884f0e614a2612881f4a50f1bf43d65285849607d240bc82b102d4a0e31c813706394a062f2867b05b149fe0eb81af09f21d2c42787f68e5b2064396527d824e187c0a4864d24f71ce44008836a4f306d40d9829f0d860c7a93bc5a3053d49d6337849a823b047408bc00f022d49c61dc9270a4e749ac08952718b06022c1ef526b81da03ac0e652678ad61d8693587608fab03243ea828324cd49be1cd829ca49f13c42d6840c9037080c92747bd8fea1ef23dbc84f10351bf637e87b6a4db1edc935c83b10191da641d8768a4d30fac8bb47d5819249a2382c7050fa9203e2aa83c88e031c0440747b98e021ee2934c03100563fba933c031005e43423b1c83d0ec50a661cd8298a4cb1d8c41e876aa4c71b6c324526190761d8292fc0f1023549760ee84e300c613ec92dc0d924b31ff4393c8230e4d495e0988135004d4956099812f004d494e337815f09351c3605482a901ad1c2e3c9884f107d0e961c683a48c2f165437084e50152078427d87f70ffa1c3438587e70e4e208424480d507de170a308c6170a32184263ccc79066e0c941998bda98f3494c63c832717ed494e195833b17a149469289253067a0cac5745253a4a231e41948b10a4a30cdc192833515e1493e07785dd05ad493692691d107ea46f2926c3ef07d24712925c1ff0036148c117420786120d4a0fac1f5040d49260ff8521059a08ba920d241134222041568934a48349044a782a91125491e07780270a5a0b62922c2ab24870ad4525524185560ad4438523f80a601540e6523d85560ad452b523b807e046a91cc1e30745) (ReplayFast.packedGroup 6 0xa7aa29c3bb07721262a28c0bf053d513e0d580d6a6fb4df40ba544d8e821f3aa25c163039951261a392b328631ad435b9430a88f1d240bd54458e8e1e62a21c595042220ea425c1510cca212c0bd54418e6a1cf2966c6d726aa4d8c3fe86a7259950fe115831ea87b09642e2543b8e921a1a27dc4c109f550e613a926ea86f0e3c3c9870906c2047ca1ac2bf063950ce3808512a85f086414d82990d8650baa18c219053e50be0e1831ea6df02fc9b7542d8e0e1db2a15c6d9279a0e9aa14d36126ad50360eb8107281a44f2a13c5170a4e184a391c723080550963f487f8a847018c06b5421874a507e0bd941d8e8e1e9aa0dc0ab01a950669e983c0a82f164c05592eca7f316249fc54158fba1fdc27e415d83ca027406f415b82b6057401354138bb64c42189c31305ad1d2e393874aa8231fa43e3540f89fa50369a7814aa8171b649dd54099fea3fbc1f28ff0a80f0fa48bd54058c621b3aa01c3cf2803166c20153ff8bc21b3a9fec7010eb14fee9fd83f307da45ca9fdd17707d2461a9fcc0a90b2a4bb29fbc6d907491c8e39180d4a7eb1ba49a353f381520aa406a53f189824fbe36b9356a7db1ff441087270fee1dc415980a90b2a4ab441d824501ad4fae0a8866506c54fa60f186e509f94f9e36c93e5874a4f8e34493e190321e829efc219063e070c93b45c78146069c2e353dd89fa4d3c0a453638dc24d8c9aa53db834e4eea9ecc15127af05ec9ead2bd0ff213da9e9c75f0f694f4692c84fca79f19a41e78488a79b4de40a453cba4aa0c7a9e4c0b108094f1e33d849ea78b041c0a253c38136025c01353c189be127298fc2b5263d4e162c99384a77f0aa405493baa77b00fc05053bb874a4e3c06a42d18cea05841688372a76b165415593b4a77302dc9dbc27324dd4ed69ca93b3904e170a9cec5890daa13240a98663079e1a249ce8488a7631d0c39a81448e9b4af43a6484b8d121d263a4884aa75f05ec9b480d4a75b055c24453ab84fa0a129d4d36326ad4ac6958817aa74f049c0a453a582be12729d1c1a70b26100a9d0c153096a4e7e3318488a73b1e74424537ba6f6170a9cdc1690cf612729ccc10702f1171e1b1826724dd17062e386a10b814e5e0eb9356a72b07549c8538ba7164e4e3d387ff09f94e4637183a4a71f1ca43d3538d816e49ba9c5c6e507494e2605b9370a70f4aa49ab53858156100a9c1c15102f54e060bd937fa57e4d5a413c7a9104d4df695e8732a6f74dd427e53798e721e9a9bbc5930b894dd63ff88248e471f143915373816e09cc9b8c5a324dd4dbe2d6926ea6db166c147536b81ae1cac2e253698e4e1d129b3c7050f614d963318486a6c71a249b0c8190ff14d7e9aa925901ad4d7612290d8a6b70e541d653598f4e1ffc89953438f661d3a99ac76f0ea14cae0938144a63b45b48b18fed87ea3fb2984c7550fed4c0638487f6a5ff079c95952fd8e0e1d3a92dd25b26a94bb606a85c30e571cac41352d98156035a968c44f20c54b3641085c2a58f168c14d479b86c61e6c40152c18f260d8295ac0fb0bce0b62957c00b002e046a951c8190d154a56343853f0d114a161cd9342a4ff07e498e5279a5fa08aa923c399258d48e6271927e8c2f129430b429d83fe0a723efc61f0fbd215e1cd930090ab075c9604853805e4a5227cc6dd09f121461019246909f13b499a484d89ca4caa421c3ef25d9210601892fe907b19b4951483b87264c22419c2b3259920ae1c692d8905315e4968482389ca4aba407c1b724f120061d9880e8feb0ee495a47ef8a7a4a121d3c38d074d0a361c9828c84db07e4136427183f209c2137c1f904dd1c360ef870c878b0ecc1e243cb87660f2a183c391060d085e0fb8216842b07dc10a428f87260a3a181c39106050c061c8830086bf0e3c1af429187260a423d5c38d24710e8e1c683a287430e341d0439f871a0e7a219c3b708650f1e1d983c687930ecc1e4442f876e10ba21bc3b7086d10c61db8430890b1394242448989ca1222201c4e908051d063d587408f531eac3d4479b8f561e6a3c8c7ab0f211dde3d587768e771eac39d472b8f561caa0d7c801035d1d1e40087468f9b20043e6479d90021fba394c8010e511ce6400873880131e74004475f8f3a1d7a38cc79d0e311c1e3fa87068e431fd439047d78fea1f5a410c82310411f2e41187ca8ee7208c3b947db90661f6a3c2c8330f091f8641987e09033210c42047e990861fa23ecc8430fb11f0e42187c28f2b210c3ca478390861e0a3aac84f0ea91c2642787088fcf213c3f347dd909e1f723e2c84f0f891e4e42787928f13213c3c4480b903220a20acc82b02b11df6415877c8e3b20ac38e477b907a1dea3a9c83b0ea51bee41d86fa8fa320ec3e846b190aa1ac2404c8510d61201e42b86b0900b214c3584755909a1ac2289c8070a251d4e40285128ea3202c289474f9012144a0d7c753035d1d2e3a881ae8e831d540d7473d8e9e06ba384c74b035d056639e815880131c2400447078e0e0022381c70300111bfe37f80088df71bec00444fb83ae138c27d87f910861d040a881791082199434387f7109e1e4c173836086bb0e3c1ae4361871e0d821b1c38f06c5121e272848688cb139c232446789ce119a202c4e9080910d61db8434a6af138c27c44f589c613d227bc4e309ed059e2768166a267)) (q (ReplayFast.packedGroup 6 0x13c77d86fd0796118c0fa87590e0215ac31e847909fe3c4422b84491bba504c7814efb805e15540278399072a1c3c40680690ad60cf431e83531d4938861cb839b1a57160c045827c8fc716ec2b445d3872e0e2c1cd8ec91dce34ac70c8f21076200f42e88e4d07ea0f9c6d98efb010238822e8c555009e07ec2ba81f50eae1d743ac86fd0ea61c5c3808801079617542e985d100d215a42b5859329821b6c3f18806aa2b50cc2b555138aea1d4aa88c25b259d543e29082da8c2f055c3348616a51f4a3c0fa550d87320e6ca85c3db07ba147c00a822eaa1300540504e378aaa0f12719c48b255538a624584d49bd30e5c1cc80fb0bce0b6a6ddc5dd05a935e67198dbb1bd20a0c6bc83f51c51389627f84de9c43160c13e4dbb9b76388416e8e2505ca38dca83c399072a541632d8352aa0718f41a955018aaa013c1e554ff8aaa4c12a7ec0f1023136ee1cb839905aa517c2ee8dbb05de38daa7dc39707320b5416994f98a32003c1074351a9f20d4298dc5db263553e635d83990d8e0e541a7865ea9ef152c10753698b2a4da2a7ac38f0cca1d52a79c7890f3d53c637181df056a4eea9e9d3d303e953be10081ff053510f621e846ea9db0eec4c48991132a2634a75c427079e12ac90a54e98dde17229ffc5e527fd539e3328688a873009c05e94388c2f0ab430b54e58126074c0bd54e3a4de0a7c13b821d0a6550060589400a9c31ad436185c8a9bf187c0938466a7e3129c33186d703ae51649f854dd83c202aca3484fca9b7049c36e94d983ba535e0a287350ff613f2a6ac1690cf6126aa2dc6d728b5534e05980b5004d4e3e9c783a6a9a30544a67c66506c1533636b84a726ad532e0f0941aa993189c0968306a98f07aca62c34d2965530e260817aa983049c30f8464a97f132442554bd8f2a2022a5dc281253952e68cc8fad0492444aa5bc24d21b152d62a483c0a6c34d8434554b38de24acaa58d4b1296643c4124916aa967095c12890cea9633db47c4824b1eb152be27e94ab0f22200aa56c1d702a612a49c054a1866252823cdc15103ae4fc4332879aa9570cc40928621060d4dde2b29376a95304dc23754a7894e2b02a52c1dd0291528e30f8648a9430494a4a549fa02a210c8f883f5243503d607c80f50399527625e84bf094a2ebaa4dc4bd097e2b02a4cc4bd097e12dc5d15497a02a1624421921aa92b1b749eec1dd27b9524e6788d1f1a46345c9ce8bb2a923076c36c948f866a0e8a189d2490625523610c82a0a917062493554898f2a1e82a43c669275952162ee8612a907054c25792dea7f3074c36a809327f14ac60e987290e8e4ac2a40c09303a64fc4a35d25901a91d2e3a580d4a6c70784980d3d101ad4b362718127260213f2063c151071e074c9668175018e032c39e873502814b363a1873f0e6a1c2406481408f8351ac0b182d2875b0eb43e0838126c652049665417809a085a966c589259a337ca0b837b1939505e2c486d50cca1a24424883f108e1e743c988210b861654620941719b2133c8ca5363875a0e049b1948189863322a28c5ad28a14d8e1d6837b075a1f041c08589193a19949b18cdf055a310436a868910921e7441f8793282e3364267867f0c223324a37c603246951ae94f946b05a9505e0ab8363279e099ca3747c1875a0e0467143ad875a2a0c6718b8d0b12024c26486d503a6212c64e9417055a5204620827326de32f40558593273a336433d816906e64a7c24f83cd07f6100c3e287c0a82f2a0c5c681d319c61b54049858927f23104139936f282e32f2a40c58901261b5426481d31096327415982ad17ee31041398219285e0a6c14c83230d7e06f45888373020a0afc0bf874319921e1430182f4a8df4dbc65e43ada8de0eb4516948106ea29caa40c4c90b121b5433281510d1221243a38a1328fb04140e88178a8e3075c9f843ad86ea0eb29b4c2ad0b85171e1568b60875b51bc2e3936907591e3e39c878e875b0e54a3883ad06461b54a3e8b7d157e2dc42c4866503b2049434488450e6a0514a3fc10b174151f636a81d30b12024c4258b0118de0414092947ba76205faa3cc105289f0b04a22c66502a20d84a2281788b8f51bc2e393698992130c5d045c7872a51c41d6834728f2171c1598b7d1602024c0e9810500c603649b4817e8b8f0acc36a8665289e2afc2c481d900c61a24424883f108e1ca43c9882101ae170c054858d0b8e2d82a27c2b3072a0eb419186d503a60544a2793210b12212aa27c1d3020a018c0bc87430e8a1cd4393944f028151e636a8b4b28f22f9aa38d47128ef12f42648bb2a8e31b54a3d81e126aa51c4a3b87fb0ff231bc5be878d257a20642c4809326c61a2c0bf817b0d4a0bb417381a5060951ee36a8bb3195651e60e985890126212aa38c1e126aa1fe43fe92bd0e4e51c4a3b8b7d01264ac2a3bc66528eb16249d454718daa0acc156947128922d2ca39d46d17cd51c65b084fb186951be5518bb728de0dd4657546f8992024c0e9839502a219940bd87430e7e1cd43c983610582323ca368d1f075a0c8c1a38b35182e0414031814aa8db1b5c27d546b8bca126aa34c40328cf1f2c3fe546585824a92a31c2c106c1518625c81dd28b5517e07782d2a8bb180c25c866525e64d849aa545ba6ae51669b08686a8af02ac0548c48a7531b5c9d45455817a) (q (ReplayFast.packedGroup 6 0x378e17282e31bc5380e6ee82e31d0937f617183f11cf937de1cb8395033237c634c83889bdb196c3094de98cb618426dcc6df0c920e9c6d9c7a9107135d636f83a69a9b151c6fb8df11aea373c6dc8d751a9a36ca6e7c193023936ce1738e189a9b0e5c1ca8e131b660e2434c8d4c9b67384c0cc8d4d87e23822693c03f1a4d34ee28b8d3a9a4f064c92f47d783be502a2a3c5471a4e35346ba8de91c0a37dc1cb839907360b4ca2f82d501c200746dc85cb0a4e09f46f68e130aea1f5c1d882c903ee1d3c2ac8dfc8faf11443eb843508f60f9c9558e029a9b3a946a682831b65353674c8d4d050635ba6a6c39707320b4c16a85270736007413e85cb1a9a349c6e782831b1d373e22d828307620b240fb8d7d0aea34b46d388410aae4d0a6a6c2831b59349e69385450a7e3b0a693ce9b0a823a947904547857e349c2a485471a99349e74a8e991c9a349c1778ea51e3d36f6007801d0141349e6f48dcf1d4a378c2278dbd007a0b241198d269d4b0e5c1cc8dba9d370afc6a64e99872e0e64a2f4e6b8b124bb2726c3970732517c74a8de9072e0e647268dcf1cd6113c6dd8de29cd700f41e087b50ebe1fbc6de4e4d9d2a00f41648557072e0e641cd82ef05a60b5400e85cb0a4e177413e8e4d1d321fbc7354e9987620b240fb87570ea615d47904e95857e0e5c1cc945f1a9a0bbc6e14e8f80ce4c2c2b44e779cee00c40158d8e9cef351c01b8d2c9cdf15542b44e5b855a0ad456d4e4f8bb64c3a71ed2c9078135e601e8d27a83207d2439c03107824b24033438b832e046a164cd7907320e6c1c58efb1e0621cc9e9823104b63a3c6a08e951ab60ec42aa804f1cde07ec69386fd0796118c16485710a3e149c3a9822f0baa005c72d42c99d2a350402786fd0796118c0fd8e8f00620ec41cc839b1cee3a5437e83c907fa1da40fd8397073609f472783df1c7a1d4c74c807925d60b2437d4e7780da005400e822f0a421bec0748e5ba61e3a6a693c80d1a4d393e1cb839b04fa3a5471e83c90af20ff41ef8e989b2b1ef43a7487383fe0e641cd90571d4a21cc6ca82831a5936561fa8d6490e7356c78186cb03921aec0db88731cb639dc2e48ee10b760a0c06f8d95019621f61cb839914e20b0453148739ab608c47818ea51e223bec0e481b707320e549828e4f0506037c6c28ea9019621cc192887ca60b3a9477d8f0304623c440fd82831d533aa41cc83952826013c2aa803107620e641cd94ff261a203409f86fd1ade0f2408c83fd01c2007400b86fb045e0f4c28f83df1b353aa62aa8399072a3aa498294138c7a4942754c04f00620ec440688110e2e390c033813f0196023c6de86fb01c20462752cf031d52351c027825927a63a9472a88110e2e0a0c6c7802b1c414f4e0ff83990736415a788c3990736002c10482269d4b3aa42aa8e5504623bec2b485bb1d85349e7528e950aaa349a781cf191d7a0fd41418da69df73bec75e85411e313bee29b853b1d850e2e1c58efb0a7a14ec6fb4efb9d7a1524707438b871635e2773c0e90df53b7609394a31daf49ec0a24ecf856a0ab461c4ec9891610fa721c04f00d1388606580669a77149c30745b38016005c08c435187320e541a8438b8716356c69d85b31c1e34d61728e828b67356c2f58399072a38846fe8e131be2173c1708df31a6a16cc11883509c43356c1728e431ced34ee6fb82e51ce116ce2aa81fb07620f9c7018e211bda15d42d9874e8ba70e5c1cc839b044e08a400b950e87170e2c69d85d29d6b013c09f80689a7734ec6a68d5b1be2390e742803d1a7e09443914d5b872e0e641cd8d5585aa0b4c2908d53802e08ba6a6c39707323b246dd8e709a770e5c1cc8e771b763b9a2e9c39707323c7c6dd8e8287170e2c75e85d31ac1205e03f827c8ba73b740278e0f007a3c641cc839b1cca09240fa87570eba1bf438b80670186032c1f883e71b4e3c2c77880810ba208bc00581990141174628f854f25720ff41e4438b8716174c6a38d6507ce354c71085d10aea34ea2e8c3e71aa6205c2e585d507320e6c6aa83f107ea356c2e88d2c9a4f1f8c728481787ce00f41d8881703f6144c3a887b90ebe349c11881f49a4f0e641cd82270452011c00a851f1a9a354c1ef83fd1001205e2aa8d4c8ba734d41c5c1fb072e0e641cd838b0462094411382291bee37f47098047002a147c290854f076209f46f6857507ce380c1ef83fd10021ee469385128717174c1c58ea91bfa3b8440b83e71d9d205e01e81f50eb61d6440b870107e23b5c72185bb1cb5390e7108e430aea0714363856f0b1618f433f84ff08f21354245846e87170e2c6fb8e1307ce380c2aa83b303f638846f685750b661d3c2e58d278baa38141cc839b07e20fd47048d750ba3122c040844507c2005c28f822e8b6738846f685750aaa013c1d981fb0f7a20041e583fd08c60fc4a868e09091613fc70284790baa18f43a9880d29fd15ce01883f507ce16ca1c5c555009e0ecc0fd86c10d9607241c581bf005e3bec6938ec303ea17443ab875d0eb238fc37e87170e0238841e580670ad210347578463018616c42b987530846172c2ea84ff1d6a127421f4efb805e0ecc77d93d310813bee0178efb0e470fd41f381f50b67155402787570eba1d6437e87170e02200403480670ad2076405585bb0b661c8a77dc02f0aaa) (ReplayFast.packedGroup 6 0x3aec704850d8a1a14dc763450f8a9637b2286cd4b005a3a4c270d31904b204fc31e930c89070b8c74644679c2610ce3de875c853b3a7c6af8155805a3ad2056c0ad0a763ab2056c0ad1c020bf40aa95131d59055675683b11aa221043d7870100923b943f18e5c820318f498c40ad9cba35440248ee500df00bc29e87e310261d7c944406ba5aa4baa02ec02f2511012e1b2829c809315546a8855500d63bac024844705fa35cc6cc9543007e0b947018e78809315540358eeb2a7200c469485530a12143427584e109da116c17383c10f5a1ed43d887d10e5e1c644058e792a463b5402480e70866044421a816d02a6012c2b086070cfe12d426d9528809315540358eeb05ce39e4a918ed52a7200c4284845b07821eb43e8850d020210d409e85552a7201ac775845b05de550c08080491a5204ec27085530a1a00c428483c10f5a1f441738e792a463b5421984670fca1d043f087af0e021544287851102aa120c37d880500ba190479285b90add0126018850907821eb42aa850f0a22012437d806f05063662035cdb70159012e035806903a6012c024873d08cd02b62aa8e97015a54ca58ac81b1c4502b62aa8e97027e155492d8eeb04b254e40188d290a12143c28884eb09da13c4a5393191daa18f422880e707822c7c58a8b1d0f5a1ed43d780ad0e5e1c64380811100d215bc0a984a900961b8491c55338aaa111c17e8d731b32550c16e8dcd1cf1496e17582ed24b5544e22d84511dd6529c76a525b85fa550a73dd2610e1d380e077819302253786a108db71d3a0b7473d8dcd81de371e0c9923a9b6f196c98c4d898e321efa6b9cde1088e35cc27684f11b120f9c6e34d89a58a373217ec28305fa111c6b98d83832e04721c5c0ef071535fe35c86c50cbe4c6268ec1e124b5346e0fc85372a250bf668e82fd18bf0e1c08e42fd9a3a111c68d82fd050636ac36481cb0d7213ac2768da51b621a046db854b04fe54449378d7f0b92360c6bd82890b76317c2538c6085fb36ac36481cb038e1ae43628e03063e0a0c6d28db11b1a35ec3408db7103609fc6c4926f1afe17246c182fd051216ec6124e039c06152c30a85210bba54caaa5c53b00624c32a99c0430d9a1b240e581c70d8a046400b92791c8309fc9374e039c060a0c6db4e03aa961a04a994d1b888e36ac36486b90b92390468d8e032a970a0c6d24d1b89da552c68d4e039c82380caa5c5bb2a670a0c6d84e0389d6380aa98c3352a3f051481ad379074539061418d829c0712946904d1d888e0a0c6b947ef894a3472223c4470fde0fd46e347ef9b56111ca8f87ef284214dca9684eb09da13c41fa8e412a723adc0fc80710aea0edc701871b102a135426b8d4b0cfe05b4015858b2a66025273ac0c30845392e2ff8d068ae300ac98644479b56111c29d8ec6888f36aca8f8de1088e3c1ca968e4b1e4a13b427883db0ae23b1c01b8e750f5a0f041f9844f2a623c5273ac1f91ce93c962aa8ee49e3b00740894e75876e1da43a990350baa17341ac8e891e3a3c92429c04d10a5380e2ba87690ea6380c2ea85cd06b239d478e8eccaa930bd4aa3c7850f2d1fbe1fa83f71d7500d601a87eeaa77326c1568c2aaa634b94792551faa76547ca9845678ace1eba10ac557009a091410a52898a7a4a22aa2c53d03e94b960cb84eb09da4b92aa1c5551c014d660f186e526b20e9aa9dcdcd07de3782a98d53107e654eaaa0c2571cc15136a268402aa7f14ec128856aaa7b02ac9b1553b87da3acaa9cc5551d5954dea108efeaa6b13ac27888730ad254ce06185b1084554c677783ef1e2954a62aa8edaa4fb4dd42e145678e02159a78ec5dd01de0b6239ec7e10e793bce9a893569d830d1493e4dab9b563bcc78e83e71d81111e27784ed09e20f741ed801d0a4e111a6d5c4ed09e254a49628daaaa5f332c68382ab18ad54b627684f10116160c1f1552b8bba0b62a94cf1d07ea3b02972c69909b502be07392e5022102b605680af0df5549e418864caa4b4f84342552389de13b4a0c4b2786420d4a55ccab92a462c9c2608b2caa4712a425a8b329dc303bc770552189d613b426a838709ad547e27684eb032e135aa8ed51926ad546e37093552a334dd42e254bd8cd252f4a3255178dc60e82a87d3e10d0d54361448214a84313bc2769420a5f303bc97c54a988b611446db8da1294f176c98b542181e21102a0cc3bb2595504e36b868aa7b7132404981d30daa0ad49ed9420a8172e8c2538b9aa7cb1b6433193e4a8134feca0453d3897a19249939356a68707fc0fe825ea60b138c25c85f709f24bb6993864895732ae4a538abaa59303d498747e384ae1f8a7a0c30924920b5a790c05104293c463ca83609df73bec17282e71e793bee7a082ef1ead1c7e396871e9dc30dec16c4ea98cde125a74dc52104593a562c183e09d1713540af84de9cfb135426f8e4d82be127a70cc36505b1384e2aa804f0791380e2ba90349bfb0c241164df78aae505a6f8c5550ad5378e18482d69bbb18e4a544dc1806a00bc7984d85846607d26b7c397072a065c6f84d4d9a9a151c6b78d4d1b0a151c6e04dd38dbe0e8c6e1cdb30c9137066e18de31b81370e6fb8e031bfa37746e94d859a9a151c73882e31b8535be6c282e31add36b61f38dac9c13196c9734ddd87e23772702c1d5284137066e082ef1d15)))) (q (q (ReplayFast.packedGroup 6 0x3bae0168f5a9dcb076c7494ed5820a535a766c4fd02164d4275bc1451d6b06940ba4ead8aae15a2753c1e31d253a7e0e180de9d3b44cc74bd2a90f553a4e37293930f553a3698580669d1307ac9594e7b9f16032c8074e798b5a108a734c6692611398608294da9cbb041472cc1d128f5394e12b92f49c7b101c93847658e3a1d92718ce3109f938e6310864c9c6b38d487d83eb21ed38d61f383f1220938c63fd86212a4d38be99384fc903f20c440f4e2d816e0a62715c7fd104216fa713c2950b5d388e71190f707de3f3a711c3f507ce3f4270fc1b1037a037a70ed20b24460fa481e4e178062381e02682151c0739ec0334e01880e4ae26fdc1e501bd37de15685689bdf529c9644deda9de50e26f5d2fb29c5379e0ee940e9bc307749664dc183be4eea6dbc52d248d368636993048fc714dc3f145738a8215ca189c055062536660eb94c29b1b1b5ca304d7f8dc64ed26bdc1df277d1ae60eb86b8888f07842234d778a764d326b9c0b1280535a60ab93ce9ab3077c9f94d5183c24c7a6a5c1fd20ad13e627184f89a8b1bd4959480b8266202a69ec2451bed18c601e8dc0887b18c421e4d3983aa4fda420c3b1108120a60fc88288f571b943d54d3189da494a123d4b1048e09547af4d2980e215d41374cfd8c420c1203fc07f00f649ba67cc6e10b122c769b09470831f007400780dd031e028258ac15f093522f617482ed1ec122ee0dd81b303350f8e2bd83e29017087c18f47e5a9621f761298259296d1ed60f280b503991ec622a845b21711cf639e82e505c6429239ed07705de46b2397c72f236e0bbc83d472f85ca0b8c8604723a7fe0b62366c4f101720732362c1db02891ae625493568c8322ec45e85328c0f07540ef81db13f516e60f181db16611446a3f8abe8a1b14340878105160d1436558810b170513ae21384af2161138616082f4890716942994447855a02a4a359354885b1adc35f869a879713b4a25429d894a4d520e5c1d702f105ee0eb817a838f07549c141b98dba528a056d1330562200c3d492a680df1b740ee94152981012e15980d6806b00d47638035009637ec0248d4b00de3962025c2fd038e00d421680ad0a1a352c36481cb0d7206e432d85b904b601046c9804b04fe396406f85c924de4c0a0e3c0351a96095c72c4101a8162e7201ac03509c204040e3829d015a14ec01883cb088e35dc3918db0879700c4056853b090638f475a429d9a6234e41748446838f040401a832307961384056853b00920bf4241803b01ce0f043da87af0e5e1c643808eb50ad634c431e92e7053a05cc19e81108203144401acdb70069012e02586cd0d92072c0e386c50b72002c13f838324de4ba429092788097177418482d705aa005c025403589d6138429d8101007a36dc6c6844709060f043da875f006a394a080c4e10a76181c6bb82fd090600ec08046078a76111c019848302030f043d78701009204042b543cb89c202b429d94a70bd601246d084470066120c1e087ad0f6a1ebc37e87190e02181c320856b0ad21b6c6ac804f1c860f2ca6094a30fba20b2320d4a72a823562303c447006602b429d848307821ed438c860704b23562303c0331d6a3562270c0ad09c2181c01d8483294e19046ac853b07821ebc3808049009e095ca9a4641a94e3982303c2fd1ae650846f08e0689c3138430386411ae636dc70b8ea705ba373474446418c0e138439e86411c2d1cf629d803b09060f043da875f03ea385a320c24b1cd1181e27080ad0a7610b417e848300760f043da8719008216e42a5820f046235a475a8ea68b73152c12d820e89c336dc27045618dba52b2270c4e109d6144612c82551a7913ae72982571a891386056853b0092138417e848300760f043da87af0e321c042b485bb1ca63ad469e44e18a76012427584e11ae600ec1e087af0e0215a42dd8def05d2394a270c51107e21382288c53b1af113ae24184491ae600fc27092e51d3e0b747018e8089c34b947064435832a0472216c42d088e0bf46b98d7b1bd600fc21a8e3905ca380c7114435838e1b146db8e27063e0b7458a442d8b7238e421a85cb085a18f4309854b1bd60ba46db8e26885b38ac29d8483015a190421a85b91c7213841e087af0e02158471784ef09da53fc2758cf9085a33f2275c1c70d8a196c713831f064e2baa21ac4831c56138429d83c10f5a1f4428885611c5e10d43da872f09d613b4320811102da12cc30384d91c6119062dc8e39090602b471584e10a760f043d78701263218f432d94ff0672389a303c4831c56138429d83c10f5a1f4428885611c5e10d42dc8e3909661a6471845b99c56158471785cd0b7238b41f38e348b73120c0568e2b09c214ec1e087ad07660124a968e1f1a3638d22b0c4ef09da0eec9658e23294e0b9c71c451189de13b407380e51c5e506471144e1807600f417e8dea80970c2436681cb0095120e270848305d214446db8e928a23529c22b84511dfe382474e448389c2120c1778ecc8907138407f84ef09da116c6f383bb2596120a270c51109c215846fd845b1c39158607f84ef09da35fc2dc845b1bce158471c45b989de13b47158eb70ac3096c22094f9262d138628880ad294e3adc7038e2f0a7600ec2b08e9d09c235622b0d4a70a96096c10780411e0e0fd4a544511815a114422684531d9a) (q (ReplayFast.packedGroup 6 0x581e0e893570ff61fe439a92bd27e74fcc0a25605898217e4ad4560383ba04140bc81a52b1158063f48808abff13cc23c55fd898e5112afdc6e10bee12e4afa864b0d4a16ec34155f982464a46017929100b957de1a38e88a65f07740829351097644f40d2932e8b530cc497244838b52120aafac6d30bee1922af9c4bb020e13dc9a78142abe30cd4a8f55ef83de5312af6c5ff2bd7043c0498fc6aa3f076ca8f55e9821617fc76b4ed5824a07741948ed4aa3f0414a8f55e78bd617a2af2c2190696098a715d5390ff220643708589097a38ac321868a9c0f381c71c55e384060eec2f38532abc3189ca7a5449868e512410c880eabbf07747665047a08e3beaaeec3371d394d460ee810726a244f2aedc12700de528c22994d68c9f08040ff8e2c8297042c2b286db0bfe052a325c64f0d3e192a123c24704a652c2addd5bb1885573e36b95ceabb319942fb8686abaf03040e652ed8dba17fc25b92ecabab12f4ae9d387105557463c48cfcab9f12f427a55cd8bfe17e460455cb897a572636e85f909ea1fec3fc883110321924ae3c6a5260d57160ee84b708b65622ae1c78f060950466b494111ae52dce5dd92e516e5570624f81bb08dd56fe0ee81252b1156f6343874902f156ee62085f7187156e641888192acd504e2fc9412ab6f130c301868aaacf17e4ab355b58f1a0c12ad9c5f92b5556c612582331ed156be36b93dcab5b1b4ca4885f924f54bb697684f4a9c72064a714e3183ae38c2ad5c6d3097a0774ad4d45b0d4a4f4aa09c6d3097a0774a0955a78216051aad2c257047a092486554e38da617dca7155a383ba36842fb86a51b19568637281db097a4e1ca484ee5866a3b92acfc10702f950cea198e6eab3b042cac4559b8216117aaccc4d12749565e36e85f9097a192435286829daf3b5c32455958cca50daac0c4bf2b01564e36e84fcab171e24ac555918ff61f6c22f558f803a005c0605429897a50a4983558da6ae1fec3fb878d2b171e4c180828906bd56269a884f6ab0f0cf436e956eab0b04140ec93cf0397032c0e555838976076419e86dd2b025036065940cab03041419e86dd2aa6535aabfc1d9020a024c9e7557d894213daabdc1370641072e082947109821fec3fc8735257a050c0d281caaaf312fc9ea817eaaef09248265413a852504a58ec6dd0bf22c72abac12d08c92c762608b1caae30414ab85573820e17dc76e557182162e7a703ce0729ad55be0ee84fd0ff24af408294d71bce06940658174a97b0e44a5e5331a6624d5a5eac125024e2f52ab6c3490cbd55ae0ee81d914814c0e36e8c16a08f095c1249046a1cf2e749728b688e5f1cbc823d04721ce44526c4c04f2a0236240334efb9df64c0aab4c12726f9559e34286a50c9155960a8937caac704140a250e785ce0bbc8734f218d6e1b0c1a6865e8f7b1ef47905561820a1442aafc1512a85557636b84b926ad556e0f286ccaab30d0c7725557865e38e2aaac6e51d2f078c74b5553834a2152aa8d0fd04923e52388c12519f91bfe03387110dfd3a362b5804d1d19553e0d58144aa9b127424b8163261d550e092937d820a4df2aa0c1dd295d54e637084fcaa6b04940a255338dc213f40ee84a5161554a6a938cbb193235a466a55278dc213d2823c72f20991cf639e9046a6fb07449be8144aa2712fc9c054ff84c253fc1324307a6ae1fec3fc878d257a0c1c0d2817aa9ff08641a94e6199c633447308b8aa9f3013ca79ce8d1cdd38ae3708e2b09f9538e261868aa9870c8c75354b7905a528aa20d441028940d60ed8105206a051a951c0f7039949ee95187a0a49b49ec0a45007a49a403c80183e7200d52b6017805d009e4a42a55c71700cd52a609b831ea8ff0744a3dc105279d51ae310812500ed496692c80d09e4315647905461a43e40e41f49206a5eb03dc97a544b8ef61d640fa543983aa20aa74bc4bf1d2e4d5aa10c7e90f41505608281409df7081477d8f5105c63e02a07c7e71ad10676323817d82fa06740bf46478bf21b543a1874710622124983868b0d4a191aa05c03903e9052e32788370e72051e0a5819f028d500e0879332a7ef3f0c2dd8fc4a7e706940bc53cf898251c495f817e8c8f16ec32353bfa77e0cf41958a00a77f29941948a12a7774eec19e832b15dd4eee647832916694ed6587833d19c54d8619e8adaa2131b84a565103868a2c3a871d0e31f1208fc7b250e384ae08f48965047a206411c17390e29fa743fc7e983e922114c7e213806ea633130474e531782d20dca71ace35221243fc1f2910ea61b3d4c11f8f5ea20b0154882530ba09a16ec82753058f061e2a3b0c557042a1d842b453039df63d82783c6df03b63c1a725ccc71d4e33fa381ccc71d3a33fa1d6c5f925da13f20acc5f9294504262fc8e4a81c70eb469240778bf21b4c05584e903b2192441b882d0e721f340d794f50eaa05140a4840301c601dc3318105021201640ac8702a5eb0d9c16c52eb96de4b960ee8621024a1b7427e87fb25ab1cd43c6883125a9381e0168e06a5ab33f40a282e70c914b3608284eaa59742643d890c0a593042c53c5297821617fc17c52898da617e4324525b8dba494e0ee84fc8f7b1d9c3de9296a48f041417c5105861e08b287dc65b0a9943de27f869aa0af0fbc2014fd188ee0d4a792c04f10e53c1ea5594f30745) (ReplayFast.packedGroup 6 0x2c26191841f0826107435f86b70b1a2c240f595f707060dd488482831c3e037c05996712782136c9998b6b1572527a5b5c6db09b62dac96a8b6d17262de4a5e8ba8a5ab0744a4b92d52c921e5c68c946519592dae0ee95390fee1fe43e292bd25ca504c5a78b671ae62daaa09c4bf2c054ccea49933316322cac59c939d157d4cce37081dd26662df45dd866528ee51d2999ced52c1a324a884c41f082658bc16a967b0c1e030c11882612cda002c023801702261cbc77d85bb252232de88b8b75a09e0b9c8744b098646107c20996132c5e107435f858d0d8632dc10296b51c3e3a7cb4482bf25f24424ab486db26660b6495a801d08de59c424f8b0916ea2e2461e8cbb19aa333c0e8839309d202c4b1d4b75ad76564c3fd87f710621e4c5ba5333883e1074ab484132c5e0df497493332cca5a62999d33317123384b5c94aea6671b6c9998b8f2d8a504a999d3332c2a54baab4cccd2d4e59f40829529897e5aba884c6e32d8e0e8c74987a32d3259e43c2810505e132de1a98323083e104cb09841d0d961afc36486b70b1a1b0c13081ff262a087c18785af0afa0a1404680db01ba4f0c0e680f5079605340b0846f2d3a442436d95290f3220dc65b8b09ad322ac425f8b08996f2dd45c49569199d2dd6b5d95930fee1f1465b94db037204141738b74aa67594439755298ffe1e743e69529196e54ccb4c956917114426666967d22123362b66c5dd05ad5b2e23784789cb339640d296a4ad271b7436f8cdc96132b6c5848b0515ea2c2c1c99692ad43347c59a8bb72c1a3492288d6a10a215b26172907cad8f0aac0ed81d515555b162c48b8ead875ab49da4ee19dc24be2686d5cb1d4e1b7cb4c8d0d1a42187c6e156b581b60374b5a56c18aaa1f8ab56c3372d594a4e0179292ad7f0154b3656bd867a5852b5dc1e303ae077455856b98b123382b5bc6cb0d9249cab5ac1fd012e026c36586c90d860d4c12d805724aa0c84b59d2a327855a0e2be827c964f02d4b098e9f2d0a2c9c13282632d520824b59966c964f584c74f96850d961afc36486b70d860d4c593931504b65a0a593c261164e0824b59c2cb29a55ac6b3c8b88a757003410493aaad5f1b84b034e9f83663a7a02bc0b50266015ab56c3352d4f5a9c59a567b8a2a59ea00cc019002a002c10f925500ad5aaeb368260964f2c9c13156a98d961b0cb34927904c559f6b3e8b8cad4f2c441558ae2ad4b07449be8175024e4af466887a10dbe58e2594cb0f157a2ca436f84b3283d5a8e57982c116055a86ab0810f16455a7e2ff85f916495a767538ccd2d3259e436f81052ced2dd65ba92a5170d525e6468c89190e12d4a4b5699965e5a64586569b971e12a466d569985562b7ab4bcce117122c34b2d8cd4ad2b202c6db56938c3e5802b48c10528895a3e142837b04f95a3658681d117115a2e093951eabcf1b74af3568986a6096c190568784161532b42c20103fa0a12b41c5af0afa0a12b40d6392cff50740bf567d96c20aac5db5679acf22ec2b3dc5170b5d15866708b8f0ac2336ab3cc2ab16b959de0ea9639283a05d2a0fc1d5283e58e2b09c5232c2559b636586bf0d921adcb36567586e60e22b39cd1f1d4e338ab38c57b07bd572e66e95cb19c9333668f8cdf0556318a65bcc3b196e35cc666566f8d961b2403ec07d00f60732b36d315045d0c1e3108306a79f075c9e7566b877a4bf2b34c55b04c5599ea128d68accb2c4cb0a8ab0acc7043c55d56618af64ae2b2fc1dd067a56a2b1dc3cf024e58eab2ec1d12cb70414b1149938402080c4c9931712e559663699657897a4d5ab2ac3432aa9594e36b9606aca317ac325564f86865892b26c70b29cd592e25d9588ac9304140e886d30bf2587a734c4e31cd21ae2b23d2b50639588e33184b502a6588aad4c5f90dba56a291cc4a902a648e29bfc4c126fe366240fc81f0c9505de3fc81a5257a05dab22c1270c3e559e19e95e8a9c71b4cab3482fabea538c41756418da65902b21c10502162da2b20c1d1020e57462fb961ea95f17e408290c28f070494a5795d1143a288c67e85ff02161e2c3c184e0a97b188427494bca78b07449e255d1a95e0b0450e54af83a2049431081052bd20514535873105825742703c1dd2b261fec41886dd024a52bc70394a0ac7f10e46ee430783ae0c1a999d351034a4ccaaf3c1dd2b261fec41886bf0d8601bcaf394a2a667041c99952d5824a188496a563d91620cc44ae563b82a6513287bc6bf0d6e43dab1cc1d5074558de418864aac6b078427e563389723a72b18c12509c20b04ac58780ac5f148429385aeac5b076c36f882b0986370c3d0962b8d4a206498353f3820a4fcab00c4e91ad219a4b0053f383a24fcc1d15629898a589e0ed951f074606943d3874725bd589608381db098e20ac9f9c7a30f4e1cd43a393f2ac4705e43a4c749260d588609280c6ac3f04943108ed6a65f1b9419a932e87db05e40ba83ed28015876948864aac370c7418d81330455586636b8ef2ac1b1b5c082960cac2f049ca20560fac1e0c826e1c343292217e46e155e7884a579aadec4c72b79585636981d72c09584e29485aeac23054496f4ef383ba042c25c8ef2a69f4d3c9ab560f83760dcaacbc5892b2d1e3e08282c1028a1e3c67e560d8982581ab05c6030cca3632b04c1ff04060c6a993d3270c95))) (q (ReplayFast.packedGroup 6 0x56045b75659a5ca0784ac08b4eab97565c18395792b960e044fd81d706461b74b0283831429572e1a38323070202340ee92e52b02286aacbd579060e396c0ee95cb067a5964ac987fb0ff220c440c8e93070e565ab2cc33d0dba0234b6955cb860e396cabc95cb2db25962ae5c3071cb655e404696d92e11565e27994bd2b2e572ab2cc38727a7077436e970b15022a142fc96590b1212f49e987f90d4a5c3640c8682ae1756ccb5656d3aca25b5cb4ec1dd2b01594615a82a92d3a2d7aaafd6d3056a557a75ac2ab2ca228ac3d381052a3e1d1c75a570983ba1b74ac988030f525944b719581143d5c1e9518026ae0b2a0c55395d583c61b94aea5703897a4e1ab80ca832aaa28b2ae9c4f315062a9ca4d81e30dca574aabcc3072af2284cb3296ff07062ce2b7fc381157e5bf636b84fb2d330dd45805579860e1afcb4c957907024c4c2ce85a125725bec1c396f6a6931b2c36496bf269208bab7dc1dd0dae568425e8c41197a4d5c3fd87f70fb61f146b98cd902be127c2128cc92df3042c301845eaaf355e41c196f906462c9ab7cd5792df20d1c59356f9811a5be45dd8b710dae04947798ba0adf30414b7c5579ad32077404696ef020a55e2b7cc4bf02ef077427b81772b115bbe5c682a916c15a66183969907022a0cad08387154d5a660ee808d060e28b4b4c83832ddd5a66082808d060e5b6454186e52d31496692c9356adef31ac1548ce6adeb0ab45558ad909f62b92b79c611211d5bc61568c26addf51ec55356ed867a396ab75c2b50552314cb168c68ac7711c4b1d56e99b7a48eab73c18d03e15b9625f93d8adc758e4b70c2ab1431580e2389602adbf0e1c54286112da216248f156dd81f61112b6dc4cd0d355b66b6c8a83067a2812b6cc335066e284ab69d6d318ed5b5e5c596d5855a2d4aa5ecce5055a310a3dec2890f79298e52e94bd14c55b4e1568c1eada317e42ff8a90ad9f077c97c56c794f2590450f56c591620aa44524a5b873a0c8c1ba83830752296ab5cc6df0db62a02b5ac891055621faaafc2a9184952f61558a48a583188494481510cca0b04960882c94b74a3c07182ad16c2309caaf8c348f0752f436d87831436297c5338a5b03a2131c32396109d6f07440828eb6ad670aac50f8a790a1a2a140e884c70c8e05fa68fcc63055a347ab56ca5905562a929f9c5f927e55aa63a3817cad4f162462156a1949a295450c86e32d3b0414b4cd51f034a59dab49ca65145a557c5395689ac76580eb448a50abef57dcb01563bad260ab41548cd0abef57dc15a963aad2730ec15a8c58ac07580c54e568994f60aac54a567d961a59e61548adeace7318c1548cdeaccb2c441548ae2abef33741548c60a62757dc9898ce30552319a989d23d262557deafb8aa29c631b7471881e109fa1fec4188e392c632bbc1568ad69c631b744fd8e3114014a3e59a8ae3055a284a034d28f00d1396eb188e5b140a0aac4ff5651950258e4515563b855a30f2b18cb0f14220aa4570561395be2cbc1568a0eac07294c1558a7eabef48f454155c18022007c0504b098d865a5418e8b09265155a695981b3063d550e1ba82d2aa13002ca8455419b7a0b62a5ecaa314562a94b248a62a95f347c69284c1176d526e54f8aa7098228b2a4bc5db25d1345654c8d15055a3172a49c6bf0d865702a09d63d065e229a643cb6d191a597464353f78da633829f9c1050cca58c2951c6cb0d9203cc95151b1a172443417191b0a667477c80683f523854bae37183a2810f021cb4147ef8fde4baa97cc6df07454baea3b8d228fdf51dc3f74e61824a0c02686c6130d352dae1558c509653162491a4b09804a0b62183cb09083e1b2c36486b70d86104c20e9613060e3a24132934304120a0c70f8e9f2d8659cc594815d070e1ed4a698d0d2d5203ec2374b2996d65a4cb394307883e104c20e8b090d7e1adc1918b29070207acafb83832d420c1c13082831c3e037c0599671278239846448b2f176259246904e61ad42398459b8ab92b91398697581dd2b261fe495e9412860f107436586c904225afcb3680b501be0734046814d060e3224597954317610c1e36e8e6115de2af4a4d83069cc31b74975954103ba58146484b298646107c2099613083a2c2436196732d262ca4b5a8e9f2d122dac1bd8387256a11bc6864b6b96d62c3c5c58cdd097e38ae082960696d73a9cb3c969927e6131467f4b298646107420f8b090826584cb3983530d961afc36486b70d8609840ff9315061e087c2d7857d050a023404e80db01ba4f0c0e683cb01ea05342378b292d3a398466e4b2785060992584c41f0d961adc3618413083a2c24744966904ca098c5b5809d02ba3a7c05a8b2724f2333695a96ca96f3013c43991c496d7104c20f8b092cd24aec131934304ca1adc7449613083a1afc2c686c326664944b568b791c3e3a7c18e92f916d60cf4b4c8adb160a5aeca9c8e2b0fee2c4c3e2837d1ae64ad424f8b0a96d733345b58c41197a5aeca9c93f701621fdc3e2840307de51961f4909a96f3036c06e8b78a667104c20f8b092cd24aec96ac2650506401a884c10517112de604b82090d961b24361880b24aa5acc93c4b6bad4e0414b3e4b09883e104cb17841d0d7e1b0c58481e5070202740ae8e1f1d3e02cc59396712d060a14b4483871dc24ad40cd849f09a9) (q (ReplayFast.packedGroup 6 0xb040a880c70e221aa4788878a81c74a3c07196f1191d038e0ec839d0f1e0ab45db80e3195e349408281ef05824fcea5794448f1f04941948c3516c231ac160810529a2031c3cb86ad2b691e0e2c693bf0f1e1e0c5088a0113f6280c50a86db0722188416086651d6b53443cb87950f1a20240d68cfc9b871624a734a65954229bc51493f314a51e0e3c793bf0f051e3e9478a65145a29cc55381d1020a0b04afe8a8e8e630c1c9898e5b14c61e3c6e1837d03b204941988eb52dae04140a287310f121c44160953a9b871e3c1838e5b2626298caaf8eb529791e3e1838e5b14c64c4c6e1837d191204941988eb5143e1e3c5344dc394c65ae46e19596ab5b162415595ad099228626e1c6210662370cb63564dac9a4faaaafc6d30c420cc46e196492dad3ad61988f0704225b7a531d55f14c538c657282a91625317626793a4833b38c4621416b82d6106c0ce416b98ba0e040b583071d6a59e65869679141d3ad662e8387033a317404f8099060e05ac1c096eb1d6a59442d097092de649541418183031a098410f96a0ae1329fc55096d92c5a2a2ab79c9990552251ab75c88f12960aa44ce56df86a6098a75acc5d07020a0c75a53f78dbe4fdab49c0ab0152311ab37cc750552308ab28d673153d317662e8b27068e0c1ca8496aaaa6719945374c5d833a05ac62e96df18ba05ac0ce965108362e2408296932ce60cf42d08cbb015613a418382831d6a266c4cb8c3d03e207646de923b2a1202342c6826504c25a9410882072cde5a84050814d00520df40ba8c990e861cfc3a280c710621dc43e287270242049c09182912792034413480092a661efca805697a17642a41f3909698bb0674b49816b0552317420d8ade98bb5a4c15481df033a16742d092b902d6023435f841b2ce62d7436f8337020a5a04b3b84a10966053424e8c5cad030414b405651833a05acb2896972dbf106c5865697aca205ac0ce969708362e22b4bd65102d60674b4b841b2d671324670569782d606742d096932d6659440ec859d2572023435f841b02ff3384082969702fe1d1c42493c1260e05a43328c98aca305ac0ce9693011a077c154841b15be2d74b288c64ada712acb0056b3883659cab49c307033a5b640b5808d2d26106c53f8a0f1452181c97c87a30f4e1cd43a38eb6ad4b09941878260ad431b2c364966f2bad5a4e183819d02d6106c54f567f8992287ab2cc1271cb95946a488105099259fab1fd62f2cf6184aae3c5f90da6077c19b882b1b66528a52dd5c7251106760ce8387060e06741c08e5b14b605acafb963f03b24c4cb5686d3261759449858cc6aca30cf4b75563f860e06741c08e5b2626296c0ec816b2bee587636d961cac0b13fc91a4a5b833a0c1c0b583812bee565c52d82830132103cb028264906b17e43258835104216242df4a5b860e0e04b6c93132d72396c1a98a630c42370cb6f8a80833b06741c18a5aa6fb0ab46284eb586a6099252dc3071cb605ac52d819d1d6a0cf4afb808d26fa58ecb6b810506fa326c0a884712d4958ee19e86df2ca14df6183816b14b6067472d8eb5067a57dc04682b5055a5b5c1be8c2b02a24df4093963aac3b3b3c985d6452c753ad6183816b0d6e296c0ce8dbd2476396c64496d92d7257dc04682310d7e5a8475a8a81143e0414141837d261629a427f81510d3605d49be85eb0e86048c39a88312c3a051a72ccecf2cb2331a644c1db03a2287a0cece59033a3222960caab15ca2b649608ad699130c1c0b596932c2520b64169288833b05ac1838a5b067a0c1c0b58a5b2c7e36f491d95091cb20674b598bb11a4204142fc964919120d1cb79419daa1202340ce96b3a6b60d1cb55c2832d5506761568b5d033a319272cc30702d6296cb1f95f7011a396cb5996ad0da60cf4b2896d7020a13242388e58ad670cf415a94bd2dae0676082819cad5b52f41548c68acb30aa4629563fac7e0c1c0b58a5b2cb25a4e141935b068e5c22a3cc1d128f159660469613153a28a45508105067a0676264819cabcf579c53c563f860e05ac52d808d2db2396cb5c96a11d6a5acc5404eb58c0e3ad2af3ca8d0556293a52dd313251e0234af38d1f26b60d1c52d55e7953e4d6c191834706ea5a4a0b5cb27050605ac1a38381060e5c22ac0c1e12b2505ae0b58b26aaf30cdcae54e97894e2e1a0b5c28302d538c665f8d7319b505aeb2c816a8ac30aa474b8aaa82d70a0cabc8e310b42560419184f3060e07c436586c904c207fc1a98207043e0c3cb3780c1039a5ab42ce85a12572004c007814d011a078436e84fd0ff24af43fd87db0b3e1afc2b0837d1d4e05acb6985332e162ac4af3963f17095c2e0f09512ada715342f586990a1a125c0ba8425170612dc22f456183c213ccb69838902d2158425e95a8ada7078436e84fd10061ea4b6756ad89e60c1c0f8826106a60c3cb3780a0ab032c9c14195812cb30d4c04c8e310b420c1cb02c261043e03040c18261061e1b2c364818d03995606183957906460234b5d8e93143e560450255cb83c23a4aacbd6ad150938c67188b26ab2b1b7427195931bce52543fb81050356069450e9595145d38c6acb95cb06460d1cb2c9579060e07841c086dd1c625b4c55e960507062cdab84d5092d555b4e1c082ad0b762aac58e838315c959661c0957903c202349729659055a) (ReplayFast.packedGroup 6 0xcac40c92b3155a0dd40d881b3155e0c7433292b50d0e127c55c45fd8bf21b5cb1a87fb106206e49448ab70c422ab41a38ddd0f164a0a27dc6d70d6e1afc2c686c328e21fdc3e285f909f64fc42fe80ab08060f34b0a832306564acc1ba81b103662bec573831d256a127a2fec37515ed15de3bc86b701c616842d886bf0b1a1b0c59c8ae516361b741c980a92c6a53742bb87f7079a0c8c1958793256617f457945778dba233446786b704621afc2c686c32c6a53743fb83cd0f2615dc5798347256617f61ba81b103662c0c18e82bf256a4a9424f8b2c8aef1b74b1a87f70f8a10143fd883129ba138c3108e390eaa19242aa85770be217f4a194779860e27ec5098a150dba13ec1ba8a02839705fc0e5877915361b740ee86b701c616840b586bf0b1a1b0cac987fb0fee1e1441887712d7a0cf42fc92e529462d54a6e83cd16ce0d1c9598375036206ccad4831d0942129c95a849d1bba2e925b3c33d2b462da25aac5f9294616343618b5516ce2e44054834729524a0c10882bf05220bcc133820505092a6e3bc86dd0396077435b817f01c6168435f858d0d86564c54d87f7172e1e4ca6e833d079a2dcc1a392b306ea06c40d98b7f063a0afc95a92a5093e2eba54dc7790dba072c19e956e8f170dd495a47798396077435b817f01c6168435f858d0d861de436b9585172a13f4a6e878b0fee0f3419183290f264acc5b88375036206cc5be831d057e4ad4952849f17591e2e2d086b72b0a2e5436b86bf0b1a53741e683cf175a1e2c0928b71068e4f040d892b28f1758645d0477997760dd465981dd01265b920e5c17f073a038c2d085b1060e08c415e87790dfa072c3c596bd1432288405885f9067a1b740ee858d0d86564c97287fb0fee286c41887c5068e528c32584052a020dd4aca478b945e041419e86dd03ba1b0c97294d714ce047c0938347063a2a5c1ba8731a56a37720e5c1dd0d6e05fc18386c3145a2a9ca4d81052ca60c8c9df92b306ea06cca1a878a82ff0c1c39881cb2cfa0c1c07185a10d7e1cc40e5967327ee171c54d85f903b20cf45c481051dba333c0f886cb0d925924b3781372d66024c0bf9671011202140e64a9b85522d74b278c50944f163420183cd2925072e35f830701c61684398858d03961b7454d8e31144e2c1455880ab0bf213eca3893f115ea1fdc58587c502d2100c5adc3cd2781085e0288216944f0cdc15496cf144e2aaa54dc3070e62072cabc8a9b0bf20474308850d09be12f485e4a9b971e560c66541cbad765994b7796f7039651ea398c73114fe2a7c5078aa11452593c5454731adb25aec3988a0513f628544158a278f4e1ffca3847318e62287c542961515051cc6aac95d28b8f33840d4c2a918c9038e071838703520c1c07183811cb64c4c2e387312d5a1b4c0ec930a906b049c92694a28e630e040ec961d2625171e18380e30702396c0d493132bee171cb5696c32b65171e0ec8381056a52f4ac987fb0ff220c440c833d2bf63b3a0d4c0e3070e0c1c07183812db24c4cb5c8e5b2b2e17e42e395f706f606a45408a71292219943d088190d0e130c54641a9a626565c2fc96b90b1a06a433287310d0a16ec41a47318bf25ae442288312946580a2e3c38127a6396a071c3070d7e1adc36180e30e620d1c959935b06ea0e0c0e781b103660c7415f92b5144e171c94796130dba5bd455e8aff09f62cda2e3ca9b0b8e2d6c1568bb916f62ec42fc866528b61284253849b17552d6e5ae8b63067a56a425084a709362d6a2e3c5c7176d2a6e54d8b6f020a561c6548d21288a588c250849b1a292dbe156833d020a2dbc6328c310bf25524a684b6f867a1b6cab74a9b9a3e041454d8caf27e6349254dc2ad0dc230d427d8c6a944f289c94789fb14062854b0985f90cca1304a2d4a27944e1e2c54d8aa52d7a2a72513ca2d145e28a419e95a90942129c24d8a2695371e2c36d833d020a2dbc250849b15362a84b118a98953758342548a9a991f29d4b5e8a6e96df581c550944514dd1e2e5398aa729365a42398c16b060e4c4c72d87310f16323c08e8cc72dae3ad40828b6e9d6b560cafb4c8f8f160c1c72d93130e620cf436f82a916be40d4065963a8f170c1c72d873102d60ad4b6b81050f1604747678b6f8126131427f8fc08f17041498986db067a57dc6f380cb2d391e0e26393988e630c1c72d93132d725b643988a81145658a45464731860e1e0cb6c8e5b19124c4c1188731020a0df40d4815116de29e43c58743098a4b7a3c5c5ff0e6a1e144188145028e1e2c94b4b6f860e08c43988e5b2db24c4cb5c96e305561e8c3c28831149e17fc94b951f206a1e2eafc864a8f070c1c72d93132b2e5b643c18a811456593c54647838bf23224b5c8731020a56b4b3f864702f206940a28ed72c561cca398d6e1143d06a69228a6881c705ac183858d0e620dd41c1878301c606a4b1883910c420cac3c58abd15fe2cdc16086650da63ad23c5c32b055a4b020d4c1a90f162dbc64885f9023a1844af58c828f1707641568b4f183a30a419e81511842131c32392de835316341c883310c42323c7888bb916f61b4c16086650e221e2c3c68795100a06a41b04f1186621e3c658964119491e3e082812506621e3a647c1250c420cc40ec86db055a323caf48b56991f0ab41989649024a0cc461b81050f1f))))) (q (q (q (ReplayFast.packedGroup 6 0x11448eb4bada38e114c8df407980a207dc03c92fc97572eac7a28f49089e3d425d5cbab08b611447d24bab9f32114c7c84ba588a2442a5c8cba11eea2e447aa4ba197424d748624ba184a208dc8914b979eea093c7aa4b93972646425cad06720d60f948314b9388a6116c8ba4b9184a208e47b14b7fa1f24114229910096fb12fc5bdc1d727ad2dce1538ada96df33741538c3c96db30441558bc696cf080cb834b55809e01347ee4b2d8bce5b7257dc0391e8923364668afa962f519ca004b03820e3b7257ec10703a20cc4b0f4afbad765a3255dc0f508812ae6858844f212d2ade37183a69567504c1a1963c95371b8c2e14a99a5a241a2544d3750b812a1e9c992a694cb1b849bd4a27a4fa13da477c1e311db1b949c548cf904e4e42466d6bb03b6075455d4843816e05723cac0f10bd11e2e3e187f88f0351dc9918d0882c7058c9e0477f8bf217fc66582a918ad1de63ca96388e8b024c9ec45c78f0a13822bbcf8d019640422b0c78b10550eb636e83ac83971e7c3c981cb2b1513ee36e8e2f03710fb62bd840707b50c1e0a8817e810f1b2c364857d04fa021c04181cc857b33f40e5c1a506c10676b5682b5297905fe0f082bc81c717dc25c945a81a34054a4f884307ee0fcc8fa405f81c6106c02f838701a105de6b9816ba8ce13da068c05f07020c1c0bb80d102d638c4b3287790cca1b4c0bf8b0d03c250a20bfc6d3066e0aa40ef92f92e062b7a0b5ca152db228145078a130da612f40f1938725f1034602f816b02fe03441c0819d0b8e17e49fb83072dd6038c0bb96850b4216340e58c99187a265c4cd8cbb071e199403b8ccf07da1f1c40c86870873130c66243ed8b420e0465d86bf280235cc1e68cd502be127c21c86112d0e4ca20e5c5f92d260aa4a488c31188e1e9c3d086650f9a206498385770d0906760bf80d1067a017c0bf80d103960764ac987f70f8a1fec3ed838101c61684ad986dd0d7e16340ce8cbf02be53741e6849f093a10942508ccb0bfe566a0e5c3432b9503460ec805f0702038c2d083070d7e1634b2881cb09f6515c06886d7097a0f34a34935682ff017c1c083072db205fc1f68a852b6629fa1f6d6d91d4e5c220bfd7052ca105de1bd805e81a35944b7d81ca80bf05fc1c1817f01c60c1c20d805f01a259943c081d306fa1de40a88177161a1b7415ec0932a2505de19b82a90dbe158456f40d1adb2283c4fd95551409017e0718307083607c40b596850b42167c2ce858d0d860af447693ab02ee0cf402f88cd01a22e245c086dd25ca53745b283cd079e2e1c1f6853308f210e4a4943ed8d961afc364851904160a1404396830106127c00e81cd026e4c3a068c2a92ab22d7202fc33d03b2163408283ed2b0e3264b498c3d132e266c65d81510f1e13a404980c72cde05d4090812702461cfc3a28ccf0f8a1c9c202940101a20f4c02f8ddd0012497c3df95011f850fb6082833d05521b7caac8c3102f70544049967682ef0764b2896ef28ae138c0828093097e05dc1919251066a32740a8885502f61a74a1b873e82ef12fc049810502ed0af6071841b0b4216c418382312db2322446788ed057a28a4aac8a1e857b04141f68a7f057a1b74a6b8de70efe12fc0bb8123005652aa1f6c1050dbe58e4aac87a714a62a1c53787470f9a05441f648ed86fa05fa467d7012ca1233647082a911b11e56264927a8f1736cc944478195620aa4555477995ea0aa456c45fd858206bc3cc94d08aef0fac201417f82fe106c07144fb951231241548cbc83975bdc553417f81c61684183817f039613ec5988a0f15762c5c56f969303a613a41c9837516662aec35f86b70b1a1b0c57e81510cca15dc5768347256650dc0d881b3107e0c7498392b50942126c55c45778cca1b4c31082c110121e54a6844fb81c605fc0e585770b425a4c2fe87790d6e163436184fb17262d7447788ed07261e045b6834725660dd40d9831d256a01dc2378ba680ef0cf430f812700ed1e0619e85a1172623b4477858d28d513ee071817f039615dc2d096930bfa1de419e80e302fe072c2bb85fd0b425a4c3bc86d303b21adc36181050bf23b7427d834725660dd40d9831d057e4ad417a87810f2653446ee8ca689f7038c0bf81cb0aee17f42d096930ef21b4c0ec84fb020a17e476e859f0b3a59246438c850f16289c3e487c70e6a4af475b80cb028d1e2e4b3896908721844b43853289f71b4c0ec86b70d7e04142fc8edd2c4633ac676964918fa0d1c959928306ea06c415f92b509f632823bcc1d917661de408286bf0d6e1b0c19183292566322c1ba81b1036632ac18e82bf256a511425084b50936345a3bcc5a119e213a435b810503b21b0c3bc834725660dd40d98cab063a054433280c7057e4ad41b08127288a1e6468784b50f9a289c68b47798b4233c42748105191604940638375195517f62d08d23176a33cc19e84e90bfa041419e8c8d024a031c1ba8cac8bfb33cc2748bb50d6e0414361834725660dd40d98cad063a031c95a81271bba34422bbc1cb02fe0c1c54f8aa114521b4c19e81050bf20744b118edd15322a4c2bb8a6106ea29922bbc1d1020a1adc35f834725664a0c1ba81b1057e4ad464784fba88a128424d41cb82fe038c0e587790aee5bfc36b86b70b421afc2c686c309f62acc2fc963529ba17f43fc83cd0646) (ReplayFast.packedGroup 6 0xdd457c841b28da2c7a722c5151c7f148430a4a8995124d52710d449057a2baa706c2af06824a9a6ebc2ad0b2a36ae370951926152eb68468451238908de5d682369b4b2cb46ee4d8f83b64cd26afc20521c24f4a6a3c5410a76151491b4bb78a762eda612c34122051db659a833f19c50a8610082a08df70cdc2fc82f48b9f18bc18e45cda652172217ec4ff01a101462e685471ce2395417e80511d860e5c36586bb07320e6c75e85c90b7630cc1608c248b9b395416485cd047a351a2e6c2fd1c7e3b0c72a80511a521db438b808d0592351c73b804d1c410bf61408d8f07360e5c6958eaf07de3b0a028c2c9051238fa024c1db03be283a01ac5cf1d76357c70682fd007636ac024853b07620f043d68051006a3c5c2e68da51dde54b47228d1b1e29014675d84ed09e2014403683dd1cc5173e6af8e0d05fa3aec6eb84511dfe3c5a028cebb1abe383417e803b0b9e0ec40fb86fb00a23b6aa53c32914c53bfea538efe994f07dc6534e81819643e26afcebb1abe13b427892c51cc73bbc6d2c3e71e29357e6d28d5e9baf116c22795371bad36966d28e630492032c76d94ad1b55173e07380e51d0117362e785cd1d033a04a918efeaa931b6419b882b0f4656e43d051afa35e41fc2279078a35f116c22891aeaa7714f4128805d27fa37c2416cad1020a2d2215ec32b0582188433282bd10591e2637a85c8857b1e243c982bc8b8f0b04a68810f0b8e1e5aa8fd30b25524dd2a8ec1b32565544e08581dd0289543e1cd85ab0d9d4e060eb9380a88f511c34354f38d261842a76c6930cae1842a6bc105173952f61978845106257d2a5cc389295f137ca6a54ab9e0a114476254a9866a5a02a1dc4c728761e0a9f1d3e30745526ea0e83a2a92719bc24f53c782d24f1a339c6730cee14caa3dc03126cf15149b354778022008c08a4f1d801a3c72a35c7e31cad001e0038094a8d303bc08c5367889e0f049b384e509ce17342174e3789d2139c71b5457a6ce513627284e701ce10c2a25c6fd2a0150de02783c69b0b15246c254358ebe0172885c0b12215323e0fc8c8ea86718243058482a8530e6431786ce9d8307640318ec09d2b022c74a54138c5a197a91fd23f045d438687082ef05ca41d2870d04505ce43829fcd3ff05a94fde9fb89cd0bfe27e29fbc6030bf2272a9f9d0bb21360f9485653f180c63bea9ecc5e30bbe1b3a9ebd26d1cdd02ee05d926ea7a7427417191aa8573512c15c470b8da619949f5870b0d0d4f262ec85d70d9d4ece2a58614a7570c9416087ab29120d7a9ccc6d70972180c332945909e94db6058936ca727166c109883aa517041c0a2928b08c94e3e31586290a654e2e37281e129ad4d7619f935ca70f164c2e1537983be4de29bdc1ed0dee4aca9bcd38f01ad4dd615a8ab6a6bb018c15794a526f24a9a99ac1270c3e1b7c1d387a30e6a1f8441886c52982114c32453238de23a22986d379156d4c2e3709634a5fb1b9c34d52e58db658d43fd87fd1062208432292df8d561712968c343254d4a967d882e71f952f269528bc914860aa45fa4e599cb2579a960c5930741343628b85271a194a3eae6928ea54b4a9415a82ab14614a965e082ad146d48b62248455245934363368d0ca51f301c3018c1aa4fb2fdc52282b5182d0a860ff82a0a4f7077c656524d83be0e92885c59b2802442c14751f5a71e035276bced724113b3e7679177232e116c83551d788ae45d28dfd177231a114483551898db2543ca48512d8afe0f6a891c6bf0d661722889d16322d20fc48b64a8783c62a1a885c7cd0ee900d601a8daa87431b8c9d983a0a1f3013c2dd853704ae53ca86ac6e103ae5472865c3cf0b261b542c484b10cc616fc412879d0f9a1224863c1a7080542c659d8b4905562d025c3c6e10dae33925b7c4bb09462e1a5b6cb6f16d9421e8bc8ff707d24622189c0f30625345615693f88fbf128c3ef457d8afa3452643c549190d412636e93f699130764644471186621c4281ac59b2791405e3379598a02b18e4a544e018af6380221ec13108793f76274944c9f4b0ee4a764f89867e0d045914f658b5a0ee47b296709eeb27544ef842713913dae2bd83da9ecb007c97d4f63998a2e0c2548cc29ebf4de41cf4f53896612fc67d4f1188a6405a76bd22d08a243025c9cb93174b2e948284b93889e116c8244a9997262a648c84ecf9d9e41c422a90629d9f116422b917c9d6f0a8c1588c529d6b1b6c76e4e31879e38be21390a69c4f02dc06f4e17997a50046204de78ab608a25b7cb6f05460ac46304c8f8af24cd44144a278dc2289a5c8cc8f172136ce5678ea715912db65b68bf29a3f2b4456482ab1585209e4138ab69a2f377423c4d158ab6389a688cf6d22d6091488e42439e6e090c7954d0f9a1e3eb41218f6a9a1f0964120914099e333c4a5c4cfd83ae041cb254cf19eee094486d4caf83ba5622656d391104f209c54d4cab88aa11247d24ca780a24bf2647d5a52b624c32646cbc317da0aac6024bb78a8a445211bd081211e113c8434235846e08d47af8f5304863d6211acbb7049e08d47b44bb7976e3e2211bc23704b2090412690ca846f08dc863824521e108de12882372259321e2a0853b2225321629e85430a92481a63ec55b0455311e8ce845b20dd2ee61f390d4976f08e47b24bb3848a385a5d6cbad08b6)) (q (ReplayFast.packedGroup 6 0x43f27bec6090c1614ca78bc325161d309e1948c269e2b49f478a82b305622a0a78acaa3055e338a777ca8d1dde301277fd45124e13bbe1578cc69db70acc15a8bec9d872f2c1568a4498ef2bbc19a8c769d7b3f7c1448fe89d77529c72d4eb79d6e30e41538cc69d5f3abc15282a314f13abe61c82af149d3a060b184da9cef39dc864823f21f939de125823322692c062938b00906720cc73b82a505462a0273bca55055e30fa738c0b901660f7a735c5a300bd2c1e0958b069cc702dc14f4e558c7255ea702d16105c641c26afcd5f22012cae2458b2c964b09ec33c8372960309dc42b474f809e15541db802b0a6e07e403885750a261d3c3dc87070856540257cc3f522ba469c1fa91a511923df23bdc76b0ef60aea464c02b1d01231e2bf848d07c11fb674a936f07b91f2e042840907b91e6637e8e128d93176c245844482df086414f40cf82de033a345c5f90d151a2639892828c47145c29386148b730944a5644ef89de291c15a8bf889df0ac41598a8487970a24694435d85120852180c48b263503661e58b35060213bc180838301b202dc14f830107962cd42dc8ad304322bc4937826716221b8c9dc83871602494455f82c12c720544a44835c89df284c15a84ee8b730ac4277c38316211226277940487974fd4180c3cb1622122450982af15a60ad459a83010b722ce459886d70d124d5c40187a90c46086457c468989722c8a311c0d90536099c1398b010cca39549d58af128621722244cb3906022cc425e83cb162216e436b93571d3a1fdc3fc87931032036405b926f04ce4ee4580866506be0b8434343cb86020f2c24487f70f2603643118a13016e49bc1338b3927d65a62311cb3906022cc436b81e106ea2c0433286230fee1fe43c992bd10320e0455f84c102a253440bc82e70d0d188e18083cb96620f2c244c381157d0f2ea388b3886030c0459c841b16490c061808a1316720f2c20d8b3487971b5415a82b316222b4c1ba838128922c0455f8af1058253443c9883f29ce131c591430181b202dc93781ed0502389a06cc39b1196231c35b86c90b5a168c58c8b3506022cc42448b1103de188c05b8e8906ea0e0c1c08b0116722afc33286d501b216249ce8689165620fc3c993eb29a2099c1608e2d15e20c3c11183cb039a4f0c70f4725823a3b3a311c48916220e042d68b19142602ac2d18b3509122c442c68abf03a6188c99080d50e4a4af43cc8b3906f22c043128b228f331b54735462383a6122458885a3166a0acc1ba838315a62c0459c944915e20b04a6887990e8e2c8c26396108913168c59a85ad1632163437187cb14260ad40ef80ab0912493431187a70f9a415a3e5c301083a2cc2312c4c52c21188e15a8cac8603189459c862309e6398cb7f8b1083430f3c33481571ad20c043f681a10f96100a312c625157e188c27983851cc62c42312c1d70c46168c59a86e1097e4d5c40187a907064e44588462389e6188c59c8e711ced188e2d18b351d5e2afc3118a13056a5bf458846239d5e2afc3118ad31c0a51b458046238b462cd42d68b191d5e2afc75d8e2d28e2200c3d487f910324af43fb81d70dc213a42c6828711920864578862316020dd457c8b108c471e4c260866502a24faca7a94e7252a3664311862524fd3aee13382730f362c02757c5a3166a1b84279838106f62c4458085b9056239c4332935715a63a743fb87f910060c8c3c988190f524bcc57c82e1285e099c1af4e778b462cd45988e77157e0e1458882b51086284a73bc5a3166a1b840eb93570fee200c3c987a90b462cd4361838316220ac4975925115a60c8c10c942f0636099c13982bf160205441ae4e639662168c59a858d0b724cb46568b310b462cd42c48e63167139c65988e71097a2ce2738cb311cc70e1c59184bb157d39561918e9d097a4fd459c4e218dd21722702c37516220ac41578b3526e6284a592c58916692be61ce9251105522de09b863925060c8410c835681b32ce42648abe81a7034c0d080d88fb31b6c3d187a51062208496f864c8e830e44092874088c34d5c23087d90ff122d636c8153096a3812244c0ab29e10d8625283cf06034d5ca12848884d70f9c934419f8692352a095c12b033e2c7a134c6a506c1067e1c08ab507060dd4592946d15f104ae0868477164504361c08ab507060dd45928af90bf2054433286d307022ad40868a0903a6398c0499446821b0e0455a81eb021a2c8c1c18b251cc604ac9bd8d45163e2c842fc8cf8825704ac1c18b25021a2c8c1a38aeb057a39c2095c12b083e2c82095cacb02562b740868b230aca0a9c1348b1f033e4d6a134c12b15ba16541c18b251cc60e0486a8ab4833f0c8c565810d164615941c18b251cc65a7c1ba8af90cca4c1cb1b8844825704345918383164a398c72a826703d602dc9c4926f06ea17e459086b715f24acc3328e2106464c1c56588450aca58da094c2e721b9043673b94c715961bc472a826703d60e0455a88b7116a398c1ba92b725662be4575832302a2199416083610f2e1e4c3c6883f1b862c849c48add04d2084c135830306021a7c3118625033e04ac09492950ea2511408680089b871b546e14e559caa39de1c18b249cab39545908e771cc61b541ba8dc315f139de1c08ab5107e1e4c9f58e7186ea2be2731c38109922ad272ac381156a) (q (ReplayFast.packedGroup 6 0x54433286d32af63b744df410d9abe1cf4296851b0a520ebc29183b907762344459810d0c82131c08791af174a0f0c38590b7215e17542a48c8e9c5f23744c8c8f9057a236a4b1c281271922c619c833d124d05e61c1816b11c223f44c4802500260ee41dd8179125626541e7898d08e222c408a8991020e38ba495c4cd134905e64ce816b11c212fc0a4837d12ea075c20f89a125ae1fe495e9611131905ae421814982d605e40a4838105f6006c291892b045a258c46a492bab9a4c9447a892b06460d3447b889d0c421b6c0ec81252bd2239a495d32511ea4d6c47886e112564d6c478889d024a0ca477988e6a64b168c20d838111e222742d494e911ed4c1e11689638a36004c1078b9092570e0c47c404b83b2018c02549038db6240a0a4c17902d60524acc490d8e4e1ff49ab49038156164c159856526d505260a48381113917f6188822c829357342fe8149120623a44958349121924ae28d8013041e00941c2811311aa018c19c8f431eb20bbc34c8f8c91d30e1447b41498bfa57340ec84a1077624346ee9449070a23a446a833d024e018c0a487350ff613e4478841b11ea052c473490d870a236a481d44911b625bc384c1e7298917f61ba85fd070223722fec52d004a0dd416c85fd2a321c241c088f68e1317f41dd8ddd0e120e0447c4709867a128433286d30bf24c1c42288310702528c47445fd8702236a0bcc16b2b32573425088fd0a5a009400983bb02da074caf383750bfa4ec416c81131256240c4af895909d202ac082838f02a219940bc873f0e8e1c24424811f024e4c1c4b1896f0c5a11ba481c52d004a0b640e988fd0a360eec6ee94492a32183c9f88063264a24344818917067a13a4055838f02a20414b0b53f18a36004c107816d004a044c29682d91df524ae296851b002625c4a2495191256083c30793f0a76317f4ae6812503a6128408283292762024c0be474d824a0e443a6947c8bfb573447e85fd015622ca2fec3752b9a12842fe88a7289222a40a888d10cca074c0b6852d004a146c00982d90226083ca8c88cb0c1e1b4c2fc8efb288e032c70290dc8bfb23f4afd83750bfa054445455fb89d222ca2fec3750722074c46888a90bfa14b428d85290a460eec08f812d0c8211bc31682bd119557e6361829aabd722fc9e388a8abcf0e0c0b555d392d237744e955cdab9a223c20d889307020dd41c1886710f6226c0a895d30daa2214abd81d110c557361c088672b9a0dd4a36887aabaf0544a3e487790ee377444455d38cca57361c1889aab3305ac1c09598ab7b56f44f586e113e556f636d86dd13cd56e615e8968ab5b0af445354db867a536aa59c1e7296556660108013014254daa07c52d0a3618527d5c9591152260cb2489849d83236c6ee88e89d531b6c2b28ec0934b0ee41dd8ea8909719949d443ffa06e3eac065919682d705ac4ce841b109505ae44088fd131214b428d83b907760784a0784a12b3226549e3897502d656b44d486d70cca4d5c3fc88192b720ffcade89a5131a18342fb868307ce47b2ae5c093270556f6ad8884aab73503c250888111fa26240f095ad13521b5c9ab87f707760ee4acc8995278e25d442584e929ea25744d295b18dde4d1a4aec3bb0c42187c4ae8ddd132156b69fa884a82d7503c250888103c223f44c480ab2b5a1a840b58402ab5b2204a0784a103c256c4acc899510964d5c3fc92bd07760ee49e3897509424e0cad655b1910256644ca884b07720eec04995ad91c23934acdc6b3268d566647e8989281e128444081e1109602acacd93572b321fdaad1c37f11c1566e3689346ab3323f44c483cf0f8a1f9c2018d690d4e25d4411837b11c1503e44081e1109600840099537014255bc4ca9347094a23f44c486d126ae0dec3fb940f12e95656ab78994aaf7043c30195bc909723f421188811312008400983b9077656544258fa511c20284abd89950cde133424b557b9102024c1dc83cf096613fc8124fa5ab26134c2388fa4909726244d089a90daa1624acc88810042004c1dc83bb11c202842648093109640a44ba83cf2af556664d0858913120ee4ac98995079e12c427f921aab2b07644585593899e55baac5c4771349562639480d2ab0f078406b87270ffa4c2a68ec0931a3923f62d688fcab0725d4331957ba78e265247ec3b9017e1032436c86d055e0a8c438486d90da0aa447e556f82be514aaafc4c30956278aa9bc3b901a1493e05f924eaa5b25846ee89beaa4754ac95a80f724e954661a4862f063a06cc95b54ad8dce43dc2e454a78a2a14842e645e38bc610fa7e9c589144d388e7118fd2a20344048e382e92139522615a8bf2a88b07ac95b54258dba05faa02d3d908894bce9798c10a7a70c7c35a8e88a757075c25493309737129425f84b717353bd61fa83e91de94ea626081d7275116062c0836d04f94d5625e84b71811357e8708d5ea643248447d82ab120d4c6e19a832917a14bce52082ad178d4b7e483886b055223ea03ec07d2bad4a9e56182ad13f935e62a48d78990f321c15982b114094a562ed8614a4fb3a745205269954a0abc67251a5856229e2881c2af19b94356ab8810f15793fa67f48ad09e2f5144b388f16a19328ac1548b5e9e2f49c414d4c7798ee0ca478b4fe994220abc5874c8793fa2b2415a8ad0990b321464390ff0a6e) (ReplayFast.packedGroup 6 0x4064816844f206d085e3a28897042e275c4f589cb096e078427b87fd0b0e254c47489f90dae1c9c3fc881907720eec1548d5929ce260c9e384d527f523a62c38953112e085c74588e902920aa449348e9912e23a4745c8970b0e254c4eb89eb139612dc0f084f70ffa1c9c6ac8ba48b0f225c10b89d713d6272c25b81e109ee1fe440c87c3257a0ee41dd88fd021a26e4372858707f60f3c4f093c71306071ca7388f7202e27e22c3c897012623dc1c38897012623dc08689d713d61b9410b89cb096e078427b87f9103227e4a738586924f0ee48bd83e92315085e44b8217124e3a2c4a9492793ae27ac4e584b703c213dc3fe8727077202a406a83f507de45ca10bc897042e27cc7458953054a0aa44938149218f39ac3c44e8b912e085c4f9959b27ea23f44dc89d713d6225c4e584b703c213dc3fb87e70042004c1dc849709aa2784a4f8d690142161e1bd8982892f0ee41dd849f1d16125a10bc217055a0ad4863421793ae27ac3708217139612dc0f084f70ffa1c9c2c3895311fa26e4a6e83ef2995161ea8d85870dc2078427b87fd0e4e0ee422380a927da0fd41f780d729ba47947098df1a4da37c2863c10d12a541fe852844f2121275e20d89d6a0ef14b428d907693af272c296851b081e26e427f847113ae41fc4f089a520ef183483b507f87720eeca75507793e6272c1dd89f9098616247d5d2272406113c91a48e9812623a27d2ce6b0b9113ee0f1833709f53bce1dc80b88d731b7435c4e2f815602a447288fd11b1379608688d8991f1bb47444ba5870605220b5c3bb0c3e05aa4dfc3370f5511f623e884082df02dc0b749a98776187c31095d293431f343ce83cf218e4e7a4cec3b905f9235605580a911a926561dc83bb2bd5257e1dd895f1bba26b243bc3bb10ed06e636e83bb0c9206e40b5c62102d524be1dd892f1bba24fa4c6c3bb0c3e1884760498986864be24bac9cf1bba25924b7d70d0ff11e5eada879692c3458c4aed16707ce45b205cc0b9081924d6142837504f923862c9859511ab26cc47e894a91630ad415688a9821a2292440d47d283a5242411c093088d07060e086ce8f8f18bc18d443789ce139421b479b8dae48e23a2c38102911c2e36b937e80d701ac0fa447da8961eb220cc54903e9085e2ca8593137223f44a941798ab2085a0b5c9711bba27620a5c4a5282105260a5841302d626740a489a907720eec0bc8995278e34c44d2897511c212844c681d709ee1fe4200d2bd0c4905e60b58989133a05244d4810d126a12941e78d7328221f1c3e289750fd21fdcad188230d3a1ae20b5c41d0297052c4ce816b029226a401080130142103c7d2414b829226a40bc89a5132a05ac046810d0296268449a8881094a111a0bcc16b011a052c4d08881021a24d42508401088e26720b5c881029226a40bc899d083211f4269816a88fb04340a592410772502220cc149135205e44ce892b132a04340a5924107720eec20c8ff108fa3fca20cc179133a1004086814b24823fd2200c149135224ac4ca810d0296490449a88810152128426988e103a6054c9d7417982962684440810d126a54dc2508447110205244d483bb02f22654698816a82f311ec08689350296268444084f3029226a426b861706fe25d20b5c09311c1052e0b5814a82ef0ee41dd949282d7220420d899d03c205ac250810d126a05e40bb899482f305244d481e109420ee41dd93c71a6225d43a288e082d754dc0a489a90042004c1c380a0829710444c441498292052c301898c829305ac4ce814911c212842539594829705ac4ce86d7029651640b595cf133905ae27f841b134216240a488e12b26265425883b924360f3c207898882970ee41dd86652b0505260a4816b02f2052c20c89a082f326740eb86d70992043449a83b9077626249ab87f70ff21f1495e88191ae650044ca93c712ea4e0c1f794e682d705244ce81d70dae13240b6867f0042004c1dc83bb11020284068935709b61fe49e392bd2b9625d20a5c10d126a34542098880829305244d0816d0042004c1dc842101420bf20a4c10d126a34544408149082e26220a4c10d126a165436a84c907720eec274939d132a4f1c4ba8dc3107e1c2ca7a410d91fa05240b58179021a262447089a909d2052c4d085930daa10044ba8665099216246e1883f275253d44ce870b92ba562a200c179029205ac08689a90296268447e898911c20ee41dd93c7273a26520a5c16b029205e408688e1084226749c4826713521e6c9b98974821b07ac00d8523021a531495b822d297638b2086c013004a044c296837505b223f408689b911ee260c465838f02a20744082840112de0b041948125029641da200c8fd137214b428d860f00260eec6ee944913ae083c45881270e7a052e274852d0a36183c1dc93f7215e1004a20410d8a5a146c3078013004a044c1ba83bb27ee0434473889d1c5e4644085833d1bba512423c820f11aa106c8288249029623d2086d3f70a5a146c3078375077604344c2897711521b4c087833d03a23b747d58ddd12f10436296802506ea0b64086870b2b5a2342385c15103a2041483f82c112c225c433286d32af504360a8838f0a5a00941ba82d911fa0a1c28d801307720eec6ee9449041e1cf4086833d03a204148578de50e1626f44ec84012c2d1c2e08281d1067a)))) (q (q (ReplayFast.packedGroup 6 0xf541de8d950789111e0dc84c3042e17dc296851b02ae18341dc8447090f487490283e72469111e0ab84dd09aa06644ce41bb8cca078c07141b982ae0eec0dc8ddd13b2068447c8217139a0a340dd89e3109a109c3f587e1298223420ddc157139a068447c828d077606e46ee89d909ce06ec10b816b071e564c24389ef137a1b7427a87fb0fee20c43aa859b12ae043446881e30dba0d0caed428d894255bcaaf41b98342055c47c89cd037227bcac9955f02ae068447c81b913de564c4f18217139a25c420789bd02d635a43f587e1088d071e1c786db0c2d06e60ab81a111f206ec10b816b139a0e3c27184f30dba06e44f184a3038e1fdc3aa858d09d626f47798411051913ae2519667038d06e610b86dd09c6055c4b881a111f206ec0b589cd10be0e3c1d7956f090e12844de84f50ff61fdc40188310eaa1ea42cd85930b2e16644ab89f7021a0cbcaab81b90bf617bc289841f0e02226c7068568890f055c0d088f92ade085cac989ef0dba138c25081bb02d60e3c47e895709ea1fdc3aa84110b2a27da223c4470c81071e27c81dd11a106ee1dc83bb0cc219a472689e28343121c332815702da06ec26e85870a5a146c30682170042004c27581a10d72267405081c708421d1c4e488491b851ae6046899c8343121c10b86d302a2271c0eb937f011a0682275c6d307720eec2fb921d2452481434383e908a25aa4424448782ae05b40dd84dd0b0e0e3c10b816b13c613ac4f786dd0d7239a43fb858d0fce35a44de8ef3090d13ae4e689e302da009400983bb022a234408384eb0c8311c44ec4587899213144e641c7842e1b4c0ab81c702fa05249bd93f706461a1c42288310c92043c1b041bb8376161c010801302da02844ce4587883a06ee0b681570776137c24b94530d7a06ecb6544878042004c0b680a10343055c0b684df2a6d055e2438157134a128410b81a1011a0e0c0a486df03aa071c95e87a1066e0e8a0d0c1a102ae387c0bb44878342055c4d284a1077634c4495821711e2121c20f821711e2030c1dd88f5070605242c382ab113a11e41a18ddd1c0e236a2c3c33726b1121e36e84f50ff61ff44188821090e107c47a4487931a159432692ad068237920d0c157134a12840bb814d077634c4495838f042e068447888670dba07849ab88031c5e227427183bb1bc21d0476041a1834200840ab8013077634c40508177029a24ac10b852d004a146c309811b2bda500c44741a182ae05dc0a6892b042e271ca12888482af161c0d08157090e10742078021002605b405084b3077626ac441809309fe1904213902c890f161c0ab84b303420f3c20e816d004a008400983b9014213fc812811501261d3c44241578b0e055c255848682af161c0d0848702ae04340a4838511b250443ef4487870e239a0abc58702ae19a40d087e90fe21ea424347f18342161c3f88d69109a190620784711359121e26982170a5a146c2948523081e106c238841d090e109c7ba8641111220261a181db26e9121e1dc83bb090e48543f583cf0fc226b4a6088b28fd3161c0d080250026045427f874f079e1f7e20788e48e9f0ee41dd91f1242a114485446678dbe0d0cb134361842e0eec1b046178b2658022c3c58703422e944ef89c1042e11c420e88bf139e222c0ec8343056a4cd22c3c41b0343085c0d086e90b0e276c36e841f1116078427e87f70ffa200c3e287270f522e94706891b08224d1c2e489af128639aca008d5907de249a2c3c1a10b0e2e9425291330fee1f9c6b48411042e26ac3ef895f065e3a722c3c1a1138e12ac20886e9136650449a3894a888f109caba43618c3e1884a9641a183420a3610b83bb06c2161c47e828d1392279c4ef894f11261f7c2718157015207844ea95811bba200c4b6874111890a361b0858711fa56f41c78217051a139433484471352271c4a588e1111e1ac440484ab01520ab439388210fd2170c9d683ef01aa0764460444782ae19a427288fd2b7a0e3c10b83b9094a13d440187ff088e201c2c68595081a24ec43880a30fbe078449787411149111e30f8621125e185c43b428d871e085c1dc83bb1382276c4a18897111612dc27184f501520ab46eb859503c2111c3fb87fd144e1dc43aa872707de0fd4146866701ae47943a791ee86c30ff421141a1ab7a104c2c388cb11d204341b081a11382276c4759059117d23a6ade88e90b2606844e089db128623ac1c1814905564cfa474c9e713be052c4a748cb8826161c42188cb0b26166c4a748cbab7a06844e089db13be250c25b838502920aac99648978776187c31089748343225c25281a0912f0e3c10b89a92da6271a1b0c6a70b26279c4ef81e302ae0d822c3d5bd071e085c4d589b3136e26bc27187df094619a44af84f50c421fec3ff88071062165449b810d065e555c2db9358842f0ee44e589d713d612dc10b8587112e27cca9387f70ff21f9c40c88e91306370c46548e9912e275c1dc83bb278e23a426a907691d30dfc2c348cb93f2405c4f08d69082626e244bc41f042d161e2c389d713d623dc4e583b907760e0c0a4889709ae4f1c4c190591195225e4eb89eb139612dc2c388f70706052489987f9257a075c4d2948313c1161e4eb821709be107c83b421793ae27ac4e584b70a5a146c01080130776225c474860d042e23dc05084df0126) (q (ReplayFast.packedGroup 6 0x231445881e111d900860ab88b9042e23040f08411116612dc05584f70ffa1c9c01080d5012622741c0932d02910086191806f04c614c428d802100260a341ce8d45021a06cc1ba924b161253a2146c15702925b14192828d114d05de037847702ee055c1b088a11182218c45c81e1082222cc25b84f70ffa1c9c1c882af054a22a21c8c0ab0772035406b808d04b2421a1b0c1571142230443188c52616078445886e10ffa4fb441088a511fa22cc17e8593287905de0bb8157066622820bbc32302ee05220b5c47500dd055e191801b0a4605ac19a810d045e098c0ab416b82d60cbc19a8148865f01bc296802505b2546217ec0ab260105ae19a816a851b5794037421788ee01ba0dcc62f063d05de991806e82d70dd40a4415786520ce447f4079884e11940d2936480df055c037817700de05ac0ab8079042e14b428d83b9077606e4306828d09aa137c9e3849712fa261433086dd0bee0f1490b91f7205611440ca90ae8373055c0378079042e0df44be8ba50bfe0ef427d862103710a361dc83bb23e24854227921c82d705ac037c41b00dd05de25082fd134a0a320b5c07907720eec0b593c712fa0cbc1dd83b902ed0cbe0b5806f2246125a0d0c621065e19220b5c06f00f210440b588b3079e26520b5c21700de10440d0815702d60d841e7931f12bd0d861dd8d1712c906864ed83cf136505ae2d4821680df055c03c821707720eec0b58981278e277c27284ab06c256f44f3806f1eea37744b683910c4213d43fb8803034211fc24083cf0eaa26dc2c68ef3081a224c05188c503c21d020d0c21702ae05ac1b095bd13ce0eec1dc807913024f1c0378f7513be12ac27a87fb10620f540d0841723e101be0b583bb00de27541b089e72b7a06840ab83b900f226049e389df0956085c27a87fb10620f548fc841786fe13521eac3bb1bba25b431088c5024a0cc4ae2864880df05ac1b089e7042e01bc462436182d60d8420789b686c305ac1dd83b900f226049e389df079e0f540ab816b07760ee403c8981278e277c25584ff242906860ab816b07760ee403c8981278e277c255821711ea054c1b089e7034226dc1e784711eea275424287eb0fc2530446241a182d60d844f383bb077201e44c093c702ae105c0108013014213fc4ef84ab03420f562388f7486c305ac1dd83b900f226049e389df11ea054c0ab84ab042e008400984f30dba44f426b87f70f8a0d844a78d73136e104c05088930342024c80c845110a90d86aee810c851b161c261828d11f106861dc83bb242a47e41f4902c82d7055c03c816b088e06841ea89a512f612ac1b041a1888e05ac0ab8079042e14b428d860d034226121eac4a1088e05ac0ab8079042e0eec34c8a99090e13741c284d307aa05244be81b9065e4d6226ec02500260452243c02500260eec6988114888f05ac1be844707760ee49e381570a5a146c30684d509ba2a640ca899c888f0eec1dc93c702ae14b428d837d0c1a557c1dd9197231a113c8bb43d5842e187c0ab83b907760e14269819502920f542139175230a0fa47f943d5877a276a1b0c3b9037746541359186834317dc2c4919c82d7055c03c82170a5a146c1dc83bb0342187c31081b9278e0d84aaf860d02d617dc2c481bb2446482c1ea84d486c3085c0d080790c3e18841be81b9877625e46ee895882ef4f1c6988177029a01e446e81572806085a0d0c079037206841b0821702ae0e0c0a483bd866e4bb21b0c37d12f90bf625b84ab13b506e60d082170db6055c296851b07720eec30681b9278e557c26a81bb13de13d43fd883105fa16ec9fb864485fb0eec7d541bb8bee2ca20dcc52d0a36183410b86db02ae01e41dc897d130a12f42fb85892446482c91a83bd09aa198424b41a182ae01e410b852d0a360ee41dd81a10c1a06e40a482b503764f1c4c285f709860bf20ddc52d0a3618340ab82172abe06ec2fb82fd8b1258120ddc41d113506e60ab8079042e4d6c19181b906ea26120dcc589105d06861be8ba500f20ad420e887a82af01e44bb815706fa27320abc07912ee055c03c8977042e1b4c296851b0cfe18340d083bb07724f1c4e084b102da13749fb923483430eec1dc93c7138212c433f81a1138e13540688157011a054c9c041a18b1227241dc802100260bf40ab816d084202820abc37b11cd01e60dc80790376055c2c4841b1391055e0dc80790342239c0dd9593138212c41b082170da619940ab93f70d0621144188649067a22e20ddc1570a5a146c30681a1037201e49fb89c7097a239c0dd83b903320efa1e2c68310920e043ff913302910ef625e83e712de573a0ddc3b9090d01e60dc852d0a36055c3068359042e009400d80210a520ebc29183b9077617dc261844705b60ef40dd810d04fa08bc1e28078837706ec4d486d303765764a5e8968878b0ef40ab84df088e06e410b8381029206ecadc43bf9c3a40ac8fb83ef203d0ef610b8157034206e422389912b2614b428d860d078a13ac3a24079a43a48a49029213236a455c89f85d501d20ef41df85590af201e21e2c4c30bee187c30d861d0c42225c42c84ff078913ae26186d3073a57644228831156657d2223c1b90986085c2fb852d0a36055c306802500260eec22384eb2ade046c89c44eb89fe0eec68b43d587ce58121e2c3af077248749029213079e) (ReplayFast.packedGroup 6 0x2be47ff452985520e9a291c1c705460a9c4cf42ff8eea1dcc0d782ff0d61147625a947c8a3719843318665132513ae10181ff06961f1a26ec3eb1f25134e3d387cd28010c160a8957a838f0c140ff82011c5a071a263c5650b8912be14c86b7036a4aca150d04f05be43a20e3c3050542071c21181ff04024b1a24bc52f0a3a1852242c4cf01a1120633284b1079e4eb2150c0bf0b5a0a820e3c51d060a07fca288201258e53bc35f8299037a14bc7b2820306e6071c27f852f004607f40ff849d08e21114a3b8b9104c224644888915113e4b3446941c78d7e07f40ff8c5d08e211dc5c882611232244448a89251216240449084ab0c3e071a23fd06f21b60b8c8af4465820a10860318146860b12bc23f83050842251a182c49708ca235c18289330dca12144aa837d12625a140a8808d0902507a242c4650cfe1212257c465090d12164aa88d7060a12121cfd2bd0f420e7a24bc46511ae11fc25f89470842121eae0968488cb11fc232841b128d11962328387097a2552232c37b12620e1c4aa8665060a24cc36c84650f4220643438603127111fe23f8487070e235a243c47f06fa24c4182893303aa2534371848107461e9c3a38625127111fe182895508fe235c242c4851282085c1c44485860a24cc0a984b51102228a23fc47f09030c144998335114511fe4aa837b126219941828933129a1b8c0fe847f0f422064b428193013a21bc2c482b50d0a436c177906e88ff255418289331056077c437809d2d09119618289332922228a223c08d2d0910ae25f932c860b0c14223842b08ca24b419488a288571194496842b06ea24c42e3893888cb11941ba89310646080c0ff8e55127a228c09383812d0a235c046956488cb080c0ff831b06321ad4a8e414183b2018c0a0442b8856111e1c088d6885710ac182c38312a909a61348304885705b401180110856228c08983751262080c0fe81ff088e0d241a6892d11f60b04082904120aa08cc82f4447840607fc3e3892d06520b040829072885717e44a8421782d2085a20bc6e5055e4de21eac62f069d0f16165837287871b7471c43bb8ca2195c36743b9832a0ebe04093bc86c3152429d90d8865f18ac2af40af807602ba163c559194d0a3625784c70976346210bc203040219ec1b9416b83ae12fc049925882af20cc5e44149893e126433784de825b300c5a18bed26323022086cff122e60fd48c5406f9dde3b6c8d28a3a804b321c7f4402183b64c34362401b8a8a0f02009c06f08ee055c096802102d6274c4e388c1024e042c009888f11aa07640a287370e6a1c9c3d1804b26ea247c086801b0291004e4e38013004a0464460810b051a05ac4e9885b0a5a0ebc1dc83bb082626cc10b89db278e0b644be83d107a60d8483c90b31e92427c84a82c7058a1554027832e86c30a341e983d110b6008403783af085610a41b0865b1e86420c840804f07860cba1b0c42908560eec1dc821713b64f1c4be852d004a0b6442d802100de146c1d78013046e2eac83f804f07860cbc83a8d5f0582083c1a58968865f00c4b35428d804201bc1dc83bb214e424c842844f0cb642ba10bc3b9077638c20bbc1d70c49055e009816b0a360d8408681490036083c9a08b91025a1b8401088a1122e244c09395de803701bc00d8523069a055c1178262825b04b40378477042e05dc00d852307aa08bc0378477078a0a341978148878b004c0128119004201bc1dd83c487ab004c0128119004201bc1dd810d051a0f1646089c71532042c32d9060825b01bc09695b100de04b41e2841f073a11dc1b096ea878b01bc10b81770036148c0868149045e0cbe1a68262825b01bc23b821702ee008429680250036148c00983bb1392279c462812d021a052411794c5069a079c12f811507064ecc11b412d82ee25b40b589d5025a00841ea4217842e006c0bb8523260d0a360108390842f01bc23b81770042228447f8913123e04940ee84b72b3905de0bb806f078a196c1a48149069611dc10b841f065e0a3445c432f8026009408c83bb15320cbc45082af10c50cbe01081db1d260cba1eac10b0dca53621e2c06f02ee0d2c28d8013041e196c1e28b910612009400981191df50f160128013077604645d58912877b1e941cf43918dca2a1a197c3bb123e271c447806317550a364898063110905de1dd8ddd065e27544628127051a248c0bb802100de11dc4e489e70dca4d749a8889311ea057403781c3016e4d040dc432f851a05dc20f806f0dde17242d1886d00420cbc8b1436180423a9a146c28d042f23141dd8ddd13aa049c0bb81db0042085c4f386e51d9a2722146c06f0c5e4f7c11881770776377420f828d077a24fc09383c506c2076c1ce802100de11dcb75839112750f16438839d004201bc8b184772dd624ec085938a877b01bc31793df0776377401083c5077a458a1e2c06f0c5e4f7c1dd8ddd06c20ef61548889024e076c1ce802100de11dcb75888507231b94766436180420cbe1dc895c851b0084037863d114a218c1548f6d22d64594aa5916282ef05240abc375065d00860ab806f02ee0084a638149083e231414682ab114a579419288a6851b00840ab817700de531c0a4847711de2302010c17702ae218c0ab8021118a22c445c802500260eec146814907060464a078a98851b055c10b88c10042))) (q (ReplayFast.packedGroup 6 0x18c0ec833f279a1fa2475c05500a60732474c0fb0bce378a473c25902a915162a2934c91cb007408c48e391c6239485b845521292396224844b2139238e55c90bc91c318bcab648df83aa0cd4a0a48dd87be0f742bf849a87770a54b414035806a0eea46dc03527f1236601a927280fb00d403e48d7806a501246ac0352a1d234e01a8aba8e4700d439148c3806a4f62456c0352791227e01a923e913300d4a1447b5806a1ed244ac03527fd224601a948a81eb00d407a488d806a4a1241ec0351079221e01a931490ef00d443b487f806a49aa367c0350d9d073601a81cc8fbb0c8c3ee8247172d21e60a88665288d21d60ea949b267921ae15182a514f5219e2ee8e188ea715643a948658eb21c04737486182a64eaa276c5210c2500d6276952100690f2e03881f9009a0f2a42ece5b021639621e5d42d0795211650083251409208e142827b07111f5e1948c74892f076c24b47ab8ffa1c9c27d44f1824e5362276c4ed09e20f941f58ec689e313c477c479da86a204a278c3f107d63aca276c4ed09e24b143ce8ec707ee364a3cec3f107e636c23bcc4bd26b101e6424879d108a1f8403c47678c4e55d23a2cb7505de5b22386c3370bf216243bc45c58db2132404986c48b330aa41578bc68af3540412c8df0888f0fdc8bd401f803e1044223453185de41ca28ec6d50b124da217ec7011a7a0bec17e4497824e54c2240c1530a39111e22381fd03fe12045c8886a890f39541a944478b32111c24b81c70a620ab4152896b124227c41a383830702230c9ad89f511e65af44f24447888e0bec24b84870a6249441a985788b33121c2cc4497890e125c29885998406008c0fe80110b32437486682e710cd16662cc81191c09166617282ef0232417a24bc38303fa07fc5c88497090e071c4908929055a227c011801112220464301810b20e115e610181fd0a3745bc86782e522b5125e1a69342890f125c1c3848689f7078406a44eb8dc2171217fc1d30992572a100c4bf1045072e3ff930a803f111c10081c7003e0bfc15684eb0daa072c4c38589270e207440c95b7131513ae0e380a9055a16544dd89a70dc649eca78924d07de134a223c381090d08061c18201088e0e1c4714447838e0bfc054801f055a08042ca838711be1b8c93d94f1249a1e9c3e683ef27090bfe100801f10ca0bfc1c3889885ff16c41c0853110fe071c2ca82ff0f4a20842c48a9a85ff524443042fdaa0615aa100c16d090d07ce838905f05ca40fa0e5c1c70152111ca78401f890e0e040e5801f03e62234477887e83e707cc10088ef070e27b2100c387134d07ce0e3820103e6138c0f086d70426261c28d895b0b3613ec48382fd03fa07fc2cc4213897a4cb20f9c1c703fa07fc4cc89b10db235ec92687a70f3e1ca43e687710e1a40d49b6802b0b3207fc10189671caa27440e3859b10ba0e4c0f9891d02f213ac3b389e90e2e01dc7214201838e08044cc89b10db249343cf87710e8a120448e420191de261c100837b12e508060e3859b0a361b5c0f084e301520e4c10181ff0402120448382130e8a446488d835b05fd12060fe81ff04c1072e00f81c703fa07fc1c081cb055212044c3899909d2166c1bd838703c225cc4d386650dae13ec4ad82c104be0c8c45681250af2563227dc1c70726080c0ff8e5509d6263c4d1861f261256020e5c1c7040607fc446887f05460dec1c3886b10f2226433281cb10ea39542758887112a12162fc84fa8397071c19282c103961eaa00fc01f090d12060e38287054a4b7a00fc41b0a56007c1c3838107be0dec0e38891136a25fc4fa8531133e02a442687d70f4e02343ce848509022772468c6e1272d232e04992b08d0b1b542fc83370d0a4f84a8b48c5897a4b5a460c3cd249d038e0f080e2860b199418248bf813e02643f648b983c24d7a3bdc77b1a510f266ca83c891674ae49e348b18962164c4d048a98d861adc32f456f897a3f4a2b6c5dd0a9654ac16a800f0432083a284c56f0a1215b22b0c3370ac1229e19995548027004c7be48a58026529a451c01328a922860098b008ce7004c33945cd802617320adc01302b52276009938e9137004c9e54897802650ca449c01316cd006600980188907004c241488f802637b2445c01329a522260098dea910b004c97d488380264f0a43dc0132651215e009885690ef004c969487180264a62335c0130cd521be00992548fdb004c92b40278026009a299c0130a6509a63d1879f0f1a1e4c13440bba4e21fb47b580ba90db4a947ea4867823240fa094c1292199218e32d838306ad217e1f783f52261216e93a838890b3180c25c8686838306fc0e0470b83ae1c2a294c1df0a51213636c924c90671b64a7345238a464c82417c1e32a3d1fc601e8d848e8b0a949c946b98dbe1d12297c52f0d711ac60ee86b08c1b14bc30643c582c20f1220cc03d08311fae2a48bb68093078c02447e983be4dd23efc6e5170d02f60098287038e02f23c1c33d21cd1de636c87788ee7075c998474f83a257ca3a2c3432d151d060e887828d8b076ca5446b98c665a52358c4b709ed19a619e962c8c830944948461d867a4a5a30dc4bd19f1185e2ed8dee8c1b18cc6db45c7898a3d4a2ccd5a51741165e2ad93488b0f0cb47834579897a269a298c1c70a620aa4156899e8a635ad40e3452da352) (q (ReplayFast.packedGroup 6 0x31a2551caa3054e0acc52b4aa398ce0a945514e979d86305a749c885053d3a3e7f7803320c53a2e1a18c169d0342c41518b5e9cd342c41538b529ccf482422c92008473447c11c90d09c73395423c4e3189be3b3a717c9511135387636183208acf14ec2b342b98a7a092c15c45678ace0f0270cc3492ad137be171915a80f312b403c40af88a202ba42cc6d710b10cc63698330936707446f741c5838a26ca580c33d2b4d068636f81a0914753bc45148a18a2e2282444c64f1111215e32788568bcb179458049c98db62722706c6dd2279381e01e94b485b7179416d464f8c9e007a443c211110d1d360e8874c9c0b0744a1d4331866257426f8c1db2a6137be093928a9bdb1b6c9bb468b8da61a2a3b0c2450ec137ae83090cf05de45ba4f7d49913de30525e4cbc909862ed26f2d49917922e726ebc345150536de06081cc9b63418c86882e322b936567578d949b4345f486882ef20c536565f68a3b05522f0a6c9cd8f161a0ce45f94d8f866a0ccc5674439887233826c4c31d2c1221ba4e8c9d103fe0c623c5c3f90f164d5a6c2c2851ab209f2428c04310a12dee74e8b7a92f711344bd91fe9b030f6c1ee851f1ad300541154d5986ca0a12698cc0717da0d0c5654d2198362b545a686dd1c5526a64d48ce09a2358345884cd5919a2c346708b8919aa596c66f489bac12226a0a5cb0b15ea2c3456d814b160933e619e8cc8994f0cdc19a8b22992b09fcb3a4aed84f20dca31ac635066a0c945764c8b8cca30aca008c94990f0df413e4c7587ce473262ec0f7039930ee73383f51b0130065f08c0117f62f0c0a58c02858f420480191c5233e452c89391c7237600cc07285750a7e0b1a0b0c1611321249e493820e97a32fdc5e88bdf057a2fe2613cf8307ea3e2a5d2d0e31a210cb61968ba4979313142648d02978b2f5c60a8c13057a2f8a5dbc34d07112ebe144877a974319945d04ba5982a2b3c6018bf32c4a2d1a5d0c6d927c52e5eb4180152cd92dee5bd8b40970f2e1c79983e71e712e1e1fa83e91f3925e689c89792672238a5bcc0f511ad2dd6124910c96df1604142496f8dae25bc9ab4b67897a12dc66548a5a6861ba449f94e1114a24e441e8012891312243674b298dde2292094c0ff02512c5e95182d2961315a49fe841896030da416a4acd81120f7255dc8eb04552ae633786ce956754941d24a9b8c7211e2246c48d09a92a1ea6a8443136127e61088229110f0b2444349258a722492166c2cd069d27de5b78f6293df12f44f742db86e203dc16d49f585de466a196cacf17e60cb45eb49f3897e12dc5a147dd8fba52c24f8cc1b15aa2fe46048c0f0686363a4f7c4c9168d27b619c833306762c424f5c397039927a65548ad5159222d456644a389462eba492c2451249279e28a934a93cb3e5c7d7844f1f45278e040848f07b90b1e1d982c693c300341ef49df95920cdc56949dd95aa0cf460d49db897e4d624ecc03b207d275e7f58af922bd27560ec8a2893a70d141988a3293a3254418e49cfa122114e22991e6939b0ca464549cb83ce35124dac9b5067a309a4dac9b515c5193636d864c93931b743698d2092d7042c0878aaa8ceb0dcc33a896a938f1cf46af8f251df5270614a825c937b19d41b949bb89823a5a4dcc7fb2af926de9a2865f0c5e08ba4dac32b15ad26ce07988fe936319ec98b49af82c207340798372935b28cc19489fc8273005409c47eb8fd6357a4d5c8c3261d26a62fc8cde932b265447f41b7836e072406f49a7aae2435459049a5915a4ba2470c6f111c1268e59b8b3515fe0af457749a1820a2d5a4cfc8eb044d26760f2819a93331a44337912d01a1265618a830d04c5264e46e80d092bb1a444ae499181ba036c0e6498f92a21b3a4c6c6bd06d20c724c5c39b053649bc029897c930f014c1164985a1ea437c1739042929b43cc4a6908c93073a0406849818dce22624bfcb4d17f22b5460d9655182925f6443822c92f7115c471497991c6116c89c47d781fa009a31ac7d71619122624486350a65038e0f080e30d4a36824bbca91151e297c15e8a6a92eb0db44a0497383ba28124b8d38d0d6e3a224b6c013115125ae33c853292d3114422d903092cf230c4b2c0f5261d257e7dc8fc7089e3efa4aec6970d9d256ea3290ac92b33ee47e283e71f7914060c8850103e1255e4ab845708b2471a4abd1c108b647724aac4552111254eb578b8292a318dc3198532929f15fc367494d85c6468a4a5c5270c75224e32986590d9d17a644980f50bd104e600e8138925f22440c48181125d251eab890d50255250e1a989418caa1974367493f8d761b2c2e4493d805a362249dc89d0cbd24e645494e88bfb15742fe41498292135a49bcb79239124ce116815b10de0732498c6bd0d66197a497c139039924b644e8876925700f429e8e6f10221c5c3d98e4302162102494c8ad0a65249e00788fe924b01342ab8e8e9247221c117491181de009a094c91102512486490810b021e27ea490ca09020a288a48fc6e7123719ac34d491985d20bb486e49178b36537248ac7ed08dd244e52982a314fd24461778e0492170ac41538c4292030aa45e248ff912a0b5a249c493038123f615282af187523ee95a939b283123e6367869b072e0e2247bc16502c2009a47acb1728e123ce1a5942e91e3496c95492d091db) (ReplayFast.packedGroup 6 0x1bbc2e492b3036a49dc1c0838317fa090670085288477094c11d82551ed108d603e82350f8e1bbc317865f0bba06e40e19015073206cc30b8e1904c6107c00f85b10b9217342ce85a113c6128c2a587dd1ab2134c04690b72dd238044598d8f09be52744f48b95027e3dca11ac2630b6208d47d58bd6846b01f437785c913c6098c2d8837507022f5c5e782350482343c14183f504852f3e7f98ab306522f4c5e7939917b92f5e8b1916d174a134c1418fec9613005c060897895672f5c1948ace93c7107c00f859d0b3e25b24bfc6d9156524fe15488ee9257253c955407d80fa098c4ef8d4503660c9ca70831e8f7b0fd47c944d3a2c644748b590cf06c2155c58442c79482285c523884b146901f61318ba5058e107c613807d21be4c7473d87bd08c611e203ec2c704c62e9420894e1127e107c2d88281258e3cbc1e68081257220f4269828300fa3e144958193277901f620f82c704c62e94613841105024b1c2d88f2f079a538449f92b9107a134c56181d9214e5b9c0468f650332278ca84897f00fa047c72e95a9168d3e161f891c31fb23e0a7b2d0e322560a248a74f2f92c23cbc8ef91c5225e3e2c8a890751ec93cbe7978f8523863f66893914b0a6e3d927c2d07507ce473c894914d1ecb0a243b04f2f9f0634861f38f848f3b1e747374c27946e3a9c52047bd9ffe0fd47ec90050f7a3f8a4abd27d146d25564ab908112aa423a5fec2851eca401a5d7cc271e5d1de60658bae858f1bd495981b524ee079c2d88263174a53843c49569082216741c18375178a14a469592b907be0f6c999900b00da007424584a10c22047416982371a42435484385f5058d14a626f8c7489a742c43bc8a4118262f1c5fe8bf32092134c29447798ef21b5c51b8bc1122e2faa871d1c123b23e1c895853b0ec142c660a839117f142be85790b1161942be19e833519bd402e857900b07e60fd48ed500ba01e0fc480550dfa00e104493850b1866e2cc263ad0df21620fc463a50dfa38a476c1f291d0925747248ef91c51f1643cc495908ca1ab478c8e383f52021434e0e98a0e958b07840eb89fa864f0c9c5624bad975a47524edcb4317da276c60150b7813e026444d50b1a3820fac8de50afa38a47041fb9002a10f41d483983c10f5e1c042b48557210e3f627c4c7c71f553e0656189fc920324045f74f619f1a0bbc7a14d319a623e2458383451991375e461843e86830d0419f8dd6868328141a08a129eaf3d8417582e11ead3d867c082dd1ec142b620480c08483090411d82531ecd09067b78241223d2b0e56482a91585429e5fb82a91795427e1fa8f6ea12b26c426d4ff98b46228a7d5cfab1ff1421e1fa912ea0ff0f948c55079910e2aea236c46d12c941a64bc82d69aa312ec6a84493892607327efc9fd148a0d0c51b4243a0d2090c12c82411fbd41de4a8831a9ceb0ff473a50758a7615048ef5073806200ec7a15069a01a3cbc1228fd89207018c0ec8902a0b3076c55b4bdb857e4a0a562cbdb15a60cac5624bdb867a2f6a6c7cd8f17e53fe64ad8ff8a0ab0b8486644a392f20b62193c33906760c9a146c28d0972128a4a9cb070a1a254a816c62f20593a06a6a8e80a05b22148164b9391760c82253cce5094e335a5bfcb9316fd410e0928c7e8b8f171c5ce50318886238a816cfe910ed40ae18583670399409637086d51a0506160c8818503993696339849a9a3f06340c181cc98bb369423c4b7385b258bc391497b9a3e2dcc57082a3161d25e60798c5c90ff21fc08c48e392f2238c22c897a892f042c24b4b7385622dca7f9cff3159d3ffe8dd914b0f7a449a7fccac5064a2b227fac6c70d76197a7f9cfef15513fc684590f105c646827f7cac728da2b524adc339263525664ac895b07de0fd48494fe9844a0cba783cf0705093cce1258d789bd7253c1ed4b79a0c61124834449389262de24f5d0651e66460a07bc0f701e627ac16a4919923237aa578c94f07c10c9e1938af097b70ce41948bda9fa741848b782e722b53efe1fa906e9f7b1cac9c344479f7a3fbc22391769f7b3ef41f883f31ff13ef68ca83f51fe93a0658a8388821b3a040864fab86720ccc1938ae89f470e0c26f4f9d92420acc4a34f7d8dce197a733d2a715a11ec696587b11ccd3dd62ee86149bdf433c6f7906095731bb455c4f6b9ec618527b2c3751a553d8eb1788ac929f15ec4a74f499e923b3a167c2cf06411fd6b3887f49ea715ec2bf89409e93122c54c4e8f9d1e00ec01b8fb29e73042c0828b429233246481f82eb20e13cce17790d2828f051c0ee934e9e4b2a6422181f293eb27d486c49ed91aa441444649df93da277c19a833d17ed26064c0834e913322644be4f0784e60e2277cc60b10ed3bce378862f1c313bbe6ac82d89db73564a954ecd86660ce458349f593ea41b20f9c12903e52e065c0940116a53b1e42f8fda8f634b2c3d8845724653b0e35393e692771b9c49d4e8b87ea46624c7c399131d3a0674094071ff11fd63fa86ce9d030f9c7454677ace20f7c1ee8677112539a67408e69056242c275bd671118e1b3a745c3ef1fdd1db63b68ad11d162fd23b6cc250ed93a5e1598e96991b3adc6464e819d022e2a760cbf905562f32291c64f0a453a5e1588a7e847308e48bc4aa395463a5a5dec2ad17793ace75982a705662962759caa5054a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b36834962f11fd123e2478acc84ab518412a895f92be0fbc8f947998f322102819cf5d203640e41f890329ebb3d7490383f324613d761fb83f52401216ea6a885a96eb3d745ba51b590ea2f8a8d9c3951c3e4a744cf51af91063a7a887d10f21760b8c8d949f789e627da4b9c04912e542c602490b103b229fa8d2cc110b1230528d1ca430b12291a89ed13d2ad62b3a869c1d121a546865f28bbf055a28d28cfc6e922461a6a89cc041041d14b6173852ca16301244b98b0c937726ecb4d4071a2aa01c480e4f8fa162554226ecf9709ba3e3a854c3f107ce42a288ccf971f1e0fbc7984feb86f2137a1b0c36121a214f48bc4f799e7e44e47bc4b679f663fec1738fea88732d9c21c4fe9897a3fa24b9c1e112e523fe88c88fe8933237424c51918302044a80fc395203d01ee03d80c0a31b29e41c88a8aa3170ec41d991e48c0f181c5584a7394e654cc55051879152531437881b524de26da637cc6f28da324a84ad0950711461643281f499d7138c27384e919d5460e1528c40a2ff1a2423c4fa7a5de0e225bacb751f4d45de04993cea2eb28a425e8a2ea2df0e041ab51678026227446a515b910e08ba58dc33516351f5e369868282b7056c3eb474d82a21d327f4c4a519b529ce5078a7f23122a82080ca7302013a4e4358a5097933794a4c8bc8976b1b3c2af86729653092c12b8f3c8897112c5da4a73897e29ca2d5c5ab1fd12ae63278e9286df160c1b749c989e627224cac395157114962928b289143193c450493389420342488c2031221249e35a8994895b07fc49943c987660f221e5d4fb124d0a3601583ca8203040414684ac88430d1421049b5936a4eec15693be958b07745625157910a49ba7d0c2ad14d1097e108825e8f331e643d644898d6a122268ec4bf1a3925462fb8f148907254429984830442157a5d6cbad1f41453e110831ea29b5bb4989513f92f20b4a89ed56b158929ce2648a7287431a9c1d0513985de3d52898c475261d44be1a58261052a59b2896c2b52da936ce9278db289df13bc9348c18a25344a48c9512b8436223a894cf7321ae54ec8bf5127801e37f66f185211bf944766219401197d3d9628286f8892711ac23484928e630d4c7b2873108f1446e1c0811c8f0704143c19560a2330e5c169510584ea44120b0c39702c13ace1d586f89a333acc5e68c19055a291a42bd3130bf206760ce959685a3215c168910494e712cc68c4a6194c229cc54f510d86a631742434eff9dfe34aa871cb910612411a58bcd5511b60a5c58b5047a08e07ca539ca2d154e51b45394a61a1c629842d48a1b2d7a299a513c6a7144d441605e8298a1bf0acc86f50f583ae13f2847d08f20d53d7612b824b1eb9439e59e8b4b167e0af45a647ab8f5613d25decbbd17b129865508a61057a29ba871ca011426280c15e8a14a1bf2d7c1528b48a16f003410750b38dba1922858c25704963d6a847cf4b01963f02843cbab01960d02824cd2519ce0ad4553501f87320d3a7ffc47706ad3fb68df844d23ad3f7e018803b1e793f660938cfc9fab43448bc82511edd3e4604c809f004d3d8e1848d54973748ec5bfd6e901d603b44c846419ec6184a2e3c4d3175619045bf44ab973612ac2e349539d4e254a4e3c31106a51fae3f589c69f0b032c7ea4db791d60c3c6db4f6995be018c5e34795808654443ca4f658696121e24384789e5f197437c4f1186ae3b5e10c82609d6b08bc1a5822a859f57e41674e7b84c20d2c44f47958536215c14c86c30d7e02f407787949cbb02f49374e19a1ae464c1288f729baf239408c886f01de0c82167c8570532070c16780bc86e30c2c1868371038207326d9c2271bce014c20649c993921b5c3708d248b5f16bc36748e5801a23926c7c1d91d6916be44385ae86e307341b884a29a8b21bc1904d0f8cde178a655c7d920b1102e16988db05aa25e4205962e97fb005c6fe4bd791864c42225d22d08952f3e26284c31699112e8fd844b24112ed69199201089e48925d6ccab1f22112c7cc4ba9a5022c522e3cb9b0b8d2e962b285c08ba7159495644ab895613145d444ad976a12b45d442db8ba60b6a5cacc0307222fb2591c1e127d90b6e114899f05b6221a4f4c09301a510fe21f962f1bad25a616a962f11b5122635e86c30d8e122207bc0f705ad0dbe045836f04f9257e1f483f5243d15fe2bf92b8902f4d846204617830a137a294d2e31f2e0fdc79844d39dae4cdc859844f21310f5e0cb900a8683257c4b48f11203d0cb65a380931481095681383e72035094e88f817922e1090e1eb84d684832c8c19b8b0680fb106c03e423b8da655ca11ac3411fbd01f611d823504c601f4377841f29c217249a3865f13c636541208fab0f8e06e42ee812f27663b6c3ee90b72dd238047c08d8f09be52640859696848308d4131807d0dde4d1c20f823b29c2197c2e48d9513c62e947c0810b04a6090c3e381b9025e3b6c85b824084a7098c9a9854b041e4ecc02085db175a3edc1fa9080848708ec11a826300fa1bbc9a3841f174a17242ce8d9513c616c46d9810b04860dec12990df0509094e70088171e5d090e08e832d09be5264844423b80fa08d41c0837507063bcc131824304762f3a121c07d0dde538432f85c90b42098c95981b107020e0c12182830a96083c9d9800d0bb6137c4c9424380fa) (ReplayFast.packedGroup 6 0x1241d34923a1de0f9c87944ed89da152c4944915a592281247accc902162c42434d3f32152425c1f5909280330d4c00c835690b711ac0e6485192621a6a403c6f5268d0c4e0b489b1062607321b8c37101ed1f0628c851517fa378a1e4d29f29aa1f0202cc05907911fae4818cb88f37084416481ff1df11d9e1e793848e9b06ac9b1473180c60f0a37fc1250652544a2fec1db0c3e0d0c6dc45e981f246ca270c3431955121641387a70e521f3482b80d488bb1174370930288bb304436d8c1281fb0e54a63861101f9008e008802302310f4e7c489de87870ce4a5242c79dea36b46cd42798c5a24520d8c28504f20e220a3c2c109c2551ca6840b1883e02c40d88a448163107c51d841f13fa104451c833d083e106c52084b70162051c51893470dea255a0a3c41f148212dc36e92530fee1f143fd87db147a21a481a9401058e0f4c6ee84250786051ca6c845d024200c429f43c3883e041c50b838112ad0b1e36e84f50ff620c451989d329420f0c49e95be8363107c0588475147902c620d841f0162291452081b1148e1ba41c185c9268e28dc2d08a3127d228e43fb87c528020f341e78a3f202e285c25f95dc8363107c0588a45148219fc0d88789090a28da058d123083e1bbc2e493470b4228c451c85e9148e0b1c20d8a410dae4d5427a87fb0fee1f843e294011ae60f3451f8e4d084a1d9c51980b1146e56844fe42c7858e17a637785c90b3a149420f801f13c60e0c009832321ee309a163c41f142e1bbc2e485a114724d1c5189123148e106c520947111ea1fe41e692bd09be0f3c51f849d2736053416383ef1b3102c61a480b08363107c2d18a31072616345239123148a187c2fe88370bd2285c0d880b106464a222fec41f0ffe106cae78a408bd3291430f86d309ce20dc4038665146a0ddc51b8337251106c620f8a45146e0cdc2f440b18dea107c9ad92b313fa29040d881e7024e285c05889e3148a0414a6d40b1883e285c52085a314620e4c2d08a390162291c3cd88f516b628fa2f4c41f28721e9c3ff9471083629022f1c6cf061a236a034c02f00d1171e47585fc8b2f311c8bd43bb9ca641a205cc3bb013a02e407e815d032e197432a854f01a10eee08e80b881fb03f405c841f023a23942d9838707020574421837b083a3acc1dd825b10a2121a1ddc261050a2dbc1dd81be887f3fec1fa917c86db0af455641bf8d9e0c4449140fd9b9e02e2073c0e70a7d02e605c834703d603f413081bf1c3e4a7406f88eb16de0eac49141bf81b602e41a381eb01fa030c1ba913f1df607cc6af803106d902e620e80b881f31afc4b140b981720a0404b809b013a104c06e80db01fa09840ff82310646153407c834b0caa197423a81bf04364e3444488830d7e17a20dfc41f12f206fc1c49095136210fc4718730837f33ac1be81bf25fa19bc2f184ab11c61d320dfcceb083e030c250895d0e9a165cb3681bf008e171a07cc0fd04c207fc1a996a5043e264444180f91a2d140e39785bb0e890db677d872f0e7a16e487c8cb6817303f405c82851d3e387c130841f03ca37ec4ce838710860dec0598b6f010e5a3c28f889f1cf60c4428186ce817303f42a6828504c207fc1b680b9043a09dc1398295125a0e2205cc285083e1bfc05c473181861faa05cc28512ea0a141c48d2b017226644a0436d81fa0a14130841f06da1bfe209857c86db03f4130835306223b5c14287310a9a07fc1be827b06da1bfa398c3891a562574068470389fe3b3a07ec28301f911ae23589648dff107c4a083531eca263a34bc2e7228514fe1d9804f0dfd14b629f8537233505e60bc8f7081fb03f41c08e1f01fa0794713899d04b607f41bd820b070e1a5c1a5852c8d9b2dac67f452d8646195432e841f1c3e3a7c0f286cd12d2267427f8dfb08ea13542a78ceb176a16340868e1f133a128420f852d2a5e1c0c8eb90251d4e13d46608c73192e57843fb469784b613fc398454f929e39c221dcfbf20c503f620f820b0826387c12d81fd04620c8c13f8e2d01fa18f4a63834b08ea195432e843b0a9e216c6f580d08a9f096c0fe8443087e26c45da842d176d10ee209841d19d638b425084d709be2ed41be874d0a9e351c21d454f883a135c2508e2d0826470421dc43b083e030c24592bb0a9e1a5a3a6c41f1c96254c6288ce919462c7c5ce8c8101621d3234bc3411e122eac269802b1d1910ee20f8959021a143474e901881fb096c13f8e2d083e0824209841d1d3e387c0fe84790d2e07ac1c1834725360eac1ba84df0816222c07e843b0f96034234bc47904b609fc716841f090e0d4c8868731061a377421d837d0cf61a5c75986cf00be111a229c45b08a544660868c8d0a5b0efc4ac845b0a592dbe0598b6e9a9b0a0c6a64b87970e44628e7c4d304ae2eaa7eacb7b16d93e3e7c78fd48d2f137c34b837d16e54066b58810f23ad3e4e7c991e92032480446492028383101c04491d103812b3632e8655081a25040448acc837f06fc0de91cea3af392c5b5cb6b1989443e88785bb23611d163a291b9222e0b8c86151cf81ea473a8eac08907bd474624a83e0a39f2594b1789aa89db14542764acd892a2bc2244c66f2a9911be244846e92f325e4566471f8e3e04428e6cd47238346f4904853f240d46f629b8539241541a68cc8fad047a4502281c5031d65)) (q (ReplayFast.packedGroup 6 0x1441648bb30196151c3b0407198760142032c05100ca01c404a8d6f07e63c2a04ac0711d323a0c032808d1cca01441d882c90d961aec1cc839b072a025470785c91e3202f41a8827f12be391c6b08a6305860a3205ec399072a3a847fa9250812b3c7c0388e991a6901c67818e0f1bb201c478f8ea505c63a0a038cf031c1e0bbc6ec40659b4e01361198d4c806753dc007952a800f09fc7cb8283203a00ac8aa81f900e2001c0b69207006644dc12d917b04ae032c0268d4b061247ac8d4853f01ca03a484d91fd0086497a026d207006644dc8bd825704b60a0c80e80cb005601c48aa800706460a1c0268095213605cc0b880bd22f6032c015806500cd02f638787130ed21df441482bb056e16f41d183f90f861e8204ac29704b6001c0b692cf26a61f0402186bf1b065adc4ce842d07523252026d20722f6095c8aa81f9271a49bc746909b008602f40708e8480670a0c80e917b240e0914026802b22aa032c701835c800f001c141901c800f001c8bd8f9704b644dc903827f0056032c046915500e20d743b28094800f481c141901d000e426c02192cf04fe45ec8aa80711f2e032c01580950e3649841ae91370f8246a4a7e91fd00ca0eda003c27f1f2e001c8d480e503f60a0c80e8033240e01c48bd825701963a12032c04f23d5001e141901d04fe45ec8aa807103f200cc9038f9704ae032c04a871b24c20d7489b88e923fa039c8f54005800e019400180050e3e0252003c7150e261cb438e800702213a360878a3a9d0b14fc8f54e7b883e2b4273bc0cb012935ae7cc83f51e762eac6b583e7031e3e7a2acc04f0ab208f4a8643cf85660f3a016c033005a00ec7984e75824e410a729cc4317f20a945424bb580de3fe46ca495f836e02e24a9c48b07da254a4a8d0a121722324835475387661d4a43ac7ff21e90a3e2ca828e898f1b6c26346c782a221d41fb96768cb313fc0cc8b7e86b301bc4a884ee86170c24b6642398bba1a6430a41958d8e0f9c1f7806b2035045632c86f880d72ed44af86c707ce04540078029007e4264028854305de0b8c1749209234e470c2ee952b2d9a4bd41b2830b22a6264403541158d8e0f9c0288bb512be150c08a9209032a426401c82e305d2469c8e182810bba454c03580dd01b6128c81580f680d717740cc82051b7a54ac6f18359047201aa08ac6c707ce257c08a82ef2131045636383e700a204545dac6c707ce0fac90049afaa1208b24afc6c707ce43f436383e707de0a0c80d46c78d8e257c81346c7a3e60fc490c89af09fe1b1c8558283220e2dfc177922096ff1a6426f49afa3e60fc40cc92188d8f3bc40cac03f022b06545bf8114876f0edc5da45c7872e26ba2a7c6c70b8d07260e4854e88db06cc2364df78dd637da6dcc4b91b712e5e14a8b9695db14ec8de416582ca2bb2728d0b112e713cc4b94e4d83ae434a1dac3b52315392e116852103fe14548ab82269c7739ec132478382161e0a719d12f04c936de1cc8db69baf0e6481649278d86249a011c0231bad08e673b82389ab708c486f44658672119258bcd5b162d2e6e1198b9a88db070c2364dfb80264bf2430c6e110c137de33796da804f202c0134df3834e05fa6dcc1dd27dd36b60cb84de9b371324a274d9983a2074c0ea8a049ae73c441a94d4781720d3a55cc0b715713506130835699f302dc4444ceb9e3a244246fc1db1ebe237a643c1e127a224a2222cc870509063e719848b0a4e1f2c222818f01e932ae84e90c307e242f427f8f51214a4304861909d195641c4660c0310b7643e473a8cb699573d44861907119563f1c86088c9214932ae655828320a132ae8608cab1ea132e601e853d0496461265bc53b04ae4f5c7094cab8b621e748524ca784a2013c017806903ea4a4ca9d879d03b21d5c36d8edd28952ff616e8962977b143449082a912d51bce3798fa4962b2b941548a148fdb176c235446f8fda11ba1f1c6bf162a0f8a5dbc6d709e12ed60fd8ee696df0fc483f49cd867a27325b5d37d19fd0bf63d687af24c20bf2519cbbd14652d6e5c5912d143d2be623b96192bed23e62e7914c8d831ad435e86c310e108ce21a819304661b0436586bb0d8e0e5447c487d83260eba119c28304651d86164839707320e6c1ca8a630ec20a247248e3b1c8e16ec1608c9b055221f23b0c399072a0e6c53182c904be0b0469f8e851d0614dc2dd876084bf0e5c1cd83951866490c615423384be0e641ca8fab04be407c7508df305923504728823300a1097ea83825f05912a7612292671a7928fe13a82950d862704104889a94733514190809b1d3d28c68ae906305ce45f24e9ce45268926760769190931f02e41ab49799f1a0b947bd4895817209921b8c89506e125d62618dc290a71a647be47b7850e08aa1e7c3cf270a1edc6f647f19d2e2a722a2c45b0a89011e0618883008e4a4a119c5570fe21d64380875724c2152411982151bee214a4b1d161236e25d44b190eb22c246dc125853d235610643ac87011cde46b24bac5bb23711e7629e82510f39219629e8865281525a63178f7c92c70a0c8dc8af92001255e20f8c7692a72bc400e88d6927b096c1ab4799a3323ddc3cc918090e31b3c01a942710e120f6211883d07bd120e2418422902f205c19b833515c509061208ca719f124b6993925a9253035427d90b08093) (q (ReplayFast.packedGroup 6 0x240c5e1834718420e0c1ba8c57057a30b2098cadd015a293c1598bc318aa04c462883830702315cb5e8b5686a30d1c2d48c20826302b4527935b07020d1c1ba8b5718421e3c61640b78262220a056c641008f104c0238351015a107405b815d083e254c55a8aeb114e2e7a575c351008e02dc0ae841d12a60cfc1588390956b0cfc20f8cff173a33a437182b1020a4b04363837d1945254e58f88a7156902b620e8047016e057408e835109be37944a982b1015a41ac4e0d4d7163d254e20f8b2119fe0cfc75340ad9bca0d4402382b1015a10ac55a40ad86a2011c19f80ac86a30d440238bc312a610746014953816e05745a18acb03b6107c60286e3097e4b5c40187a9291d222619a832515d5161e1a9865b0a1d0d4632088430b0e19041a888950a7a37a413243518b0e19041a8825b111222a413f938c9113161c3208047073a14f414180b7041622242ee85d9128f387c64a435186a2161e023839d0482190420e8947042208647538587163d251e0e380470c820e7473184190d86254c1a989471dad254e32080b7053209fc05b8e6313820a624a3c20b041202e4a428d448b0f32042c38d008c8319044a98047073a107c4a38add03b6314c19a92eb0f4e1ffcaaa88c516ae0e1ca9749478c82251c4a9c47718a1251e47780468c832b740238c55068610747538c5081eb1b3c337892e808f254c1c180470c8203d43088894808f254c88d8047178608fc07a86410fba0d541848c55083e314c2b289530e5e1bb61c186108c83251c0238b0701ea315420f8c5312a615945e184130c824d6c6478c5118ae12f4b2f4641883e03f405c86ed0a9619024a3c047160e03d462a833d12a60e0c62b85f9125a107462840f592a60e04023895303d64adc610804716ae011c583810503a2254c1c1837518ae366c616404792a607ac583841f038e02dc1db80f5298e4adc06f828306ea0e0c1c08281147e38b47258017008e251c79c9643020a2e8c5bb85890582457c7bf824921d125c636a94be808f11dc6f284df20d642ec7a5904b0a86092402343b790fe00fc06f40f592a602dc0f581c701be03d4140897081eb07ac05b80df070603f41aa83b7110603d420e8d1695e34ae44344985821234124a9cc3912a6210c5c1850d0482107c6638b07083a54a4662495388ee107c6638cc5160e07744218b83023a143425f92d70ff24af4aeb8c9706fa08cc26f90ba8a6326142988cab05c6258a298c2e50a61179618485e4809b01344a9418f809a063a3f6c04d0fd91b0602686c0959b0134aad487f809a21fa44ac04d1129263e026898e89db01342764871809a21c241ec04d10790c4e02683128173013405c45e3809a178a1b8c04d06e12aee026902a837f01340df4a9d809a2b32320c04d0c8111ae026846a947f013489f49ab809a2aea249c04d092526960268bd68b5f01342d74617809a185a205c04d0815267e0268e3a92570134495446d809a11b24c8c04d20f125f602689aa894701342514967809a2bc20c2c04d030925960268f5292bf01344b2495d809a2dca4a7c04d1a3d1fd602687f4928701344a74941809a3ada497c04d1bd519de02686769133013444c4927809a2572485c04d134923ae026892691b7013449748d9809a264246bc04d1285234e026897c9127013444948c3809a267a456c04d11d512b602684ac806b013401a48a3809a236a44fc04d11b1224602688d690ef01344694723809a1c8a42dc04d1185213e02688ac9027013444f47b5809a1ed23e0c04d112103d602680f48ecb01344274761809a49e23afc04d10ed1b3e02686ce839b01340e6472d809a259a38fc2b511dd1c76026885a8c7f18fc4b7471b8982075ca3892bf27051c5616f896284bf115c12f47138bfe32aa387c2dd05d241ea365c2eb19551aee0268b73003a2c22307d03f20ca41b479f8171194d12160ef82b50b2602ac24287e88c0f22149c645bd92163b02060c04d0b66030443f454783a254d21ddc00d003a0eea20cc00d08310b4612d820b05a114fe02689408a7b182c3048cf88a1f01346a344dda85e086451f8e6285a3082413f82d08833007488243f984fe4dba1ddd12b11450ede11182811c590e6e13f87dc8733049c37295f0872f003c1658d88872b01347b5435d910e098a1a8c2630cb605ca122d5771e9908fe12282c7047e0fd41dd423f848a08fc12b823d226908fe1228f95047e3d9a163c2c7048a2e441a8823f05063caa1a8cb9105063cda163c24517220a0c97b42459722091416382831fed0b1e12282c71d164bc2122c2c7172209141a882831fad0d4616392f1048a0fd489242c98bb6143a163cb91058e0a0c79642c7a13e3dda161c5dd0c1e0a5e43d94e8851b096c3e0820e84bf11546554159867a0562119cccb0b12331a0fdca910b122a320fcd04f207e16ec82641e78aae2a720dbd19d05da41ba0b9c04d0172098a0b8c5430a7a4662088c5a31cf1039e28488130ebe106402e84dc81cb079c1a740bd825602560878aa880e3190c65540519b323224303404d809a01c4028804d811a0132032c621216501461cd839700ca34ac163805080cb01440328d7d07ea3922032c6cb0d7601942e482c90512155c028853b07620e5c1cc839b072a06dc12f8a63058202546968d651a7e49fc2e582d4812b1b2c35d80650b92) (ReplayFast.packedGroup 6 0xeda000c4e509ce093c218842f0002142c1e0424f8fa61ee41db4239847213fc21b4239886e08e45bf82f0847310dc1f4823907d60ebc17884e509ce138c1278d0b07ea0e2c6ef840709aa1a343498cfb0d9e11a4a55424f871613441f4841109420ebc1f5848b07ea08e41f582f10bd61abc35486a309c6377c77194ab049e33fc68185bf25b61a0a1f4c23907d60ebc27484e509c633b41c583f5086e122c67494ab1bbd08e611c838b87d60ebc1f483f51ded0c0669d83de847310dc178830104720fac1d783f51dc63c1474380e90fa61ee41a88d6684730ebc17884e509ce138c40d843706020e2c00688c70472101c20784131bba342c5498093174e134422ac0350c2108e61ef8517047110de1f583af07ea0fcc7894433805639da0afc4cf02be07a40cd43eb9d560f1e75f8e370dfa20342aa8d4928d63b121dbce3706a2358a1d7cd911b520bc46d783f11b46365c69783510f761c1427f8541075e35c41db8d9f078e11e46ee881b1b0e03a62ea80e9086d0f1e17884e70c7a196c2bc8d8a875f36a41d78da31b2e364422b824e875f36441d784511b3e0ede27f82f10bb636bc1f38d9d0d92122c764801d09aa11a43498966875f0ebc697424f849e35da1d7cd971b220d4437e87ad1aee36a2178c46305e210cc1d783b71b223ae422c8dcf1b890ede1d7843308c60f1c17843af876e10cc1d7859907d611541f8887d07ca3bda22ac433075e16641db83eb08aa3c4a1f5c433075e1904178864d1baa0fc46ef43af876e10cc23182f109ca138c6c88ec51d721a041f58eb1010216a43f984cb02da0ebc05084c71b8916a637e864106a23aaa22ac3e710fa3bb21dbc4330b5210cc384845508c636446e280db01ba0eda22ac46305e21fa44a983c788aa113c1e38da31a4e3bf24a9c03105e20fc476c8351250e006a3f4cddf08c636bc01f80db0fd23c140ae925e8fd351ec17847098e120bb417847098c82107c21982f10e123b1475c8e9108b202e472b8ebf0b76095c602470985e2193632686cd9dc60fc476c464d86a24a1c2a24641886616a62a18d488b33118c6d783f11b45150e6ae83f11acd131e02082ef1bf110ce21984c7086a371417882ef050637e223ec41f015a0a1c3664433898e10d426382f10a864d9c2cc82f10a864d9c27f843308fa063c6e8447d88b6151423e86410f5910ce17885430b52116c21946418dfa0d446ab45a99bbe0f9c6e5443385e210cc0358f1a8b3313fc1788dc91da63b8c22d847d0acf0f9c7684543806200ec69944c788c636446c18d7108c600ec178845b1b2e10cc6d4447d89ca138c2458cfa88cf119c02e446388c63b147558ebf1a92232472b446388c60bc401b83f51dc610cc22d84551bbe360c789446387ea3c6a219c01b049f4a1c71b424d849a34dc12c8e10849b093c1268d62878f115422d8dd4870b16645f982a518790bc679182f11c360e141418db4870b0fd476542f185e239b21a8c4e909ce50da178cecb1ada150c774803d09d2139c124804f03ea10cc1e342e38b7632e211ecfab0b9e277a0cfd0bb12a23f020b5c2e305de258a037c1df23e9011e646806f050e011a014c0ad026200a4ad8806e805302b409886f10052288c5a182b3268e2e7a014c11d073a2c1c056813106ea00a41c1935b02d6546477988e10ada1f7451d8c092b0a300a0b5c10503a205ac0cf8f4306720ca45e9419f80c62f84604946d180505ae5358a5f15222a2c260944e80530e745838105023a18f41918349005205ac51d8a6b14be092411e82c105e24c14730416b80c605ac27184e91806103c5fd402986460414699802902d628ea014cf4d047e092c0148f3c82d704145f0962117a500a67a68f45005216ec7a740299e8e15542b38029006e083c7938515135d04c6527813115ba05ac1a88bc31b2a018c11f838116ae04740828f4d1d9a092c7a1819f1e790d460b580ad06a239642d4835118723b9456e435182d602b45278add02620e04af78b5707063144ac28c5682d705ac56e8351066a30e21a8c38302621bc40b5832325fe0d447668bc286a32d5c62b813106a257bc628435195ba1304a3887f9257a0dd4aeb8c2c82d705ac628813106a230e40568a4f15ba076423a8c4d024e0e1427b8caf0ff61cd49d380631786118c4d04385826212fc5ab8add189a049c0568a4f070a315cad780630e122f0a231c70902610d460988477072231420b5c47702632b7409885a92bfe04c42638c3908fa31540568a4f08e2314432087fb0e6a05ac0318bc306a2431c231464198aa11c492d8c5082d7315409884c7187211c462886dd08fa02b452794a5035619045e1816b06a2272c5ab4641898e30e40568a4f070211945ab44c78262131c2d4c41b18a1131e753847d98aa0cf456e413198aa314c0988c39015a293c23e838718ae077c2c4954888fb04c461c8c53015a293c23e84c7105e3142263cb5708fa2b742638c5718a604c461c80ad149e1fa43d380ad149e04c472c8c3918aa232c2598471189e31346fb85eb0bf9131e0988c3918a602b49ed8a4e88fb04c461c8c5506862b72098cc5318aa2b7419e8add0b5231440568a4f26161ff441087fb106204c462a847d1786159426386ab0c9911f66288add18aa0d44231c47922c645ac8b2846308fa3db22d4c0ad149e31549ad840f188a)))) (q (q (ReplayFast.packedGroup 6 0xe6c2d6822d130e0ea454e88ac81f31044014c6f10a5e07ac118835b069208fc8d980f90052005c6e395430cb6411a297c6f106b60d24297802907020a4608e82908a5f08c4292934707c708a411f4037806e00c401e8f2886b7091c014c231047e0d6c1f182870a5e23841c08475023a15b428a8519045a005c014456d847e08c44708381023a0a1c107800b001e08b42908029a61e473c014452f8a96083c1ba800b0ada546411683831c890f8e3788d4b11c254642a580f307290d6e37885250b924d1c1158de7001653dc47042f785ee132c7b042f79eb222f479e42919f3a0916594824481f3234c07c8226823f0a44191837b0d12047c20d847885870cf465e42918646272c08f9250830b13fc73e411f8dde175419194e1268e1724035859d030a202c08f88e52d1e08241f2411f864617540c28939083e007c37785c90b4216342f5806b268e448c4e583870836098c1328e510422081410593b304120b0c2ed852f0b9e059408f88bb094239f41e683e30c8259e453983352d2630f46628c9919760e4c0858fdd28021f243e787850eee0bdc1ad82908c8313dc3fb87c50c824474645945a8c831b9419a8b1528b6199457b94dd14050f8e4eb82df08763eca0c2c3230baa098c1918939070e1bbc2e485d5268e09949d985db0b4201acb3696bf002a014c0c283e301a1175619189cb070e175437794e12246149449c93470b9201ac7d5859d2c3617749d9807d08c60054b4745d58646272c4ef45cd960a0ca463845bf8d1a1a4c36745a983a20cf4ab140cf80c607443d187a70e6a1ca40d780cf0281169641d82111de51666085802084d745ec1359172870b0e144898a408acf0474022449b81262ac2220c5210bb22234117411b80864ecc1c3811a8597126c93a8e450ce504d62868889055625aa05bce9f026a02da163c1df1ba501ae165806b05060b1c1a58264859701ac20f950929d2167cad88283031a060c4cf42c7ab625aaca74407ba5862372035d5b10dde107c2e485a100d601f463e807b2a1201544a740e79e722aa40878aca80d70a0c20f86ef0b92106c32d84752b62149416395091d6a08fc05896e906461684b30863d0b620234165838309be27bc71a80e700d648c2165c5671e4a0e147c08bbd13e632bc0d28b7a858f1bbc2e485a12cc2448c163819927490b1e1c0865b08ea0e1c04f809906461bbc2e485a12cc2538429295b1083e007c046841b09aa0d3c43782cb002e16cc22088e3129e01ec16342cb870e135404f80991d6a3e4411f8d4500460b2c60088fb11c501ee029807a8af3197c498862f13f1159e6ca89da858f0b1c5da8b948a872284717450b850a0dec0cb8d2b01a113a66ac838889cf248c876402f805e2bea272cf8521b9138e8ba84d1897e132455044cb85d21b2a248ccdf05522a7a186d12d2dc10b6615986dd00c60d143a69494840f429c15791828407081c6a040f3861a132c2ee92f504060b6446c80f30266220a16cc69901a20df418685dd25ea1a6495a82d9003a104c46e430d89961a6434a85dd09220df416c9523003a134418684e289a30df434c9523092213441428e9501a113462ee837d05b2003c265854b04fe083ca1782630406177434a854b06fa17341c1838709961a3c44383150a6610c42d284d10d75138e4b380d089a3141c0f844cb86fa36ea263cabf066e2ac2248c37d0bba0e1caa04463910e08aa22cc0a9190d113620f801f10f5071e14381c71109000600094f4889300043a540c78002031a21bc001100906be00081ae886b00043aa44318d2a1a3c367442f84ca098444989c687d70fac4ec90d087d700f401c906287d3418c83383e720dd0f964888d88878f1b9c42843b7a6de02ea1d7c06f19890bf62ab82fc87170e2c4568260871753fcb5281cd010a42b21a8c88d13210bc60f983091231093e95a8a98849b3fb45bc91be84730d3413241ad8aaa44820d1c5bb217503a6370955319f9038618489f88003000475581ad000237fc76f81a3047203a46e4803f086a3b64a7e80e108923b4a074c0011dbe068c0748ed30d9a000411c818f0ace3b8a0d1c0011a9d03a622894571081038629d803107821eb43e8823909ca139c7998e5f086203846e34001800203a472f8f051aae0d4437e880d2d823c02074c3c7034603a417885db0472184c32d8ea3076e358c3df8719049a05546938dda849b08e411891390499068e07482f10bb614ec2aa8e370dfa203430981a30c7a196c2b5824d1bea54fc6a141ad850608e20d1c23905e2184c89c863d046215aa074c0e904723c6c03583f1031e3c32074c2f10a96145c2ed82391c6e1bf43d681a31c2a381c0d68ef701024aac95c80e90922102422b871d1bbe03740c393bc835b08e417883e50cb23c4a0d1c2f104720f9c1f880e90cb23bb2074ce370dfa20343d687bf0e321554178854b04721ab40d181ad0d46063c705803d1c0e150ca9f82512ace390a000c001049e03a46e2424f849e51343e987b900020e2a127c00104720bc40748dc5089a196475c40e98002093c07487d30f720e2e1a88d48849f03fc73980ef0472371c6e2400180021124228838b049e03a21c5c38b075e0fa41a886fd0aaa20346ef87e31b7d0fa611c803f086a51a473f43af8472376c21a8f0c871708e469984351ab9000600087ad0dfa) (q (ReplayFast.packedGroup 6 0x304423b81ed1692016433347499cf60cd4279839d00b21d22428c8511a7123ee99e92bf2265237e00580150446226a469c1ab27b90c365ad830d2191232e9228c33055229c2463c01128d11c8e1698723147d230e81d83f52411150ea1782750a8522f620f897b020a39a204acf390129223620f8b0f020a2e2a43fc64d255d0a36146800b224d21ee32d89e6904f1c9c4f447e183ba4d5c3a7d2bf2bad14c648689e88a371d3c06593d52b3d0e967a680cb1f850bae29883a505d6146a2feccab027e3eba05ecf39017913960e9809309c917b64b581308a5f39ac710405990f60e1c43f852f111a016426185ed083613ba2f6c47709c311c44f84059911a14bc43f8c0915962fb451d81db08ee07b469888bd083630142c48485104e163c2c881db1aea1e8c3f08735121e11c45ff84e10bfa4e9ca6f85390bda016245ec88d0a5e106c023488d870221ea443c33d03d922162fa86012a2921fe20e852e90fb11dc0f6487b90ce2f3c5a184c91811219e4f98867098a300c43384c5159611c45ff812708ee0e0c0f68bed0dbe57c2433c9f3168e11dc4f98b47155207b45a18f39067a17fc20e841b08e2285c5a48d8f16892146a1093a090371b5c6f9948090171d3c0d588b88d1b06ac3a744d98d1a13623dec3bf12b20bb48034437906210da03cc61f00f11ab635689de8a5314a479a87bd1f5120160c982848fe75a1c49d47b983c6078454146818dce1ee22a7c54f0d011d4e1a589688ba71b6c2e946078c9e181a01ec1f70ea500be01e802e872f00741cb47ed83b62622235c1c308d51c8e20f872288db177c2364131815a04c23f4c04717291f8e1a691868fab438c3ee44ed83fa13b23e9c1eb23651a064f689908c6f0cd446f43d386460f4a0e0c9430381179e47e8e928927124c396456783861fb2235c1b308d50da647f831506d1146e17082ed20810e96655896305be14c20f6cad3074a301c085835b070207b21d2c38303db179c6098bf70c6e305c37183a51e2a0aac34081ed17962d2c2b38e27011a0df45f389df0a360544b3b43a597ee18dc1d28ad303b6305c60d87d1180d0e965fb83871696075431b8c170dc60e943d387d3148a232c2628c068fa7179c20e8c128fa3162426186e59d8632b231bc5e70836304a2f3c63716961b9460d94730c6e179a372c37d17ce18dc5a5815109e61b9422e84bf0a361dca372c38317ee1b9420f8a450c6e2d2c1be830717cd1f3e25e94748d03305c5fb8f150556210c5e54637870e306c31b837b17cd18de9cc8c068c631b5cb2b45e786fa146c1ad456798362d2c2f3841d0acd179e60b8bf727b629122b3cbf71836304cad08ad28a372b4c0828b4a858b4abc01f8cea830f370406981a7014e02943ea8363299e09bc162942c813f027c0c3887e859b0b344de43bd8e4e0ef2285c335066e2ce2272c58912e1106617682eb209d0c6e9da8335066e2cd218cca29176214745ae4117957e0cd45c6403f802200fc08b8197088d0c3e26f84468457146c20c905521b90606115828481f328d45ef82b517c9004600880f9008600fc142811d0a160dec0c081970312034477f830f05260732115d27101a10046008803f008603e400785210c6e3bbc18d82250a16159a008d11b0f9e0c64005800d007e010c07c800f1dde149c115801113be1a02008c03f0086003c7778527050a219c2a685e70022003449d8d831e0e03445d483e08633010c123803f050a1f3c07c801122360c6431785cf2c3611dc74f95b104e609dc31880251b260cd45ef8a3709ca004c2779399008d0c6688d87cf13be18c2115c22b126a361403e83191d3e055a07cc0f90fa2446c1a9477799fe0ad466240f9808600fc142877700861f44006800b1c6603e42c0853e81f304743bb804304c20a4c00580f88fa31ddc3e7c04304c9139620c8f57019613941708fca8eef446c3bb47bb968e2d145db8b4c8eef0d3c3bb47b98c16459a3bbcfab0c611d56421850a8c6300fc3404037806e18c47ad802b1f9d167e2d1859f0b4235a4b38474d827207323a5c47506ad1d266088e9d17e9008609380208e47168c2d0958e8e132f743018bd28a8f041409286210582570c2a347058cca1d2499d46cd82a2518a08dc0bb2a1503c607885db02351b2608e83871bd11abe2e0872b13d11ab60dc8faa8d530474286818e8a07140c0f946a38c220a422bbc6a30aee032c7fe82e51f991a8e4bc8f588d2b248428682b5134d1a4e0e3926e8d03360c805464d830206240e6403b807a3f7a01cc03b00723baa320d00b258a31d22f4c463047d17564ef89691f5515b672c931310ba1c4a2a0c65d1d650da636783690e4514be9aa8c150986300a24ac98106ad10661758bfc825f04bc8d743f995aa1624568439b9192478a0c7d081211a41cc7a1908b031e1ebc38090612d82420a180c4191e2d063e2a083c1031e32ac84083f507ce0fc47db9085211202044638e01006a13fc8418f43211641842dd8cc1196e38841fe8300831f17ac840823712aa0fd41f38fb7031e42121adc611251e047465542918c0632aa074c107097603a207cc47511b500a6118802911c20d24a8c824706ea00ca014c23f005208c43788db306b6221c1c1837525c2125414887dd0752230c2f480f885230fe46a540f9870203e4148435b846200a411f822926de) (ReplayFast.packedGroup 6 0xe5e13989b0871b24646e6822a86ff0474486435f895e0a6a192c35f15620c94556435f866a0ca45b24117898e0cf408b43198b1212f454442d18216598a138c609038e1d7a0d7d06f20d60fc483141a5807e227a01cc0392089061e5a082a5143d054e0558c86829f0674264830c828712f42648318819f0aac2f6404980920e1c0674049963e012c6628a8b0eee01246518d03138627140bd884d0f4a20843cf87930f4e1ca433286e303be162428e897f195a18042fa858f0b22061c3a8808f0ede09bc1b1835f034a0b9c6f840cf82f62a2c025804919462e743bb8093198a2a2c9ca87a70e8e05440ef8175020a2c7a062c89708610126025817b151633143718777163e0cd4024879f0ee2031409892dd04ce02a43d38747071a053c5ce811d020a063c1be8d03090233ec4d8815302860d2c09380cf1805054e5ce817b009633143718a8b0eee0cd402487a70e8e340c2408cfb253e52e20a7c17b1516012c66286e30eee2c7c19a8049018a04c43d2882106fe147468140c582f6012c6628a8b163e0cd4062848519d1031658f804b198a03140a1812702f62a2c05f85ad11da300c139948c818b03140a1c47519e9031658f8c81024a05ec0258cc50dc62a2c3bb833500921e8c3c694c904220dec5ce811d0c6e0414031818f18060b44130404b8d3e11dc1ce8b07070220b40bd847502a6012c5cc812726161fec39a873116864c2c3fb87710ff61e341ce8b07069a03145b4832902825322025c47707020e74583882d0d3e11d40a9811d020a012a0a0c21104c50316a248ef3026208442ca82ad1075012e0bd86e1073a2c1c0258323069a13c41cc8bfe809705041ce8b0726161fec3fc87fd0e6a4af439380c500962ffc0938143029e032c0d7414fa8fe0e0c60440c5834e06ac062814282830e74583814f0262512473a930b0ff61fe43fe8735257a1c9c0a18141035e069c062c0c502e90506065817502a20dd40a041af812613ea0a7c231031e1b841ce8b070c7a0e4c2ca82ad0152072c3ba882510764b740d785c309d615d429b8557072e37840a7815104e215ac380876a872f0ca463f41af91c20ab42ca883b04221f1c07987c711c209ac12e4153823a0e74583817b173a041435c818f1d9a0ca46018c81289204c45b585950b4a04745ce839d160e041435c818f1d9a300c1948c81289204c405483930c5e33d40938775035e05440a98ca319f60e5c4708e4f1fd6535235cc105069a0e64601414198da041419481250282063c1a68be08d3f05ec23b83811516288c1c18a9109821b841ce8b070fc20dd453543bd9f7a4b621ccc923077905ee0bd838307310ef60318f3e873305ec34f8b9f1a0e1ae423b895282f70e64663817b073e0ef459046cd897e1eaa0bdc17b198e1b341c18d068d9b25540bd8cc70d3e2e7c1c195ef1a0e1ae667f837528da32920bdc9350d3e2e7c1cc8a8d164205ec68287970d9a1714683417b964205ec67b869f0d722e7a0bdc47502f6255633f89538d3e2614308811d134e32aa0bdc4751a0a1b7c1cc8a8d0d3e2e7c68389a706fa05ec65247978d3e105a366cb210d3e2e7c1a58c8304d21e5a34fcb2107322a343668cff070e341c1c08cc70d3e341423895c719ed1a7e34f86cd87021b34663479786fa32921ccc399070210741cc8cc7164233fc366d5a10d990e6659083990f2e0cd4663479787322c84766833d0f2d24d619a8b2087332e7c5908399198e107467f83832c1a341a1cccb21126a33dc5cf839908ee1ae46824399926a33dc5cf8b21073233fa49acb9f08e2555467f4797873e531c6824417823a269c0c743bd882e0ef45cf8a8d00c60cfc15781df070e50ac6834417951a018c19f81ab024e33dc20b847119fd0ef6546809307791b361c38d06877b0cfc54682af03be0ef454682af00c6034a34fc47719fd09a60a8833503aa0494160826907461a7434f87970d99248e0148046922710c41c4490fa49226f2486d28f017a32aa16dc30905b5059e0b383de91fb2dd470c46a38cfe1a8a416ce4d158a27523ddc11d1242063a3a4c1ef256510360dd92b9088d020e041808b08191c2615685ec84d7152c7ba41bb83762dbc135432d865a0e0405e432d88ee0e044f7839f06920c8c20f865b19561c2423a806b09be1d241968fc08e931d2436b841f0f7627f48bb8aa88f773b543dd474995aa0164adf47238e46228a1cfc39f15a2301417a8bd9024a0ca4b0c8c110e92290c0ec810b066221f217ac39f180a180c568810b0e92290c0ec88fd17ea1b64a4883350f461e1417a82bf105a07b41ab964525063032416c477105923f641681ef256e1d245688c05073e290c0ec81ed0da659146068471105b0e7c6028ad1182236e440187a929222fd4b05837517c90e7e60c837d00b230641c38b4917ca20b408e8ad1180a041c5fa8335031e0d5c9978c110e92290c1cf80c7024e11cc606439f905a2fd45688c0518320e1c5a481070e92290c0ec8be5073e4cf2416c38318311d2673d874917ea23f460c890d169207444878913182211dc1ba81ed17ca20b438249138e922fd4487890d169223f460c8e7b06ea2f94a3c96bd17b251140f6490f921a2d2447e8c1909821074608490d8e920e045fa48fd8e920e0c5fa4749980a39ec3a48c1108ee07b447e83870cd2306247ece7b0e92))) (q (ReplayFast.packedGroup 6 0x47419180df06fa0c944ef925104824d0c097824f20b6591c471424f8266037c19292510646277c26e9343025e09041be8387023a107454d8927063a017c127432582660c8c4b4841306c61a44250837d02660e1c19180df083a107c1928c770c6a3eac9a1826510a65a1c3f988a904fe18a467c8585079a100c9968135055623ec19a8ad888070c9446887f70f8a1b8428685cd27461dca1b1c13306460f1a099c4130265052e1ed83dd0a2e42da099c14b24e204cc1b180df083e0e1c1be84950806139c37384d70a1e18bc07a892f085a3804b38848b001a3c74142820f2cf60a1c05691cf1e91139e1b1849501be263c26bce9d01be1a1224ac37d070e052c099836301be1284216905b01ea1acc24a840320160a0c3ee414b81be0d8c1c3814b0ebe04349ac8b9b0a1a0fa20a5c0df0296263c0998363083e135c25b804689af0d8c74e838706fa04cc06f841f09ae326c5c58b0f2bae4af43fc86b1008d135e1b18e9d02660df41c3840301be107446692d7054e1fe495e84d715622bd431280ac89af037c1c383630dc23a74715850d09e211d45c2440381be1074466841f073e219c96b8e9d0ff22f7c5a08ac9257a575a0a5c387200e052c5cd818f05060bbc2734133826602e496a414ba3c6471c1f391d2826749c406f836301720e1c0a5938d0265052e21684a11d3a1aa2099c0b9070e0d8c06f841f026612841be814b0916105c08e86a9046e4d6415580ac82970f3406f841d119a0f7478e818f1d3a052c44681052a72519c5c0413381722c9c805412f826604ba1b1c38701be107420f869f023a0b4405c837d09ae100c1b18f4f04ae42fa201c39f0e4a2fca1b1c41d070e0b4408e8cab01be135c23e86050d3e0df405c836317e6100c13f824488070e1c06f841d05a21a7c05c837d09ae11f408e8cab0c0a0d8c5c488cd1932189439f87c50e861cd420f8cdd0b6a2c345b6850f1c5a4dbc1848cbb08060f341f3895905064382201d54f08050d8e06f841d083e2db4143867f0e4a2cbc5d88ca9098a1b1caeb81510d3a1a8439f87930f8a0d8c133857526de162c67788150ed209bc414807308051c9637182b1168e219c8da44d7870e107406f837d05a2047420f84d720de33140bd8ca3173a1b8c36341c18382475226bc3870e4a0b4426b8f4907d11a7e08e818f05a30b444e04685870e1aa21d0c3352aa904e61d0868481fb41bc86d82e922d9037e09c841d01fa0dd48bf80de8b7316e434f813f20c6426c84c909111923ee234fd333031e07ac8dd802d29f116e6439804f0b7204fc80283f5239116e685183f51f7507ae999931d175e16ec49b40df8d3e03f42dc8283253a07ac06f8e1f03fa3a243598381070610743e988130412147c4458e7113051a7e07e85b905063a7c1ba8e890da20e041c1876b0272107413193d300b21ddc7f945b981fa0dd474486b50da20e041c1876b0272107413281b100b23fcc34f85b911361dde1938bc51c56439a2dcc0fd04ca1a7c3b5841d07020e0c02c8139083e0e7c3bb832709be16e234fc03f0d3d1dde07e8e890d6a04e40ff8383070206c4437841d06ea33346c440fd870603f41c181390c221dac1c0838302720dfa3b5c23f046204e40f5841d0ed63a2464787dd0d6a1acc1418e9f1c3e037c94e87d3063a26ac28f83811ce24f0462e476b883a1ddc3b58383013a2f223bbc23f046204e41aa831103d6107470f80df253a22b463e89ab0a3e39c41c080d10edf135c4ca84de8ed7027420e838309be0a0c47e413983d6107495b94c7027208fc3e9838105060e0c5e484df11f904e699194c722361bc420981eb256e195423a8139083a0e0405e8fa310d11d9646785c08ebf12840dd46b98b12339a34fc09b008918e648e89070a460e4231bc9511e95180669d89e707b647546d241b1812e02cc94d81b08beb07940ae809d037a066a2dcd1d922d216ec8ed4139925e250c1ef81390ec9001e00390ff0b7247aa275c35700f911be2378478890722a4a0989a488db00fc4884461a4ca34a2198c33716310b867e982ed05c2417a13cc84f2765073e01f811d023251a41c380eb033a073c13c9689024e2be419185cf1d7509e60e7803f095e239400f8278839f239401f8331039e394420780c0866304741c3819d26261b4c257810b066259145318ddd2d110516085815708c206740a2931300be45342b6818f06a613ac1c38051061a042c21886392d12049cb2280c72d710516230819d02161b9c0a2860b0c12196c328818f1d76055c00f847710d2250c2414145828a238a230c67f0216180c65586a3098642ec23695f71ca2131c3ef960b08c2109424283f50ca2195ca6a886912563f02236c10b0b49051623695f708e20512236c42510ba396472d84c70bea06720a2c4432d12109472c8e5b0c020e1c0a2830d0c3211b44d9832311f23aea300c4af10ba39640ce85a588ee1a8a0a2ce5902ae0e1c68786eb061a1b3c02f84c50bea57dc1c3805110ba396c23996890886049c2d2814506463aec2e781b30386159c6fb88768b4b0e1c18685a50e6517d61c38051061a396425d84f71cb20e1c18684bb1cb61fe42d2d2bd2bae13ae1be8484898f12e430195911b7112be01f94fc890b232c6158fa11196326a240d14b1fc60fd48a842a1854243ca1ccc2e905ba41f2148c10b0521) (q (ReplayFast.packedGroup 6 0x135424591cd046218f406182ed216a3d3c7e2909b2146113c2dc8570822b006474f8e1f004e015c0f288430f6a05740598007010e1acc04a841d083e037c37c80f701f6225410490071cfa53f41df82ed12b103ee04a841d1356089c23a851f0b9e110c0978e7c81ef107c06f800700ae057401380191d3e0c7c1318fab200e1f2c2458d83013708dc023931c810f001c02b815d00323a7c06f81c9010e026c07b823d200d03de00382628137006474f8007010e0c7402b815d0392210c0f28e1f01be204c9a29251200d021e02b815d039202cc00c8e1f1d3e1ed423680190f7a001e04d805702ba072406f80870172210c0f280270032107c6c1800705b64462003c02701be021c04d801900ae057420e8d83039202e4191841f018608fc1cf87e904aa0efc5c3810d12b2116c2dd80068137037c043865d131d021e043805702ba02cc00c8843012a037c20e841f012e045442780f6812f145c2a5968e810f006470f8e9f00ae2b344218095083e58bcb3d86150d7e1adc02b80191c3e3a7c566884303ca037c20f850f01720d44190837b2cf61adc0438285041e003c4ae408b820a2d0202bc027012a107426f40278032034401380571ce2057202bc01900ae025cb43809b011603ec06f80950712104c0a58475150d03ee06f898f13be402a045c027011604ba04dc0570a9a025e02b80270032025406f841d083e152c1428f0703620e242c08e95013609941308115012e4a8204dc01900ae152c14280df012a13a40d88f070b025a1420f809b06ae0d3c4498a39080e15f204dc09501be13a474f823d2015015e02b809b0a4203de04a8614813703dc74a808b00ae148401380191c3e3a7c04a80df013633e405c80fb04fa0f2433d8c9504c9026e07b8e950116015c013809501be107420f81350a1e263c0ff822504fa19ec04d41ff81be015c07b808b026a263c287852100323a7c55c832106de38f429f41358032037c09a8fab2015066e9dc838882df4abc1754135804e006474f89d1063e08941b2827c81ef015c2908019050a037c04a838901ee26c41e480271d3e185407d820f001a04be20983de81f702e48a740f780ae0064142802707c2003478e820f01ee02e407d80b91c3e025406f812f1262325207dc0df012a0e2474f841d083e1be41ae900b131a494207bc0951c7e015e01380192d0a387c04a80df0a66015c2ed8da51d2a3e9a02bc02700323a7c04a80df083a107c08e8057050a13a478381b10b020bac287898f0642026e2a0853f012f101c2d74057823a5a142998e1f012a037c20e805704fe0e2433a95e3295e040404d80f722d1015e70f809501be02e413f82cd0711009e00c809501be107420f802701a23cbc4a140278032034402b8019012e09ec14282091c3e2c94b42813507b253541e480fb004d04d600c8527012e09ec33c8e1f164a0dec1428ee1012a107420f80df12861be42bd8035025f026c22340f7a32e0bb4835409b81be107420f8b2d11c602b40bd847d055614345c188611985025e00c8e1f1d3e025406f838903ca0574566819b016612bc4c940578a2e006404a80df00ae4b3c3aa882280af145c00c809501be17d4411820f0712003c00585270a2e147c00c8e1f1d3e09ec5928607287e0b5a00cc09501be107406d80dd013a06941c48281025e145c293852b0cf21a4c2e3888300ae05bc0808019012e026c7d5818f117a45a204dcb27012f088c00cc095013a037c1c4828101b6037409785270a2e1a4c29586790b8e220c02b8097013621bc46c83670032362202bc0df012a0e2420e84db212a0c4c02b80f6825f0a0406f8095013a0e2420e813509b642540b4821711b204bc94f8413116504d6140828301be025404e838901b6037420f816f255604d41118abb003207fc19081bb2d4a148a111c0df0b0d006604a809d083a037c1c4828102de040414180db01ba025c04d808d083e21bc55d88d91a8a053447b8223043e006431e832311fa3f54894416f82d2085c4d888d9025e0f2209ac2832556027406d80dd034a21a471a82e918e904ce8848b0c819f2f240b740b78506111a04ac0cf012a105c06f8357016e04ca067c0cf082e04cc20f8134819f025420b80df06ae0d4c09980f3019d105e099865b012905be1688e9d0a19033e327816f043204bc70e40b78862509c35a86bd09da10ba04ac417070e02dc06f80cf13be025220bc387019e02dc06f89df0807037c20e824f8d3e1aa49ac84a12225025606f841f023a105c3548047031e0ac404a4135882658fa067c0b701be10741c381330c16182408e80cf038e093c0c788bd0269093e09986090c16033c0e380b701be03cc0a4cfab0d86586c2ad83d2826b1a141c8869e819f04cc3288431026502de1c3813301be10749a1824f016e1b9c305853d023a098c209814910e21e6c07a866d0cde136411080cf12ae103409a8868829304cc05b934304c614f40798149025e5afa0a4c133016e14f4b34841f0806093c20992bb0c12098c132846b070e1d8400a82830291033e09980b7070e047429e80df083e1a140c78417019e25820a4c41d1c3e05244c9446b88d6393c22180170ec1100e23a80b7849e4d0c099841d04ca152c1b180b70c26176cb654363883a11e2127c133049e175c132854b0c250c96141900a849f1944099c133070e) (ReplayFast.packedGroup 6 0x147574025800a0092291c01f112d055e00281568a1f001453144ed800a3962275c0052db113a6002950889cf0014b4444dd800a396a26dc0052bed136600296d089af001498944a3800a55aa24fc0051b79125600f866a891b007c43740a1800a0282241c005247907c600281f088fb0014504446f800a2842236c005149511ae0028a3c88d3001450b445d800a28da22ac00514e1110e0028a6e885f00145344423800a29d220fc00514d910760028a34882f00145014413803e14ca201c00514310fbe0028a4887b3001452c43d7800a29321eac00514a50f2e0028a068733001453b436f800a28521b2c00515210d8e0028a8e86bb001453c4351800a2a521a0c00515010cb60028a40863f00144fe4315800a2942189c00513fd0b6e0028a56859b001450742c3800a282a155c00514010a860028a12851b0014523427d800a299a13dc005154d08f60028a5c8457001450f4227800a28aa112c0051439088e00289fa842f001450d420d800a28b20ffc005145107f60028aa483d7001452a41e5800a28120e4c00514f507160028a7e836f001454141b1800a28920d2c0051441066e0028a2e82eb00142114173800a2a820b0c005152d05760028a8482b70014506413f800a29f209ac65b10c6184200fc005003d008e3178022825f04145d14123866a0b0a090d6a7187d04564a68399054103ee452852e8087010ca3440df8b620e0c1c0811d0659033e06f8699019d037e06f8e2100d639ac3749347070e0a0c130841f2a12448c8ad841f1b7a48ec17840f7a24617a206fc383083e1ba49a3806b070e5424891846309d5037620f83830709036e199833703d9033e067806b0dd2388468685a11cd61032067c383019e01ac1ab40cf883e0e1ca84807d0dd2467c347934708c5030e10182648183075445a885107de4f9205cc889160e0ca463940b5891a00d2059c273094502b6a79942709d9027612d828c8137024ca0d409791ca030204ac8e508dd021e09081230e0d015e0498174808b082410582190a8500b692d87f910321fec418833d0bf2538c2dd892c804f041406340198f8e38e2003ca2712dd001600286bd012a037c00c802d012e001c02b803f0089001e06f8005005a1b0c04a819b0032026c10680050c5e025c01686bd012a037c022808701be3eac003850f012e00b4013818e8137037c0028087012e00b400c86bd012a44e44a34097810e006400286c30d6a025404b890b0a9618bc1e54097805a0b1404380050d861ad406f80570c5e143c7d588a311fe07140c793b902c222f498e4057805a021c00286c301be0d5c4ef8057031e4ee445e8402805b021c01680050d861af435a80df083e030c0f2809d02ba210c74f8e1f016602d44c8823f073e001c8e6809708da0dec2f186ad046e07aa04bc087000a037c04b83d5131d025e0f280871086001435a86bd013a387c4c880df07a6107c0ae80b501663a7c00c802d012e00fc04d409783fa0f5c0ad4087800a1af435a841d000e02e40b9835d010e079404e815d1086387c05a8813136e2a6a043c087000a1af435a800701720d7400c81730416178418a88eb19f2354a043c0190506006400286bd012a037c4a34045822603b464a4019800a1b0c35e80df003210bc44a4019800a1b0c35e8045010e00d404a80df008a001404385d700321f7420f839f083a17ac466861913be07b422e92631ba620dc5a0887517e5011601680050d861af435a80df03ca02740ae88431d3e387cb428285016602d44c8837b1a5603440cb804502b6178c3569006810f153400286c3012a037c20e841f012e18bc2878fab0fba18e444e882307124ee4043409781be107446680050d86186404a841f06ae277c3ee8057073e07b49dc80871ab208ac5b683ad0b79021e06f8dcf071a22f40c7402d812a037c20e802d01b6037404e81a5010e025c056826513be033c0c740ad850600b204bc087000a1b0c35e86b5012a037c4c78357121610ba043c005005a036c06e862d0bbe257a016c0050d86025406f802d1086066a02bc0df012a0e22016c00508d20d8c0038e1f1d3e001435e86b5012a037c317850f253e00b41318895136e1ed464a402d800e037c002862f0a1e1ad4241929f0c5a177c7d5802d1d92401a016c18f01be17d4013c8bd1fa5001e04a80070009006636186bd0ca60d5c974842e800f1b0c35e8454800b025400c805702ba210c0598005012e4a5400c8027000a387cb42805702ba02cc4218097012a107426a8e450c4619cc097849e800b001c02b815d0166006470f8e9f0f6a210c0f28027012a037c20e841f0186021c35986f901ee03ec11891cd09aa04542458d83000a08dc0f5817a800b025420e841f01be006474f8e1f004e015c07b81151b0613541e68211159a00147a481b7015a05ec119910b0b122c6a002c095083a00640138057022a360c26a848b239a05b40028cab005a482c91785fd015d00b601688c31ad60d0446483f523d9001604a841d0032009c08a8d8309aa122c002802d1756134c1a088c907ea273a016c09501be107c056817b055608ca002c095083a00640138057022a360c26a848b02da030c09a90bf2072134c7d6802d027e001209ac007012a107420f80df010e1be400c8e9f1c3e009c02b81e510861ed40ae80b30d6603dc07d81151b06))))) (q (q (q (ReplayFast.packedGroup 6 0x45bc00140a3870e184203ac07300d2000c0cc8193050201d41a580a326de3f440ba40a389ba0514276407580060e1c3088075050601cc101407580060a0c118807300d2060c0cc8193031a1d1439785bb06a6357c1f8838b029d01ce1c0800280d3000c1c080690822106ca70806b00060e1c0c181990326063404683230c223b3c36081bb081a020446e852712861c7436880a30cea0eba034c003070e06640c9806908ee196c7678049009623bc1198439232901a60018183033206340dd80811c0201a420784710a0a15fc46e840d12fa1b3c249885b0a3e1ac431d82831dae45ba034c003033206ec0ba8409129e14f423c405f84c201ac2088d730b720d4a001c05f018a08c45cd82830006033c0358611083616c45e484df035e464c0d190d68007017c0628b9b05060a04061936f04c204a423f828705024dbc14180c504c204a402f8b9b1b62000c1f8812d21ad000e046828105062e6c062823100be09840948db11af20f9c1f881750e06000c8a4914725ce020433b40038bd60d841f581f50eae1da41f883230aea09bc136800300ea01cc1c7860f029a4a4c034813d027611220a6ce091ee504a65cd828300be0314118849f0252378c474830b0a4e2a6495c8da11af22ee2061c283018a127c27480c304c23d047b141298462127c8bd90db1af2165c18582608187030c141805f17360314274826102520d1c1a582f105020e244d8805f1a764aac70481ba82530984117887b03e5030e5cd828300be0314274838306fa0984061966d045e3d8c2ae891303e5030e14180c500be2e6c13083830696080c18880c305e2380421840c383760fa434c812880bf031414182810186033c1be814d00be3d8c130405f81860e0c067828105062e6c062814d061a0df4242817100be0d4c26e81bf062209820dfc30d020a249c48981451abe1d143978f3307e2412a0b8c32306961374287810505820494134907d20f6031c2dd8340829b0e0c6b9813588ee04d2061c14d0506031424f80c306ea0d1c1698b9b1bd2357a0a6c0c501860d1c141849f06ea0b4c5cd82311bd238943a283f10e5e1cf488782e3037e412a061c0c505060534061808d04c23f4423b821902e105f63fa894b2571030e0628b9b05060a041c480c3136242540be81010b6208c48d88411258a053a061c38906ce03141418281093e13a406182611bc604d448740c3818a0a0c03580c2837f068c88882e721c9068e43282ef2425053e71a886910ca47a490683e7242105360628283050213a404683230712053c130817d00d6448c73580c329fe06fc4d883730da204040a6805104a2068c34095a927020a5a128c25116fa507c6704251971e2d8c6bd819a834701440d182512b520a5e7538b8c84a307fc5c48d7b16b9068e440870b19a905f6191813509ba0c340ce960d09b5053e04681a308e60c8c10194ff136213740a7830d033a135c08286d32cba05f4362864719ad068e03586f282e30c8c37984e7029e0c34b2c84dc825b13fc0ba40c5825a031427f84df0502033c1c18157026b4dbc0ba412d818a2e6c141812d026a05c41f581f51c1236847bc89f513d635e42b98596826b0a0c5cd903f025a031424f84e91eaa434409a845b034504d686890db21b214dc42087ad0f5e49843808e0921ba0b9c8668dfd218a0bf410a8d3d1d5a0ea41d5837505f616c4143840a825b0314141812d026a068e70490dc826b2e6c141812d207e127c274823f05ce37f4866412d85062e6c0628e091ef209444fa40c58506127c5cd8135018a04b487d865d00d60a5c1a482d303450a5e24f8389085a189497e851f0cde4aac44888e3008e06ea096c357026a2e6c141849f09d20eac1c1812d034637f411f837e8347411c281839e825b13a49a380f706fd03161ba837d026a2e6c141835700d63ffc1a78323179223f409682f501ce3b3c0d187b0803f007c14b4097803e0312022c01f0089025600f8094800b001404b4271803e09c20a9c00502a51b1e00288448c03007c30041cf800a073a0c3c005030d12160028484828b00140a2414f800a053a0a1c00502851b0e002882c8093001402446c1800a463235dc0050f75012e002804a8d6f00143dc46b5800a215a07cc00501f11ac6002958e8adb00142b64695800a1a52268c00509a10b2e00f82ca870b00141c24459800a1162248c00509210e2e002838a83f700140fd46a1800a1aea028c00500a1044600281108d3b00147294693803e37ea1acc00506b11a4600f88f68d0b00145194681800a59e233cc01f0d810c36002830c89df00142774675800a321a339c005122919b600287f08cd700144944653803e3512327c01f127518e6002883c8c6b001475d462d803e246a312c01f123d188e0028e508c3300144b94607800a3932302c005234117f600291a289c7001427145f5803e1a022f4c01f20ed179e00285e68bc700144da45e1800a44f22efc00522990676002819c8baf001453045cf800a399a2e6c0051a31171e00292f28b7b001482445b9800a36da2dac0051f0116be0028c26846b001411a458b803e375a2c3c0051d2d160600f896c8afb00146ca457b800a2a8a280c0050a0115c600289ac8a9b00144bb4543800a24822a0c00510d514fe002885c8a7b007c45f43b9800a0ee2299c0051e29004e00f80128a57) (ReplayFast.packedGroup 6 0xa6002857b0da617e401382a708aa19940a8846f1c0a05ea013c46d0cca054418986d30bf238140984023800a15ec36982b3054a356c0e98c33060a05ea007c00f004600ec0ab4023801e008c014838706f6009a014cb3b16820aa42344027800a07b401180690bf2277c2da8357004e56ac1c2402780d20154332838f000a07b42fc841500b2462422e8bc1121224145e88beb0d12166c03b80288047003c1c183811552008c20d8b46804700140f6833d2b662d32007c00503da003c039838326b60dd401180270bf2022c3698acf178a0cf40828edd0d12302a045c00503da5af47f74027800a07b456a828d13ba2fa43c7802717ba049c3448c0e80e7003c0b6857d021e01cc433857d02da00140f685b513be199c3544073800a0d6a007c005001e0d5a034cbf9179a0aa4146405597be2efc154841c80532404235400f800a05b41c18029001e2b52014c375070605b40028029001e2b1a014c00503da1b4c2fc80230052041418f8059012621e2014c00503da008c02c8704804707440e9831e801f04141ad4005800a003c0ab802900aa008c1c1935b0b9a0dd42e3946d0c09008e002800f02ae00a42e78055020a0c8c1a48685004617ac1c183750b9a051c3024023800a003c0ab8381023a008a02ac005001e055c014803b873e0e0459d82ad08d1008e002800f02ae00a42e783830b9a0a44025400f801e0c8c002865b00460e0401488e1009602f408e8cab0c0611dc23a838315aa2d3460a8bd519f9008e00780050cba196c191847708ea009431180470216008c14884ef070e00ec0948099239e4cac687873513721a6a01dc39f00ea00ec7ec80c280470014023800f069e009423b865d0cb60044a7e811d0046360c4ce8189070e112c5d6854f09de095c3308603073e3634061403b97de0ad4235400f8076003c02a8035052a01cc034935b022101ce9a98805023901a601d800f0ca2195c46a80350b4e0014012804702161604277818f013e0ce419a84f32c16131c23a8bef01f21094213837b295e2fc202ac8a1001e00ec00285f5047e01541c0837526b63bcc02580bd023a27bc7f985e108ea063c5ea83290ae22acc28d8b3c80ab003c002802500aa256c35683d3101e070c2ee80b305310156450800f0076001402385f509de009411f80730d520dec23b80f92c162fca01dc00f000a1acc35f803b114208fc14d829f04e606d40e192b3004a03e4023832f002613bc35680732c1611dc5f9403b80aa00ec00786b30bd600144e9806901ba0e041ba808a81bb0014330802509de011c0858d8d013d01a635f86bd0b6601a204fc18f08ee364a045c38926b605d202ad36f04ee09cc00785d9007619f413a80bf01160e04002804709de009435986610bd6274c08582811b1a01540c7815f1b25022e9b7800f00760a1c002808b00524d6c08e839f04fe0a0401b839d0bb21afc35e80bd0c2a27bc0fc853503ea1d6c3be82b70ede423a045d36f04e60e2401dc6bf0d7a003c002838707061e6c08e80250d2a16ac4ad818e801f0384454800f05360a7c13981c3037209fc7d5800511520a0407b945f01ca228a007c00f000a03844b484ef115218bc46f803b000a0374012400f9152003c077808b24de261c28a92cf1009022e070800f01de3eac49888a90022022c00b8293013e09fc07bc0050fba15dc039845c81df0474007408b86f609cc9578e5d0d2203bc1b9400f81c222a449880f706f609cc9db81bd130e0dcc28a852105ae003c1078005004a3eac3ee80730116063a07bc0e1000a22a4498801705d609fc4c580e5808e1b9c27782910049005e16982d5002e3a6a070c8a912620e041ba86f111c24acc4c588a3036a09fc14f816f11310376148804680ab0044326818900aa12b2061d4890659026604c81c905620d4204cc2af0566334203ac469056a2d02002c0050186026405880752b6203741c083871586038434e40dd8dde030ca70865f0132037c37785c90186026405880750b3a448cad88525158601445a080e517f21a4ca5680dd06fa12845ef874f09ed039604c8005018601d4070c29117d90016a7086ef0186197c2e485a1224656c4008811d118e046400285b301d603942318320818701acad886ef0b9216742928013018609ac6c2801d1db5030e29294e12b62196cb0d822900f902663778029013256c411f80f70016015402980c510fe030ca7b852b02160912061d5b122461bbc07b823f00aa014c06180e110fe005c0059047041e1464014852b2262473a062c1e5054a2b6a061c6ef0b921494ad880c329c224e44f1961b04d6091a061c5252b620f8a04cc2af054600a4ad8841b06260e1419f95a12aaa0f641c3840280eb0e7423b95b1070a3b942da4073873e009415a86bb070e13bc039832d2c66011a039c39f0dc60ad4239846b092e011a038c071031d01a6116803b807e223c00e83e4807309f4034803b007209ec039841b03f901ce41c862109b2498a034c03b107209f401c827b02e61b7431084d90c9100ee13d87a9007605743f6836e80771cec3c8827d007209ec1b781250e2200ec0cd93c506c900ee1bb82c1084500e6195827a805f00ec017803880bf01d403480730006060c0c682830132017a03ac06900d6030a034c07300d201d414080c5026a055a094c66d0b0e440a062c0750187)) (q (ReplayFast.packedGroup 6 0x3142488cc92baa3422089c41b218e39ac2e486d102ae10441e6811282370f3420890d50227205c27590af122e048a080ce6b1c420994863841b04c6055c05691230142402c294811f082204040898bc902b1044e32182ed0f02082492f819e820349c4080820907123a0408d814d078a044a080c1591d0204020accf93206e0fd491a40ad815a525c2a584110c01055e20d80d11cd63884803811f09bd053e0688e81125d053632182ed0fde42ec31b8fc082931244631412382460cc458240a1846216c4050841129c2052437795b100d6014c0a6903304aa2504938804d11ca05640a7920722b2450485f922b0512055a0acd01b1f863af4817815788a204c20a7c3f5226a3e543bc915280a70d2ca74859d0a4a01acad8841b0822096c75a96bf050a00540299271088a185c06841498142017c0a49207029e14bc20d903304aa40e4714922b0c223eb491b80cb089e13641b14149829e14bc20d8411014206549388149050a096c9638611032a40cc714841124e2137c0cb84d302623af41fa91350512454a0a7c149029b3fdc8cc83f522f1052602f80a1829e052405083f5083645e40a68f5c829f0284046811f2665028613280a105064032050c11f029206541328209083602848198ff7029b03ec26f40a1810202820a4c26502920a0c81c4149a33203ec7d691df0836032c08f84e309be48c20a3c2ef031d05167c18f8b028e2ebc0a283b91a4105165d78283175e3e0c0c78145028f0fc47c341459eb219641778f8c827b018cac3404180820282096c3c7012f0e0c04b865b04ca1f7462f86090c160e1c347803501e6071c0738149031d025e305813d0506083c09686990c1219442188097038e196cb3492bb01a104f632886990082025c00684312ce2034209dc14509b904d60029423073d04b6304860b003d04ae7b483d48187161c06140c18966030204dc1d30135049e4a181c081ef001429940f5a8624d1a077c1b30acd0396279845881c322b422040dd8e46102a062c77f09b102ce195854681630cd4923409f800a0d62045c72d0d6225f2039c1ed0162421c60495c91805015e2c48b0e80ab21540d387aa807700fc08c40298d8e0cd4194823c804f1764498401388ee004c26f86510cb611dc2df852313c605d2009c6510cae196c23b8027002600a430a8111109d00a6304858b04e2071c2af821d000a3eac1274013804e047432886570cb611d423b80290c12004c01d8411089a03d424484aa807711dc32b80270052194404b8174802700ec31e818f2142425c7a590b92176013c2aa853b04b215ac406886907ea1bf44a18fc10ba2004a014c11d0c2a00ec2ed884f071252bc1f68868804f047423b863d0a96182c014803b004e182c23b8bc88077150c168850d127e17b2014c47708ea18f401482d12b62143434a88ee80530e241398a870202009e8508f4b217254ec825402387060dfa007c005001e009c1c0838706f600ec15182a50d3a10bc0db82bd047a008c3a586888047003c01d82a30046009c1c08005054a06dc1c3869d06f610bc33283930a820314014859b08220e6201dc027001e0dec1c38381000a205c1ab803b07ae0f6423682db06261b7c3f685f9057a1e8c1f788310d12528c18a403b800a0d5c40b82af040e1a7461580c50bf21b4c15e806303b2307c41a86890bcd009e011800f000a009c15782a500760e0c1be8b53040e30ac0a8942508360e1201dc00f004e0a94157800500762d4c5b18b6106ea17e4369833b15562d4403181d9106a2d642388b5d2c1604c201dc00f004e0a94157800500763104635837515c630d40a884650e664af43a081308077009c0e9800f054a00ec1ba805515ca30dc082815108ca1ccc95e805680ab0dd4007833b00aa20dc42484c914b5015615287470e72119417f8ad88077003c01382af000a1a741ab80730bce187c01d8055106d01ce15282af00e6307c2fc833b2506015415f8787106e192c12582f280e70cec3108055106e4a2202ac739054a0abc2328ada80770cec9444027801e001401d805505b60cec03983d90bf21b4c013837507ae58e43d18831011606841f7408b800a0b6c19d83d90bf20f5c0ea86d32c721e8c04587850626041476e86fb17b6179a045c00506ad009e01383d880e7003c002838306fa01cc1ab800505b60cec1eb86df2c721e8c4188689062a528c2ff813080e70b6c19d838307ae1b7cb1c87a30f1a0df423683ef0c420b041818211047d015600782a300aa01cc1ba837d02b901ce00782a300aa01cc0f2838306dd01ce01d800f000a0ce4151805500e60e0c1ab86ba80e7001401180730846106c0b984d10dba1f82039c1b7070609ea02ac00500aa01a6150867f023a1844148836280ab003c151803b067617e4369805500d204140e88edd0bce0dd420f84c90e0901a62fc800f06760a8c06286d306ea105c161861f296e19941c98793086a0a2c9f54055801e001402a80c5025604742a186a280ab003c19d800500aa0dd41ab86a880ab00ec238867f03a20414b5e844309a21c1201dc023001e0014201820d0546061c1c183750446066c01d81ff09c6597a01dc4030546061c1c1819b000a0834112866504460e4c20a81a50b3600a423881b080531b4c30f843702b1008e007815707020e0c1ba85cd004600a420182a7044d) (q (ReplayFast.packedGroup 6 0xc422384ff02ea46041fe84668063373c8cc804f1eee00c402f8040809f03f40268f76808300343ab86fd088e13fc0208174806301348bd90db0a9200c467881f4809b4664006804d22f60a0c22384ff230205d402783fd10021efc38c8d8320de311c22888e7231e0b248b6404d801a45ec3cc83fd02ea13fc05b404187fa384c8c0401f8996106488b4013a82e05e2006c00d003e004c5c3810d04aa003c002825727ea007c006804100264a3c0804041801a010400f90068083003400f80130082013412c80d1021a003c002934703da190ca7683be809b003400f82548083007c5c3800d88220034938801f050900f6973942702cd00ee5b3802387ea28c2006c013001a167c01e87890b921bbc1ab400d80460034b388789002600f4011800d07be25941ab4023807a004c107851707be0074a7b8301001e052c191823f083600ec7a48c0300b24d645f6838101be008a01ec013007a49c41ee808526e2360403e403d807a004c03e859f00261e242e486ef13bd00f6009807d0b3e38842e486ef007a152c1078d3b13c100f6009807d0b3e106c710801f201636b403e80130b3e007c805848b09421724377841b1c42051498e933304ae01ca01bc4bf0a6100ae05380d6803f017c035802b019e389400f80132226277c00f81bb1c021e22015c01f023e458c8b6819907e245a200fc0cf0c22004c007801f100e277a00fc013001e168c03f801f0082007c009811d031e1f74073401f85060dec009800f0b4601fc0c9819903060a04175936f256a12643204013803e09941418012803f017c009c0130056007c12d827f258d00ae00995b1100e03d492881450056004c14382310b62401c2089271090200dc8e2900301961dea01bc02b200e402c00984110176122c9388481028a028411885b1076241d40188037200a403c80485551cde203440886fd1a361ecca808429078100de0189075014208c42d883f5019653e48e4402b803e004c208810d24e24b1c12d931d00264fd420d811f061d007e208801f0026168c1dd828504ee0f7c086401f84ca0c8c01b8c8500264d1c36893f508360a1c05082310b620a14139841124e22e1c4998e230f3a551415c875b0eb23a743be8701057614242b480c9019a4be42a985510f4e1e7c3e684051942000467940158aae06b2009c41100a60054015803d009a106c10480132ce253a400f837b06a6096ca708653091a3332009c02b007a013400a825b0836004c1a584791bba395400f806786f64ad2009c02b01120054042805300260d4c056844680a700f41c0801e809b49c4142403d8056005420d8e210b4259c404294e10dd2049c1c3838303e20734891803d251a013405684791bba0d4a01ec65b2a0a03bc68b402b8026043200ac013021a098c20d94e122461044015803d070e1ba44528639024e0054042915b03e2073409b8478807b004c98e811f003d00ae37a838325fe007e009841b061d004ea70807729d214942d0859d00260e0c1a694c504723c84131803d03660f7c13580150ec1004e03b94e90b3a168431e80a1046216c401582651272082c00f85db007a004c28483df02da047c408806d11ca051439087b30866063c80190091aee042c83a80ae807b01dc49c82650416007c2ed80fb0836448c73e80d0805701dc31e80a1046216c4033865b15da5a1c00f85cb00a614241da880d170e0efc37e802b0162384c0628fe120520f4401e40c5970e08c403b863d0b620284284880d0dfa384c2aa8261003e172c68d80c504fe3f9a062c3d107ce00f476340b1a042404c1f390228057028411885b1019600ac49294f910be44ea033c07729d21674292912301621a4c1a585a10dde18f4a7080a1046216c493883df07b647540c0814f00a614a403688e507920b242848c9515da2034408816d24c21c5c39087b308662d5403390131fca15647ed406780620f04033825f07fe116c84740b180ee53a42d086ef29c2123c4a08085015b0d2c23a85010e9901de03b841b218e02b406283231cd63884a70862306a6048c0a4811b0d02044c2b0882b0bf2081412d86a50c3e1e8c8c4878509420bcc17c80b1057e03fc72a832111762e9a091c0ad298601de863841b015a031403b83cd064639ac2e486d11c425384089820504b6048c1c4862306a613f43fd87f70f0a1f14208911d1c2e57242fc84a105e60be415f80ff1725048e09180ad0836431c7358e21018a044c12d820500ee172436894e122460dec46684fd0ff61fdc3c287c5079a0c8c1a981f12c1e2aec15f840905e644745c085f91a21048e20d90c7015a031413f8113850a34ac1bd836b06a607c41c54077a18e106c5868c3d0726266c4cb8e6b1c4233840e28149018a0f3405694e106a6104465d859b280201dc3e48ccf0fb604dc5868ce108723314b6584252df1031606884a1015a0c8c7358e21218e106c31180c50292044c97c87a30f4220c440c8a5b023706a40b941138836431c06280ad1cd638844d481019bd20efa062c0c5218e106c31180d1094202b41918e6b1c42040408d95a911ea044a08dc1130216332a089c0d11b062562080d4c30159031606884a1015a0c8c73590c708361a04753841b0c460c8c7108b112b522c4a056c1570836099486381131cd638842e486d1015a040408d84df09aa065c24582370262) (ReplayFast.packedGroup 6 0x1f6c41887a908be058c212817d137e37745744117822e05d41b7939903470dd420b417d8c7a57fa0bac5ff096e078427c87fb1062058c0ba939902fa0dd4573417d896e17fc0f084f90ff61f6c22f84250c7a13cc68b41758bfe12dc0f084f90ff61f6c22f84251062058c31e811709e6345c5794173866e20ba08bc1690c7a0e1c111812307062ac408b882e82d3043c25d95dd0c7a17fc0b6811d195618440eb8e0d0ff24af4b08838306fa2bd20b1c32b00c9050623b80030c220dfa04dc09b0e5637b2092c05f26b503a615685950eea050441d405b91523904132402b80b600aa06fc6e1281a03a205ec5650179031e04986cc818b04740e4800308ee04249ad8375018a17fc6558543021e07fc08582b315522abc560944906d9031619181090a221a8c13d8cb316722eec15980c706fe04941a38c92807b017c49380c512b1000e27f838701be1bac001840f08ee11c4686816301a20f6c1ef803d003a393a0b1c9990d3504ee09d818881bf04b462f81690dd605cc0b180df070609020b1c6eb02d2058c80a817482e705a40b180f30dd634343a4925113be17a42a5825c82d3103c09681731bee19020b1c12d0dd6103c0b1816902e605d63a4925082d304b420781631bee05a4193864082d3058c096935b04ca49441924163825a058c0b48163025a103c9ad89df02e5058e0b1812d081e0c5c10c822102ea06c421841758dd65a1c31641638dd6058c18e80f30d3619c423b81690432103c3758507037d05a62078df70c820e0c4ef4163a0b618bc0b1840f02d205cea138c752572402a0b4c6eb0e92277a0b1d05b02c6152c1324163a0b618bc319861281070a14041844481bf1a6c68788e281b3037c67381b7029205a45c680d91a2a310206cc0df19ce06dc0a480d919be05a45c694710ff21f0c26081750d72139404983fb193a0f3433d839700e604440b1836928a105a60a480d901be339c66f86b7118a1fe440c84bd06f6370c64e416191820fea06fc0d919be0e1c5c6837d02921b840db83071939036606c8c9d029206dc06f8b8d09ca339c26686eb01263324262810f023a3f04140906b1a1a05e49b78af081bf05241c386b919ce133c66484c30c2251ba06cc1690cf605241be8ce70d72036407b8179072e0dec06f849d0792086418040df836e2e3404992e71992180c087903d17361a8a06cc37d02921ae402040a383520364051832918de2dc2051c9cd1661022e13f835e810305e4022925080fb0b84056406f870e01bc649807d007e348c065930b0ff61cd437f8d0880df01f401f83871a46032c0d1808100de022c673944903da018c46995868117348c41780ca80df01f401f83871a46068c040804118d602a41c08ce726b20fdc0374081870e020419a838119cd0206191803f070e52cc040833519c1020619194b300fa0e1c477808106722fe4073930b0fee1dc407395e504c6510c621408191de0e1c19194b3065231ea03ec381007e0e1c0b988ef02b900fe2078477070200fc23881e9070e13fc28281bb088e1034700927125864b14040851f0a2e149c69d88dd02fa4c44045807d1e9250bc69891128043042c19a802080fb017c0af403f870211dc01f4053900a0a4c130403f870e083c029819d034208a401f80a30a1651a42ff837b12c601f4160822f0c3e058415a80cf116e037a0b0c27d116e0582117c2c71ba6076c1b74229870e18441c381a1041e014c114871280a7014c0bd4229844e0ad41b7810b06c9089e077810b02f5083e1c38ccb070e2c4c0ae81d901ce11dc23881a119a61b6cb2242079f1e115c47e410983aa32ac3518109019507fe384854283fb162402040999d2a0eda006c00d013104d600681348277003409d4121801a04820e7c00d039d07ee0068484828700340a1404b801a012a0bdc00d02f50126006804883e300341cf41eb801a1ad207cc00d01f1075600689a683a700342b641d1801a268a0e6c00d07f107260068694838f00340fd41c3801a08ca0e0c00d072906fe00686a0813f003404f41bd801a13ba094c00d025106e6006863483630034b1f41af801a46920d6c00d0bf906a600685e2834b00342ef419d801a06720d1c00d1391068600685bc833f0034253419b801a1db2023c00d008d065e006853e832b003461240f7801a03da012c00d0049063600687de831300342764187801a13720c1c00d09b505e600684d6821300340844175801a1be20b8c00d08dd05be0068afe82cf003461f4159801a2b820abc00d165d053e0068c58829b00341a0414b801a2e2a0a4c00d19c504de0068cdc824f00345774123801a2af208fc00d19ad046e0068c66822700340f54101801a30ca07fc00d18c103f60068b5e81f7003458740f5801a3342077c00d166d039e0068ce481bf003468940cf801a3242066c00d18d1032e0068d24819300341218174818b003420383ed099a05d205dc2ef015902de17680b1a0c602be1fa8fb2815b02b40208283087d02b648c804122fa0fd402f8ffa81430c2400b408980be0e32042c4950b0a104a03fc2ad04f901f60068c9f08460ad46584057801a015c5894077801a2ccc2c48b2e80e700340ba406d801a0c6a035c00d00d62e2c157822680d70acc158822a80a70ad41b2404f88121ac2026cdcf1b06111a020cf770063013400690db2332)))) (q (q (ReplayFast.packedGroup 6 0x39c08f819f00aa0f34028814d00120014003805724ba03ea02bc009000a0234086405580a205340f094cd0ffa1c9c3fb87e700124e7c0d3813501f500c602a8009000a027c02b814d0b1200c202bc05700aa01440c68009000a0784052803109fa1ff4393806b09f5029602a800700c6014404f8057031a0024002800d02a603ec582930b0ff21f0c25e858902c1027e02a800702ba018c589406b81520482033c18d01ce05746218b232615015e02b8055000e00ac030c0630935015e02a8051001a001c02b862302ba0dec21786650f9e053202bc1e100c62c4c07d837b00f22bd202ac05100120014003802b03c2015407395cf0ff61ff439a872701ae06ac1e180fa80ab0024002805100564c2c3fe872701a620843fd87352b0e029c0d58007001a015c0c6953d03c2024402a8073249e0f34030878b0b122c4c02883c3000d018625e83c31625015600283f507e629942e0858d00e6158c9278f9b10021bf43d683c100e6015405a8fa880af00240028051005601040c68121213e039202ad24f1f52122c4f2402b82ba0534015800880a300340e28007161a018c028816d02660024002811d1e7d0146006800917120e1c6708137005700140fe4009801a002466f81c5000e00ac5868b8900c60d148b78144805700240068b0d001a00246628cdf038a001c0948063020e10844138736801301440038009005615941a282d9125a17fc1ae402b80a200240ee800d000e03dc02b81b680130144370800d000e188c5888029115600944578b07261615943fe8dab25ca1c9c2c785910bde17dc2fd802b0ea22c4c25b83871562031c68e8093014a018402a81030011015e03180d919b2337c37081b7053a12943fb93ed11721f9c62081a7015632f492783cd273e521c673837d193900de0f0803680a300340a48137029a001c0bd805101ce0654071405180a20e1c0a54051801a052409b8007029a56043fd873508ca03ea00fc5890d5d00362078477000e00340a680fb0336018c1ab8144801b11dc0068003000e014402b8067003e2c4a033c003001a11dc0288057000e16245d2882500ce0e64458813e80cf000c006847700a2015c00380670fd62c2a033c003001a11dc0288057000e16245d2881d10320f3c33184b10fae17dc65a405799ce1ae466c8cbd0daa019a028c00701ee06f415985650732432c09f401f81ce05744818cbe801b007c001800708ee11c406c805101ea1b6c02b82b300d6027c0068025008e08d458140f580a205ec0cd80fb0296039c11d80f480af11dc06c80030082015c0e18345024e0a0c24f923b09fe1c0c10385eb0c1d049e0018e25088d007e23b80d9099e000c003863d06ae277c0a28611024e057c0c782830ce6007c0318056824f373c805400780b2049c5f9800317f207c40038589000618f42fc812d8c225812093c1f1000e049c1bd837d16822fe42fc861a824f2f7c0f8845d03c2049c1c3807917f1049e5ef81f1025a1172003c45d159207640f8805910fa2fcc0938bf90b1203dc54480070a7215bc2c8858f120a2424a8a85f317d9049e0938bdf08ba07c40018bf3070e04b637083071681049e093837d17f1049e07b81fd03e10326229920f08a247b2042c0030c7a1b9c096809712d23df4454811d06fa18a431588a305d609fc03e80f70416193c0648084822f043c35140c185da1c5200fc01f21e6051c8f140bd8672221a033d38711622092014c16302e202f4166806704461624014884b034500a60b88589024e00a40ad806704460794060939d030e045c1e541278052056c0338223095212d4166800306dd02f6033812706de11f42a1811d0b4900a605e82cd024e0dbc0b9802903de11dc37b82a125660dd41a38417057a0aaa014c0670446049c1b78171005205d41894173824e0dbc05e82cd00520c4c0b9831e82eb07942c48d7e82e705c423b82a10ba615942fc833b103d02f6093836f0052019c11180bd03ca05a60c388ee805300a40b1c36f024f0df420b80670446000c30382cd02e212fc96b87f9080211f2014c029059a11c433f80671c4a0b0c0338223099205c42c48029059a1b542078f0f0796164c23e8127082e19944ba964d107e211c13384351042187c31385c305420aac4798004824f09cc54341178b5a02fc0b886d500ce088c9b793b704ce593420b4029805223bc08b81e48053045c01481e4822f019c11180bd86ea51b420b4029873a3a9c01284eb2bca00a2033c17100ce0b341c3836f0702188c1bd841700f319943e7406788ee000c308847d06de0a842fc806702e21b542c484c30d0648d4267815b08e201e4161406780060dbc332817c80cb18f4279847902d217fc03380650446048c98587fb1062058c6ee8aac80cb0e1c032406780ca0e1c032811702d217fc1118123261605cc3fd850d1062058c5568379256a4a0c1918347017a192a032c11700ca06a40ba88030f52049c95a8067137e0dd4286406780ca019c093c5ff035205d43fd883102c6049c40187a903c218f430881170dba258c94182df01c60e8c3258227162615941a38ad483530dbc0b48223273205f61bd841680cb1b742ff8ddd024e0cac03288370ffe05d41b784b909e905d60f0930b2aba03ba093c16905562ab40938af302e64e64574837715cd045e2ff84b7022e186427c87fb1006) (q (ReplayFast.packedGroup 6 0x11e1c18c2b020211b40018047186101166188045185607ec1094045808a0e045a84045986211b408086d502da2b64082947f008a0ca460e9519058a561421d404589e211d46174001800231aa01bc0370706205a01bc045006e013436e803f02ce2b6c92d87fb0e6a0e1c5a985a9035604c406f80c6809b01141c18c40808b0e740228179070e10ac5b04045873a55640b44043807e00dc0008c430e3e033201fc00107060e045b18375186e0544a12803780020f641c182db07ae0cdc01b9555080500de000838707b100060008037005b075c0f1802c806f000416d8113118a200c3d48589163a26fc016c40307020f5a000c001070200b4620871f023500b60168037007e05644788166807f00dc01681e1102e0eb4355856e805b00041c0802d2af2059a016c037005a061a01bc381000300dc5b08043007e03f40f080450fee01342dd85b700a600041ba8b5080031b5c332863f0001014e02287fd104213cc0a1404d808a1ff441084f30bf2050c3fc88190ff620c436b86450d4a1a1a022d30b01f9010e0fe80fc807f03f438f8b52806f078404986310e361fe440188190f52206c01b803f02f20dd461a403f8b1213043454037823604044df837502cd00c623b8056803f08c401f800f0086007c23b8383006203340228c651a3a0e045b14031806e00c40ac40378462003c00f804300c607f401f8477001e03fc36b8036803f010c00f8231001e046c571806303b20134631800318d61b542c483bd081e3122026c231003e014c021811b15c6018c007804c80a7007c08d8031846200c2026cd1d00de2d82021c01f05b611dc1ea8043003e0b6c118803f07060f6423b83d50226003c2b786a70f9d007e118800f003e013401f80410b120e0c022401f846200fc0078053003e044c07f86dd006f00dc1c080fc803f08c40298565007e003c1c0805507aa2d7400f80578706319202ac03f0702003c02a840303ae12fc96b87fd104217042c4838307b1015601f8381001e347418c838316c5014e0018053067601542fc8057022605640ec883508e2053a02bc231006201560018ae5000603341ec8ea908e2316a029c6db0da60332026c11300c60562022c3d900c62b92021c1e103ba00a201fc00f008a000c020803f009a010c00e858916c6103c625809b08ee31aa01fc04d008a003c0fe803e809b011400180070086077c00e800f019a1b640208159067e018c1d38f6f0f4e0fd4ac44045800e0074022804d067e0562026c04501fe001c0078390808b003c0208589008a001c021801d009a0cfc572404d905e3192023cd510261011600780070086077c9c887a70ffe011496b84b7026101163948387001e010c5ae812b13d1010e003801d001e044c020858907b2000c1c383d5114e100a00ec01d178e000c5e681f10063003c0fe401d801e0074003802b80b24cb200ec38307022f340078b3b11de001ca368375177d004688d802b003a0044132402b803a00ac1a58011009a11d42d9811d0062014c46d402b802201346b98030803b01340028357002201343ee8005000e036c0078009000e16bc15782b503e1006600c833b06560cf4014801d13ba2bcc0778045055a2b9200ec3830baa00ac0d2401980320e0c04085d48033032c13d8b39055a0ca405e8c6b008a324a008c04d002204741c08009006100460268011003a00640458263001d00660268011003a010c00c8263000a08fc0f8800718f23a9c061401d8022010c00e804d008e082c02a834d006209fc3ca4055823a010c0088381090d011e0028e3906a900460268011023a096c002916e80230074141804d0022001488d800701ee011c06d85ff028a013e8e591e107364042008c11d009a004408c87c1009a004408c94fd070e007414180550a2a147c10e8095009e24c40c280d080ab0134008811901d616cca7e838700860a0c02a80d100e6493c73e86bd0ec101562048072803b152c33c80f1050601340088119003a03b402a82cb01a2259c1f08657284d0156021804d00221b242a58679023200746c480eb01da4d4c13194ed0d321854070818b023901468bc83f51fed00c60c481cf030d00ae19192510432098a006c10902f5002620784ff00060024238903301a214a42239271060202640c08257150e00340af838926b6096c0a0400d823a12bc472807a8013049423b8003001200ac308811d001a03143518cab0bfe0682015c00908ee11c4001819903260a0c02f861120620baa004c47700060024006c2830c220222004c477050653fc0234007801a00ac1c388cd00a2001c0a6822b2a720df43fc842f257a05dc1ae4007801a00ac0048387119a0144002800700620154252805680ab00c423d802b001a0e1c4668051000e069c0d589f700a900c6006802b00120e1c4668051000a001c0188061023e04f45854061812e19bc97e84a100af13dc3fe872701ae018406a4031801200ac0068387119a014400381ab034e025c018866f25fa128402ac4f70ff61fe439a92bd29ca1cc45584031823e2c2c370806306724f72015c02b00a206340068055119a00c44dd93570ffa1c9c004800700ae2e3c6658b13000a018c405868d02690156015805500620144003930b0fee1f143f3805700ce336c7f48767197e2304a43837b193d015e004800503fa01560188051031a) (ReplayFast.packedGroup 6 0x4ea02dc05b0001003e143800e81670a1c0fd40af850e07aa055c28703a5029e6b98000814b0a1c0e0402f805e07e204fc1110001026e14381b881330a1c0d24095850e0672049c2cf0001024614380dc811f0a1c0cb408d805e21b2045c2871aa90226a288000810f0a1c0c44083850e061a040c287030501eea24800080f357940004077a6de000203ac2871a9501be01790f080d7086c0004067805e4342030c02f21e50176017903e80b300bc8674057805e3f2202ac02f222d014e05f8000809b08640004047805e445201bc02f0216413c7d883f5208900ce168854303aa20bc286402f8022013410280470fba07c40178037006616ec08a4037805e00da003c333000d01361028265008f00440268047070637a2026c2050022011c32d8d730022011c704805f040a0a1406881811c7a160c0418de8808f017c017816b040a1d146558d5f05ca0fd47da40438b7607c2017c011005e010c0798de88087081401fc2650fba0092017c02f00be08140218025040a0992017c03f005e0814023804504c2003ca28800900e5011e02080bb015d00fe102802f007e011618485e5008a0ea41d58375162d011618482851ab22e5c46b403f807e08146d0824904c2009201fcf4505de3e62017c03f040a00bc021c2f704922462017c205005e15240fa875d0f660114021818f0a8a4352022c9590a8a0efa021cd7900860814017854903ea1d743d9871704be1b2c0aa854501922cac90940438a522e1c5958baa807f08142658147220100de1028def05ba0ba482f4033840a1c3c7f8402b847e00960198381008600940198037007e00ac2518375167e19943e781f0808700cc01f803707022d1a015c02b007e2d341c08032807f00ac01f804317d2054401b828d03e23054370817e80870dd4019403f83e200cc01b8025007e13941ba957f17c500fe0f88589065a212c1ba841c806f00240078477005600449478611015900ce01b8477006500de01b802b03da00fc021803700560a34012800703da0d0c0ed837b035a03e402c8ba0808700dc015828d004a001c0f6834303b607c455b87a1103200fc0d6805910660dec20e403f800e07c4146870d08d100de0f88033004a001c0f688090f4a208400480010a3a001c0f882b5006600ac2704033806600940038059006e0d0c07b932c806f016474e8006806700ac0f881af01860102015c02500060e0c1c38007066a07c4371805900561b141d08093065900ae00381f1168e01d49ac4025804a0e04012803306ea0e0c7f94025804a001c019802b159d00ce0018033000e009401481df15aa07c40e680590dc900ce0018ad5005207c41c0837515521394563403184620e0c3788375256608fc3ee81b3036a09fc018926f0ab6169c454854b29ee002c13589d1045900c63788d4b0af200cca8c402d839603a200fc039041a085c15e8224803b000400e8383003e00860ab80ef06ea0e040b7946d0245007e01482ad008201dc2c4820107022b0200ec001000611dc37b81ef005200741ba935b068e017c0e882ad008203742c496a313ad00760148003000207c456a8d1507022aa2000c01d000204c4010801f0006310c26195bb024204b2010c477003f000400e80211886007c1eb802d06f62d4cabf8ada8043007c000801d07ae059c370838706fa2d4c1838044803f000461e801d86ea00c2000c021073a007400f80010306000c0ce803f090619a40984021806e000c00e801f03b600fc0108c6b0fa204c2010c021026219a400f4021806e000c00f803f08e204c40108c5a806f007400f8001008e0f540478091007e0cd44a28949006e41643d187850e6a010c09880870c3a2c043ec875d00b9011e00e801f00020f5401f8335073a41643d387290cd606ac021c01f066a00fc2cc8130806f0004631401f803a00fc1ce8817030e2b8c0008adf0006014c5724001806e000200ec477008e007431e8042803b007c00e8003012e1d4c1c3837d18462b7c5ae82690089011e01f871f026201341ec8387008d0136098867f005a0dec023c403265e00a2021c03f073a007c632818307aa25244a2858903be1d9465686a70b1e1644442897e807f04c40ac803f019a000c07f932f070e03f201fc159007e03f41bd80450cca04c430184c3231100fe08985c502b100b601680311886033438f83d8805b0114332803f022600b43e7403f808a04c433281e10c621fe440c885880630114018803e8003010c000403f8706007c00e8ae5009a00fc5718adf26b60d1c023404d88ee0e0456f946d1555011e15e8ad680630114023804d00620e0c6358c65003e00741c08b6326b60d1c0598c28809b011c0268383019900fe01f8037000101361c18047008a01343fc92bd02620e045b184bb2bad013698583d8808f0e040228047009a199436180550f9e2d7202ac045008e013403c84e507a9013607f838128da03f2023c045009a11dc08d86d3008d01360228477009a0b6c1c084e516c1013636a8045008f007c00e838126b60d1c15e83ef169e07641828c20808b01345a88381008a30d40238ad9186e040461581fb0686014e2c48138809b11b40808047186e01349ed8c2a809b011461a8047008630c461b81010db6007c00e8ad926b60d1c2fc8c1d15fa04c2022c045008e30da022c4770089011e023838716a1))) (q (ReplayFast.packedGroup 5 0x8fc03a809d0692184401d40018042001c0018383000a096c0008032800b00143088025001a0acc2a18cab09b201a413d401f803e153408b80388043000c0038021069a0e0c308800d005e016402a85bb008d0086003800500060e0c30880250faa0d52003c0030706001c001834d003a096c14180410c2202b402c8fb31e7e41b4829827f042a118482e401d80ba0e0c30880590159001e001800708ee0e0c025865b1c61001e001838300060dd400a80410c2214b4056928f047e02740038ecf0002137a00ac05d002a11dc1c1804b05a207542a1810f02162b04a2e8aae802b0e0c30880ad03e64a3c050823e802700a41598020800f0a0c0208e8f14622d9c05683c104fe1eb43b48d290d2e4172001c011000600740038005164e000c0098097000e001400e801b002a023c0438083012a063c01b809b04124ecc135821f08ee1834013808102ca582c05940158006004c04b801d002a4ecc0138477013e00d200ac003000e001400e82648027000c00e8013070e0212009c0070026001c0018005003a11dc039805300b5001e00e80030056025c01f854b0c2a176c00a8027006a11dc0208007049a39f42038072800f001c0bd80b90092071c0168078800f001c012402b8082007448c804300290076001865b000600ac002801d04b611dc32a8033011e02d401e801280670224039401d8006196c02f8003005600141308045003900ae001865b0056000c14180ad08ee19740398041064602c41738033088e04344eb8191080e10241b8402b80be019c02b80408027021c04182910129000e008802b00260c8c00d821109d601b404c80a900820a3c3ba87ff009a010c98590af00061842026c32304ca277a021c283016e02b2015c0130646006c4ef804d24a1004e00880128037098c01540138036004c0c7808f0036004c0c781c9070e010c141827f0002013a00dc01106ae006c104820b127a0d4c009827f012602d497380aa8037004402f80130406029c00e92e70169004e00a801100260e1c001801b0506010401980b080270d5c00d893d050608c41a982fb0082184429680ad01620144037845b002501be13f808c80a30a0c02840598a2217e4b4f85ff025d006e1ab83530082019c00d811d0326015e1fa80568037017403b861100060e1c019401580de0162009c27f1d1e0bec0288015011a006c3d6926100260fd47eb408d802a3dbc8b8911f04a645141d981f703ce1d8c2ba85f10a2501de1788260809f18440a2804f015e0182037c2832639018603b80728087051402c806100de1f941328042803b357c04683f50e890026143801c8003002400040b5850e) (q (ReplayFast.packedGroup 3 0x3400780ad000e01640c7400f855a1aec19e80690031002e000800504ca09fc001837505060e0c9ad839d00f601ac3f18479001e002c169843d05a9003e0c7869f0f0614440328b068017175c03e80c1014601c41d24005800a0004001838326b600943ee803104fe53dc4f3800b0f6e0182002c00306ea00049ad8025006245fc002400780860102002c02506ea0e0c9ad8017064e175c03e814500c6004a000c0030702000c0008005001e0d341a383750706007c30882ad001900160018005069a0d1c020800106ea0e0c1d483ab0c220074056828300b23ecc0488022800b0104000800306ea0e0c00a8283004a) (ReplayFast.packedGroup 2 0x880030702000400d8007000a0004132820b0506000c1c1935b0012002c37880a504f2101c5bf80d08017000c376800680130014000800326b6099413f8060800f0014118800100060e0c1ba800b0012001c470808b009601f40858291031e0ca403f80ce800f000c00282310016002400082650706)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37260 : (runProg 6 (evenMask 217) (s37260,get4 s37260 0) p37260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h76 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37260 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z6970,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4738 u76 76),(R (R Z7763 u98 98) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,(R Z5293 u106 106),Z1990,Z1990⟩,⟨(R u26 Z2983 26),(R Z6200 u99 99),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4008,(R Z7108 u98 98),(R u65 Z227 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z4856,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2313,(R Z5634 u106 106),Z2313,Z2313⟩,⟨Z3194,Z6436,Z3194,Z3194⟩⟩,⟨⟨(R u26 Z462 26),Z4206,(R Z7256 u98 98),(R u26 Z462 26)⟩,⟨Z1362,(R Z5000 u76 76),Z1362,Z1362⟩,⟨(R u108 Z2493 108),(R Z5848 u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3320,(R Z6663 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z703 94),Z4504,(R (R (R Z7537 u88 88) u99 99) u118 118),(R u94 Z703 94)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5140,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2744 113),(R Z6046 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3563,(R Z6817 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7001 u99 99),(R u65 Z30 65)⟩,⟨Z952,Z4760,(R Z7816 u116 116),Z952⟩,⟨(R u104 Z2076 104),(R Z5436 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3025 63),Z6242,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4056 u76 76),(R Z7141 u99 99),(R Z295 u102 102)⟩,⟨Z1181,Z4900,Z1181,Z1181⟩,⟨Z2348,Z5683,Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R Z6482 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4242,(R (R Z7311 u88 88) u99 99),(R u15 Z513 15)⟩,⟨Z1393,(R (R Z5039 u76 76) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2531 113),Z5870,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z6710 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z728 15),Z4544,(R Z7575 u116 116),(R u15 Z728 15)⟩,⟨(R Z1628 u30 30),(R Z5176 u106 106),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u127 Z2840 127),Z6080,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3615,(R Z6870 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,Z7040,(R u65 Z67 65)⟩,⟨Z978,Z4780,Z978,Z978⟩,⟨(R Z2131 u106 106),Z5462,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3082,(R Z6312 u98 98),Z3082,Z3082⟩⟩,⟨⟨Z349,(R Z4108 u76 76),(R Z7171 u116 116),Z349⟩,⟨(R u26 Z1236 26),(R Z4920 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2364,(R Z5732 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R (R Z6560 u98 98) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z586,Z4350,(R (R Z7395 u116 116) u118 118),Z586⟩,⟨Z1412,Z5062,Z1412,Z1412⟩,⟨(R u49 Z2547 49),(R Z5982 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z6735 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),(R Z4656 u106 106),(R Z7648 u98 98),(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),Z5211,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2882 u40 40),Z6118,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3671,Z6897,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z153,(R Z3974 u76 76),(R Z7083 u88 88),Z153⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4834,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R Z2162 u44 44),Z5503,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3124,(R Z6380 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z406,Z4148,(R Z7217 u98 98),Z406⟩,⟨(R u26 Z1292 26),(R Z4963 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2401,Z5749,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R Z6594 u99 99) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4444 u106 106),(R Z7500 u88 88),(R u79 Z656 79)⟩,⟨(R Z1470 u30 30),Z5100,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2656,(R (R Z6018 u68 68) u116 116),Z2656,Z2656⟩,⟨Z3498,(R Z6763 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z767 15),Z4704,(R Z7686 u116 116),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5251 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),(R Z6164 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3719,(R Z6930 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,Z6976,(R u1 Z18 1)⟩,⟨(R u86 Z902 86),(R (R Z4744 u76 76) u106 106),(R (R Z7767 u98 98) u116 116),(R u86 Z902 86)⟩,⟨(R u104 Z2007 104),(R Z5297 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2992,Z6218,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),Z4028,Z7114,(R u65 Z238 65)⟩,⟨Z1130,Z4881,Z1130,Z1130⟩,⟨Z2319,Z5647,Z2319,Z2319⟩,⟨(R Z3201 u30 30),(R Z6444 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u26 Z473 26),Z4211,(R Z7270 u118 118),(R u26 Z473 26)⟩,⟨Z1369,(R Z5006 u76 76),Z1369,Z1369⟩,⟨(R u49 Z2509 49),(R Z5852 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z6672,Z3327,Z3327⟩⟩,⟨⟨(R u94 Z709 94),Z4524,(R (R Z7543 u88 88) u116 116),(R u94 Z709 94)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5144,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u38 Z2767 38),Z6052,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3572,(R (R Z6826 u68 68) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7014 u118 118),Z35⟩,⟨Z965,Z4764,Z7839,Z965⟩,⟨Z2086,Z5442,Z2086,Z2086⟩,⟨(R u127 Z3045 127),(R Z6254 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4076 u76 76),Z7148,(R u15 Z308 15)⟩,⟨Z1190,(R Z4904 u76 76),Z1190,Z1190⟩,⟨Z2352,Z5702,Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R (R Z6534 u98 98) u99 99),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4250,Z7335,(R u15 Z524 15)⟩,⟨(R u26 Z1397 26),(R Z5048 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2535 113),(R Z5918 u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R Z6714 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),Z4552,(R (R Z7595 u98 98) u118 118),(R u15 Z734 15)⟩,⟨(R u94 Z1644 94),Z5183,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u127 Z2849 127),(R Z6091 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,(R (R Z6879 u68 68) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,Z7047,(R u1 Z89 1)⟩,⟨Z982,Z4800,Z982,Z982⟩,⟨Z2141,Z5486,Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R Z6342 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z359,(R Z4115 u76 76),(R Z7178 u98 98),Z359⟩,⟨Z1254,(R Z4926 u76 76),Z1254,Z1254⟩,⟨(R u38 Z2368 38),(R Z5736 u106 106),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3260 127),(R Z6566 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4355,(R Z7407 u88 88),(R Z590 u44 44)⟩,⟨Z1427,Z5070,Z1427,Z1427⟩,⟨(R u49 Z2551 49),(R (R Z5991 u68 68) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z6742 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),(R Z4664 u106 106),(R (R Z7658 u99 99) u118 118),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),Z5219,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6135 u99 99),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3683,(R Z6903 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3981,(R Z7089 u88 88),(R Z165 u36 36)⟩,⟨Z1037,Z4838,Z1037,Z1037⟩,⟨(R u108 Z2218 108),Z5507,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),(R (R Z6396 u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,(R Z7225 u118 118),(R u1 Z426 1)⟩,⟨(R u26 Z1302 26),(R Z4980 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6599 u99 99),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,(R Z7508 u88 88),(R u79 Z660 79)⟩,⟨(R u94 Z1480 94),(R Z5120 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2670 u36 36),(R (R Z6024 u68 68) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3517,(R (R Z6776 u68 68) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z788 79),Z4714,(R (R Z7737 u98 98) u99 99),(R u79 Z788 79)⟩,⟨(R u38 Z1931 38),Z5257,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2961,Z6170,Z2961,Z2961⟩,⟨Z3735,(R Z6943 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,Z6981,(R u65 Z22 65)⟩,⟨Z917,(R Z4748 u76 76),(R (R Z7792 u99 99) u118 118),Z917⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5307,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6223 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z260 38),Z4038,(R (R Z7128 u98 98) u99 99),(R u38 Z260 38)⟩,⟨Z1155,(R Z4888 u106 106),Z1155,Z1155⟩,⟨Z2339,Z5651,Z2339,Z2339⟩,⟨(R u94 Z3213 94),(R Z6455 u98 98),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z481,(R Z4226 u106 106),Z7289,Z481⟩,⟨Z1376,(R Z5010 u76 76),Z1376,Z1376⟩,⟨(R u49 Z2517 49),Z5859,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3352,(R Z6694 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z713 94),Z4532,(R Z7556 u88 88),(R u94 Z713 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5166,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2811 63),(R Z6063 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3579,(R (R Z6842 u68 68) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7026,(R u1 Z39 1)⟩,⟨Z970,Z4769,(R (R Z7849 u116 116) u118 118),Z970⟩,⟨Z2105,Z5450,Z2105,Z2105⟩,⟨(R u127 Z3056 127),Z6280,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4080 u76 76),Z7159,(R u15 Z320 15)⟩,⟨Z1200,(R Z4910 u76 76),Z1200,Z1200⟩,⟨(R u38 Z2356 38),Z5706,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),(R Z6539 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4322,(R Z7354 u98 98),(R u79 Z551 79)⟩,⟨Z1404,(R Z5052 u76 76),Z1404,Z1404⟩,⟨(R u113 Z2539 113),(R Z5956 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3432,(R (R Z6721 u68 68) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),Z4634,(R Z7627 u116 116),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5187,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2859,(R Z6096 u118 118),Z2859,Z2859⟩,⟨Z3637,Z6884,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7052,(R u1 Z104 1)⟩,⟨Z986,Z4807,Z986,Z986⟩,⟨Z2145,(R Z5490 u106 106),Z2145,Z2145⟩,⟨(R u108 Z3100 108),(R Z6354 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4120 u76 76),(R (R Z7205 u88 88) u98 98),(R Z375 u40 40)⟩,⟨Z1280,(R Z4934 u76 76),Z1280,Z1280⟩,⟨Z2384,Z5740,Z2384,Z2384⟩,⟨Z3264,(R Z6571 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),Z4362,(R Z7432 u118 118),(R u15 Z621 15)⟩,⟨(R Z1442 u90 90),Z5090,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2595 49),(R (R Z5996 u68 68) u99 99),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3464,(R Z6747 u68 68),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z759 15),Z4678,(R Z7665 u118 118),(R u15 Z759 15)⟩,⟨(R u38 Z1874 38),Z5236,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2927 49),Z6147,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,Z6909,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3992,(R Z7094 u88 88),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),Z4846,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5600,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3154 127),(R Z6410 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R Z7235 u116 116),(R u65 Z441 65)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z4989 u76 76),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5833,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6618 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z682,Z4468,(R (R (R Z7522 u88 88) u98 98) u99 99),Z682⟩,⟨Z1492,Z5125,Z1492,Z1492⟩,⟨Z2700,Z6031,Z2700,Z2700⟩,⟨Z3536,(R (R (R Z6797 u68 68) u88 88) u99 99),Z3536,Z3536⟩⟩,⟨⟨(R Z810 u76 76),Z4722,(R Z7744 u98 98),(R Z810 u76 76)⟩,⟨(R u38 Z1941 38),Z5263,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u26 Z2969 26),Z6182,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3741,(R Z6951 u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R Z6997 u98 98),(R u65 Z26 65)⟩,⟨Z948,Z4753,(R Z7812 u116 116),Z948⟩,⟨(R u104 Z2066 104),Z5311,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3018,Z6230,Z3018,Z3018⟩⟩,⟨⟨(R u86 Z281 86),Z4046,(R (R Z7134 u98 98) u116 116),(R u86 Z281 86)⟩,⟨(R Z1176 u88 88),Z4894,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,Z5659,Z2343,Z2343⟩,⟨(R u94 Z3222 94),Z6462,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4234,(R Z7293 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1388,(R Z5034 u76 76),Z1388,Z1388⟩,⟨(R u113 Z2527 113),Z5865,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R (R Z6702 u116 116) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z717 94),Z4538,(R (R (R Z7564 u88 88) u116 116) u118 118),(R u94 Z717 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5172 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2823 63),(R Z6068 u99 99),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3595,(R (R Z6847 u68 68) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R (R Z7034 u116 116) u118 118),(R u1 Z43 1)⟩,⟨Z974,Z4776,Z974,Z974⟩,⟨Z2121,(R Z5457 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z6292,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4096 u76 76) u106 106),(R Z7167 u116 116),(R u79 Z335 79)⟩,⟨(R Z1204 u22 22),(R Z4916 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2360,Z5727,Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R Z6555 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4342 u106 106),(R Z7361 u98 98),(R Z562 u76 76)⟩,⟨(R u26 Z1408 26),(R Z5056 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2543 49),(R Z5964 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R (R Z6729 u68 68) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z746 79),Z4644,(R Z7632 u118 118),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2870,Z6102,Z2870,Z2870⟩,⟨Z3644,(R Z6891 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z146,Z3922,Z7062,Z146⟩,⟨Z990,Z4812,Z990,Z990⟩,⟨Z2155,Z5496,Z2155,Z2155⟩,⟨Z3110,(R (R Z6364 u88 88) u98 98),Z3110,Z3110⟩⟩,⟨⟨(R Z379 u40 40),Z4132,(R (R Z7212 u88 88) u116 116),(R Z379 u40 40)⟩,⟨(R Z1286 u90 90),(R Z4954 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2397 u106 106),Z5745,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3268 63),(R Z6587 u99 99),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z643,Z4424,(R (R Z7486 u116 116) u118 118),Z643⟩,⟨Z1447,Z5096,Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R Z6008 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R Z6752 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z763 15),Z4692,(R Z7682 u116 116),(R u15 Z763 15)⟩,⟨Z1917,Z5244,Z1917,Z1917⟩,⟨(R u113 Z2943 113),(R Z6158 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3708,Z6920,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4002,Z7101,(R u1 Z213 1)⟩,⟨(R u86 Z1057 86),(R Z4852 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z5606,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6416 u99 99),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R Z7251 u98 98),(R u65 Z450 65)⟩,⟨(R (R u26 Z1314 26) u30 30),(R (R Z4995 u76 76) u106 106),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R Z2477 u44 44),(R Z5841 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3316,(R Z6624 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R Z694 u30 30),Z4492,(R (R (R Z7528 u88 88) u98 98) u116 116),(R Z694 u30 30)⟩,⟨(R u94 Z1530 94),Z5134,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2719 49),Z6038,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3545,(R (R Z6805 u68 68) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4732,(R Z7755 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5267,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u26 Z2978 26),(R Z6195 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3759,(R (R Z6957 u88 88) u118 118),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z6972 u98 98),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4739 u76 76),(R (R Z7764 u98 98) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5294 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u26 Z2984 26),Z6202,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4020,(R Z7109 u99 99),(R u65 Z232 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z4857,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2314,(R Z5635 u106 106),Z2314,Z2314⟩,⟨Z3198,(R Z6438 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z466,Z4208,(R Z7264 u99 99),Z466⟩,⟨Z1363,(R Z5001 u76 76),Z1363,Z1363⟩,⟨(R u104 Z2494 104),(R Z5849 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3321,(R Z6666 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u94 Z705 94),Z4508,(R (R Z7538 u88 88) u99 99),(R u94 Z705 94)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5141 u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2745 113),(R Z6048 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3564,(R (R Z6819 u68 68) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7007 u99 99) u118 118),(R u65 Z31 65)⟩,⟨Z960,(R Z4761 u106 106),(R Z7817 u118 118),Z960⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5439,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3031 63),Z6244,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R Z4062 u76 76),(R (R Z7143 u99 99) u118 118),Z300⟩,⟨Z1187,Z4901,Z1187,Z1187⟩,⟨Z2349,(R Z5689 u106 106),Z2349,Z2349⟩,⟨(R u63 Z3235 63),(R Z6483 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4244,(R (R Z7317 u88 88) u116 116),(R u15 Z517 15)⟩,⟨Z1394,(R (R Z5040 u76 76) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2532 113),Z5871,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R Z6711 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),Z4546,(R Z7576 u118 118),(R u15 Z730 15)⟩,⟨(R Z1629 u30 30),(R Z5177 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z2841 127),Z6087,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3616,(R (R Z6872 u68 68) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7041,(R u65 Z69 65)⟩,⟨Z979,Z4781,Z979,Z979⟩,⟨(R Z2133 u106 106),Z5463,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,(R Z6314 u99 99),Z3086,Z3086⟩⟩,⟨⟨Z353,(R Z4110 u76 76),(R Z7172 u118 118),Z353⟩,⟨(R u26 Z1238 26),(R Z4922 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u38 Z2365 38),(R Z5733 u106 106),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3257 127),(R (R Z6562 u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4352,(R Z7398 u88 88),(R Z587 u44 44)⟩,⟨Z1413,(R Z5066 u106 106),Z1413,Z1413⟩,⟨(R u49 Z2548 49),(R Z5983 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R Z6736 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),(R Z4657 u106 106),(R (R Z7649 u98 98) u116 116),(R u79 Z751 79)⟩,⟨Z1782,(R Z5215 u106 106),Z1782,Z1782⟩,⟨(R Z2883 u40 40),(R Z6130 u98 98),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3672,(R Z6898 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z158,(R Z3976 u76 76),(R (R Z7085 u88 88) u98 98),Z158⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4835,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2189,Z5504,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6388 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4158,(R Z7218 u99 99),(R u1 Z411 1)⟩,⟨(R u26 Z1296 26),(R Z4964 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5750,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z6595 u99 99) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R (R Z7502 u88 88) u98 98),(R u79 Z657 79)⟩,⟨(R Z1471 u30 30),Z5101,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2660,(R (R Z6019 u68 68) u116 116),Z2660,Z2660⟩,⟨Z3500,(R (R Z6765 u68 68) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z768 15),Z4708,(R Z7687 u118 118),(R u15 Z768 15)⟩,⟨Z1923,Z5254,Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6166,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3722,Z6934,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z6978,(R u65 Z19 65)⟩,⟨(R u86 Z903 86),(R Z4745 u76 76),(R (R Z7768 u98 98) u118 118),(R u86 Z903 86)⟩,⟨(R u104 Z2013 104),Z5299,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3002,Z6219,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),Z4032,(R Z7115 u116 116),(R u65 Z239 65)⟩,⟨Z1133,(R Z4885 u106 106),Z1133,Z1133⟩,⟨Z2326,Z5648,Z2326,Z2326⟩,⟨(R Z3203 u30 30),Z6446,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u26 Z475 26),Z4222,Z7282,(R u26 Z475 26)⟩,⟨Z1370,(R Z5007 u76 76),Z1370,Z1370⟩,⟨(R u49 Z2511 49),Z5853,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3335,(R Z6690 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z710,(R Z4526 u106 106),(R (R Z7544 u88 88) u118 118),Z710⟩,⟨Z1553,Z5145,Z1553,Z1553⟩,⟨(R Z2775 u22 22),Z6055,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3574,(R (R Z6827 u68 68) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7015,(R u1 Z36 1)⟩,⟨Z966,Z4765,(R (R Z7840 u116 116) u118 118),Z966⟩,⟨Z2087,Z5443,Z2087,Z2087⟩,⟨(R u127 Z3049 127),(R Z6256 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4077 u76 76),(R Z7149 u116 116),(R u15 Z309 15)⟩,⟨Z1191,(R Z4906 u76 76),Z1191,Z1191⟩,⟨(R u38 Z2353 38),Z5703,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3241 63),(R (R Z6535 u98 98) u99 99),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4252,Z7339,(R u15 Z529 15)⟩,⟨(R u26 Z1398 26),(R Z5049 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2536 113),Z5951,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,(R Z6715 u68 68),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),(R Z4624 u106 106),(R Z7596 u98 98),(R u15 Z735 15)⟩,⟨(R u94 Z1645 94),Z5184,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u127 Z2850 127),(R Z6092 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,(R Z6880 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,Z7049,(R u1 Z90 1)⟩,⟨Z983,Z4801,Z983,Z983⟩,⟨Z2142,Z5487,Z2142,Z2142⟩,⟨(R Z3095 u44 44),(R Z6344 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z365,(R Z4116 u76 76),(R Z7185 u116 116),Z365⟩,⟨Z1273,(R (R Z4930 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2371,(R Z5737 u106 106),Z2371,Z2371⟩,⟨(R u127 Z3261 127),(R Z6567 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4356,(R Z7424 u98 98),(R Z591 u44 44)⟩,⟨Z1429,Z5071,Z1429,Z1429⟩,⟨(R u113 Z2576 113),(R (R Z5992 u68 68) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,(R Z6744 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),(R Z4668 u106 106),(R Z7659 u99 99),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),Z5220,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,Z6139,Z2912,Z2912⟩,⟨Z3684,Z6904,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3982,(R Z7091 u88 88),(R Z167 u36 36)⟩,⟨Z1038,(R Z4842 u106 106),Z1038,Z1038⟩,⟨(R u108 Z2219 108),Z5508,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3151 127),(R Z6398 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,Z7226,(R u65 Z434 65)⟩,⟨(R u26 Z1303 26),(R (R Z4984 u76 76) u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5824,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6600 u99 99),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z669,Z4458,(R (R Z7509 u88 88) u116 116),Z669⟩,⟨(R u94 Z1481 94),Z5122,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2671 u36 36),(R Z6026 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3519,(R (R Z6777 u68 68) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z792 79),Z4716,(R (R (R Z7739 u98 98) u99 99) u118 118),(R u79 Z792 79)⟩,⟨(R u38 Z1932 38),Z5260,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2965,Z6172,Z2965,Z2965⟩,⟨Z3737,(R Z6946 u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R (R Z6992 u98 98) u99 99),(R u65 Z23 65)⟩,⟨Z922,(R Z4749 u76 76),(R Z7793 u99 99),Z922⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5308,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6226 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z262 38),Z4040,(R Z7129 u98 98),(R u38 Z262 38)⟩,⟨Z1167,Z4890,Z1167,Z1167⟩,⟨Z2340,Z5652,Z2340,Z2340⟩,⟨Z3215,(R Z6456 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4228 u106 106),(R (R Z7290 u116 116) u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1381,(R Z5011 u76 76),Z1381,Z1381⟩,⟨(R u49 Z2524 49),Z5861,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6695 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u94 Z714 94),Z4534,(R (R Z7561 u88 88) u116 116),(R u94 Z714 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5168,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2814 63),(R Z6064 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R (R Z6844 u68 68) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7031 u116 116),(R u1 Z40 1)⟩,⟨Z971,Z4771,(R Z7850 u116 116),Z971⟩,⟨Z2107,Z5451,Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z6286 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4092 u76 76),(R Z7160 u116 116),(R u79 Z328 79)⟩,⟨Z1201,(R Z4913 u76 76),Z1201,Z1201⟩,⟨(R u38 Z2357 38),Z5707,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),(R Z6540 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4326,(R Z7356 u98 98),(R u79 Z555 79)⟩,⟨(R u26 Z1405 26),(R Z5053 u76 76),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2540 113),(R Z5959 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,(R Z6723 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z743 79),Z4636,(R Z7628 u118 118),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5188,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2860,Z6098,Z2860,Z2860⟩,⟨Z3639,(R Z6887 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R Z7054 u88 88),(R u65 Z126 65)⟩,⟨Z987,Z4809,Z987,Z987⟩,⟨Z2146,(R Z5491 u106 106),Z2146,Z2146⟩,⟨Z3101,(R Z6356 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z376 u40 40),Z4122,(R (R Z7206 u88 88) u99 99),(R Z376 u40 40)⟩,⟨(R Z1282 u90 90),(R Z4935 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2390,Z5742,Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R Z6579 u99 99),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4364,(R (R Z7450 u98 98) u116 116),(R u15 Z622 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5091,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2596 49),(R Z5998 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,(R Z6748 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),Z4680,Z7666,(R u15 Z760 15)⟩,⟨(R u38 Z1875 38),(R Z5240 u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2930 49),Z6154,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3699,(R Z6915 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3997,Z7095,(R u1 Z206 1)⟩,⟨(R u86 Z1051 86),Z4847,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2274 108),(R Z5601 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3162 127),(R Z6411 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,(R Z7236 u118 118),(R u65 Z446 65)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z4990 u76 76),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2454,Z5834,Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z6620 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z689,Z4470,(R (R Z7523 u88 88) u98 98),Z689⟩,⟨Z1499,Z5126,Z1499,Z1499⟩,⟨(R u49 Z2706 49),Z6032,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,(R (R Z6802 u68 68) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z811,Z4724,(R (R Z7745 u98 98) u116 116),Z811⟩,⟨(R u38 Z1942 38),Z5264,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2971,Z6186,Z2971,Z2971⟩,⟨Z3742,(R Z6953 u88 88),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R (R Z6998 u98 98) u116 116),(R u65 Z27 65)⟩,⟨Z949,Z4755,(R Z7813 u118 118),Z949⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5312,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3019 63),Z6231,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4048,(R (R Z7135 u98 98) u118 118),(R u86 Z285 86)⟩,⟨(R Z1177 u88 88),Z4897,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,Z5660,Z2344,Z2344⟩,⟨(R Z3224 u118 118),Z6470,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4236,(R Z7307 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1389,(R Z5035 u76 76),Z1389,Z1389⟩,⟨(R u113 Z2528 113),Z5867,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,(R (R Z6703 u116 116) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z719,Z4539,(R (R Z7565 u88 88) u116 116),Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5173 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2826 63),Z6070,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,(R (R (R Z6854 u68 68) u99 99) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7035 u116 116),(R u1 Z44 1)⟩,⟨Z975,(R Z4777 u106 106),Z975,Z975⟩,⟨Z2122,Z5458,Z2122,Z2122⟩,⟨Z3068,Z6298,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),(R Z4098 u76 76),(R Z7168 u118 118),(R u79 Z340 79)⟩,⟨(R Z1205 u22 22),(R Z4917 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2361,Z5728,Z2361,Z2361⟩,⟨(R u127 Z3252 127),(R Z6556 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z567,(R Z4344 u106 106),(R (R Z7368 u99 99) u118 118),Z567⟩,⟨(R u26 Z1409 26),Z5058,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2544 49),(R Z5970 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,(R Z6730 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z747 79),Z4646,(R (R Z7643 u98 98) u99 99),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2872,Z6106,Z2872,Z2872⟩,⟨Z3647,(R Z6892 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z147,Z3958,Z7067,Z147⟩,⟨Z998,Z4826,Z998,Z998⟩,⟨Z2156,Z5498,Z2156,Z2156⟩,⟨(R u108 Z3113 108),(R (R Z6366 u88 88) u99 99),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u104 Z383 104),Z4140,(R (R Z7213 u88 88) u118 118),(R u104 Z383 104)⟩,⟨Z1287,(R Z4955 u76 76),Z1287,Z1287⟩,⟨(R Z2398 u102 102),Z5746,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),(R Z6588 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R Z7489 u88 88),(R u79 Z645 79)⟩,⟨Z1464,Z5097,Z1464,Z1464⟩,⟨(R u113 Z2633 113),(R Z6014 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R (R Z6754 u68 68) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z764 15),Z4696,(R Z7683 u118 118),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),Z5245,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6159 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3710,(R Z6922 u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4004,(R Z7104 u116 116),(R u65 Z221 65)⟩,⟨(R u86 Z1058 86),Z4853,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2295,Z5607,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6428,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4194,(R Z7253 u98 98),(R u65 Z452 65)⟩,⟨Z1341,(R Z4997 u76 76),Z1341,Z1341⟩,⟨(R Z2478 u40 40),(R Z5843 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3317,Z6626,Z3317,Z3317⟩⟩,⟨⟨(R Z695 u30 30),Z4496,(R (R (R Z7529 u88 88) u98 98) u118 118),(R Z695 u30 30)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5135,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2738 113),Z6040,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3546,(R Z6806 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u76 76),(R (R Z7756 u98 98) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5285 u106 106),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2979,(R Z6196 u98 98),Z2979,Z2979⟩,⟨Z3760,(R Z6958 u88 88),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R Z6973 u99 99),(R u1 Z9 1)⟩,⟨Z864,(R Z4740 u76 76),(R Z7765 u98 98),Z864⟩,⟨(R Z2002 u40 40),(R Z5295 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u26 Z2985 26),Z6210,(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4024 u106 106),Z7110,(R u65 Z233 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z4858,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2317,Z5639,Z2317,Z2317⟩,⟨(R Z3199 u30 30),(R Z6442 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u26 Z471 26),Z4209,Z7268,(R u26 Z471 26)⟩,⟨Z1364,(R Z5004 u76 76),Z1364,Z1364⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5850 u106 106),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3324,(R Z6667 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z707 94),Z4512,(R Z7540 u88 88),(R u94 Z707 94)⟩,⟨(R u94 Z1542 94),Z5142,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2750 u118 118),Z6050,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3566,(R Z6821 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,Z7012,(R u65 Z32 65)⟩,⟨Z961,Z4762,(R Z7837 u116 116),Z961⟩,⟨Z2083,Z5440,Z2083,Z2083⟩,⟨(R u63 Z3036 63),Z6246,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4064 u76 76),(R Z7144 u99 99),(R u15 Z302 15)⟩,⟨Z1188,Z4902,Z1188,Z1188⟩,⟨(R u38 Z2350 38),(R Z5690 u106 106),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3237 63),(R Z6486 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4246,(R (R Z7318 u88 88) u118 118),(R u15 Z518 15)⟩,⟨(R u26 Z1395 26),(R (R Z5041 u76 76) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2533 113),Z5872,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z6712 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z731 15),Z4548,(R (R Z7588 u98 98) u99 99),(R u15 Z731 15)⟩,⟨(R Z1630 u30 30),Z5178,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u127 Z2846 127),Z6088,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,(R Z6873 u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3876,(R Z7043 u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z980,Z4782,Z980,Z980⟩,⟨(R Z2134 u106 106),(R Z5481 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u44 44),Z6336,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z354,(R Z4112 u76 76),(R Z7174 u88 88),Z354⟩,⟨(R u26 Z1241 26),(R Z4924 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u38 Z2366 38),(R Z5734 u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3258 127),(R (R Z6563 u98 98) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4353,(R (R Z7401 u88 88) u98 98),(R Z588 u44 44)⟩,⟨Z1414,Z5067,Z1414,Z1414⟩,⟨(R u49 Z2549 49),(R Z5984 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R (R Z6738 u68 68) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),(R Z4659 u106 106),(R (R Z7650 u98 98) u118 118),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5216,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2884 u40 40),(R Z6131 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3680,(R Z6899 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3978,(R (R Z7086 u88 88) u99 99),(R Z163 u36 36)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4836,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z2212 u44 44),Z5505,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z6390 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4160,Z7223,(R u1 Z414 1)⟩,⟨(R u26 Z1297 26),(R Z4965 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5751,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z6596 u99 99) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R (R Z7503 u88 88) u99 99),(R u79 Z658 79)⟩,⟨(R u94 Z1478 94),Z5116,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2665,(R (R Z6022 u68 68) u118 118),Z2665,Z2665⟩,⟨Z3501,(R Z6767 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z786 79),Z4710,(R (R Z7733 u98 98) u99 99),(R u79 Z786 79)⟩,⟨(R u38 Z1929 38),Z5255,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2956 113),Z6167,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3724,(R Z6936 u98 98),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z6979 u116 116),(R u65 Z20 65)⟩,⟨(R u86 Z909 86),(R Z4746 u76 76),(R Z7772 u99 99),(R u86 Z909 86)⟩,⟨(R Z2029 u99 99),Z5300,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z3012 u106 106),Z6220,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z247,Z4034,(R Z7116 u118 118),Z247⟩,⟨Z1153,(R Z4886 u106 106),Z1153,Z1153⟩,⟨Z2329,Z5649,Z2329,Z2329⟩,⟨Z3209,Z6448,Z3209,Z3209⟩⟩,⟨⟨(R u26 Z476 26),Z4224,(R Z7287 u116 116),(R u26 Z476 26)⟩,⟨Z1371,(R Z5008 u76 76),Z1371,Z1371⟩,⟨(R u49 Z2515 49),Z5857,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3341,(R Z6691 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u94 Z711 94),(R Z4528 u106 106),(R Z7553 u88 88),(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5146,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2806,Z6056,Z2806,Z2806⟩,⟨Z3575,(R Z6828 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7023,(R u1 Z37 1)⟩,⟨Z967,Z4766,(R Z7841 u116 116),Z967⟩,⟨Z2095,(R Z5447 u106 106),Z2095,Z2095⟩,⟨(R u127 Z3050 127),Z6264,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4078 u76 76),(R Z7150 u118 118),(R u15 Z315 15)⟩,⟨Z1192,(R Z4908 u76 76),Z1192,Z1192⟩,⟨Z2354,Z5704,Z2354,Z2354⟩,⟨(R u63 Z3242 63),(R (R Z6536 u98 98) u99 99),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4318,(R Z7340 u116 116),(R u15 Z531 15)⟩,⟨Z1400,(R Z5050 u76 76),Z1400,Z1400⟩,⟨(R u113 Z2537 113),(R Z5954 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R (R Z6717 u68 68) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z737 15),Z4628,(R Z7604 u99 99),(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),Z5185,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2852 127),(R Z6094 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3632,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7050 u116 116),(R u1 Z91 1)⟩,⟨Z984,Z4802,Z984,Z984⟩,⟨Z2143,(R Z5488 u106 106),Z2143,Z2143⟩,⟨(R Z3096 u44 44),Z6346,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z370,(R Z4117 u76 76),(R Z7202 u88 88),Z370⟩,⟨Z1274,(R Z4932 u76 76),Z1274,Z1274⟩,⟨Z2377,Z5738,Z2377,Z2377⟩,⟨(R u127 Z3262 127),(R Z6568 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z618,Z4358,Z7426,Z618⟩,⟨Z1438,Z5072,Z1438,Z1438⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R Z5994 u68 68) u99 99),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3462,(R (R Z6745 u68 68) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z757 79),(R Z4672 u106 106),Z7663,(R u79 Z757 79)⟩,⟨Z1871,Z5221,Z1871,Z1871⟩,⟨(R u49 Z2920 49),Z6140,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3686,Z6905,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z194,Z3984,(R (R Z7092 u88 88) u116 116),Z194⟩,⟨(R Z1045 u22 22),Z4843,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2231,(R Z5591 u106 106),Z2231,Z2231⟩,⟨(R u127 Z3152 127),(R Z6399 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4173,(R Z7228 u98 98),(R u65 Z437 65)⟩,⟨(R u26 Z1304 26),(R Z4987 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5828,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),Z6615,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z671,Z4460,(R (R Z7510 u88 88) u118 118),Z671⟩,⟨(R u94 Z1482 94),Z5123,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2672 u36 36),(R Z6027 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3524,(R (R Z6794 u68 68) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z793 79),Z4718,(R (R Z7740 u98 98) u99 99),(R u79 Z793 79)⟩,⟨(R u38 Z1933 38),(R Z5261 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2966,Z6174,Z2966,Z2966⟩,⟨Z3738,(R Z6947 u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z6993 u98 98),(R u65 Z24 65)⟩,⟨Z940,(R Z4750 u76 76),Z7804,Z940⟩,⟨(R u104 Z2064 104),Z5309,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6227 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z268 u22 22),Z4042,(R Z7131 u98 98),(R Z268 u22 22)⟩,⟨Z1168,Z4891,Z1168,Z1168⟩,⟨Z2341,Z5655,Z2341,Z2341⟩,⟨(R u94 Z3216 94),(R Z6458 u99 99),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4230,(R Z7291 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1382,(R (R Z5029 u76 76) u106 106),Z1382,Z1382⟩,⟨(R u113 Z2525 113),Z5863,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,(R Z6696 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z715,Z4536,(R (R Z7562 u88 88) u118 118),Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5170,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2815 63),(R Z6066 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,(R (R (R Z6845 u68 68) u98 98) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7032 u118 118),(R u1 Z41 1)⟩,⟨Z972,Z4772,(R Z7851 u118 118),Z972⟩,⟨Z2108,Z5452,Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z6288 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4093 u76 76) u106 106),(R Z7161 u118 118),(R u79 Z331 79)⟩,⟨Z1202,(R (R Z4914 u76 76) u106 106),Z1202,Z1202⟩,⟨Z2358,(R Z5725 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z6546 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4328,(R (R Z7359 u98 98) u116 116),(R u79 Z556 79)⟩,⟨(R u26 Z1406 26),(R Z5054 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2541,(R Z5962 u68 68),Z2541,Z2541⟩,⟨Z3434,(R Z6727 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),Z4638,Z7629,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5189,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2863,Z6099,Z2863,Z2863⟩,⟨Z3641,Z6888,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,Z7055,(R u65 Z128 65)⟩,⟨Z988,Z4810,Z988,Z988⟩,⟨Z2153,(R Z5492 u106 106),Z2153,Z2153⟩,⟨(R u108 Z3107 108),(R (R Z6362 u88 88) u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z377 u40 40),Z4124,(R Z7207 u88 88),(R Z377 u40 40)⟩,⟨(R Z1283 u90 90),(R Z4936 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5743,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R Z6580 u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4366,(R (R Z7451 u98 98) u118 118),(R u15 Z633 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5094,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2597 49),(R Z6006 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R (R Z6750 u68 68) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z761 15),Z4684,(R Z7676 u118 118),(R u15 Z761 15)⟩,⟨(R u38 Z1879 38),Z5241,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2932 49),Z6155,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,Z6916,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3998,(R Z7097 u98 98),(R u1 Z211 1)⟩,⟨(R u86 Z1052 86),Z4848,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5604,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6412 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4180,Z7237,(R u65 Z447 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z4991 u76 76),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5839 u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3299 127),(R Z6622 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4472,(R (R Z7525 u88 88) u98 98),(R Z692 u30 30)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5127,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2707 49),Z6034,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,(R (R (R Z6803 u68 68) u88 88) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4726,(R (R Z7746 u98 98) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1943 38),Z5265,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2972 26),Z6187,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3756,(R Z6955 u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R (R Z6999 u98 98) u118 118),(R u65 Z28 65)⟩,⟨Z950,Z4756,Z7814,Z950⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5431,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3023 63),Z6232,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4052 u76 76),(R Z7136 u98 98),(R u86 Z287 86)⟩,⟨(R Z1179 u88 88),Z4898,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z5661,Z2345,Z2345⟩,⟨(R u63 Z3232 63),Z6472,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4238,(R Z7308 u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1390,(R (R Z5037 u76 76) u106 106),Z1390,Z1390⟩,⟨(R u113 Z2529 113),Z5868,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R (R Z6704 u116 116) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z726 15),Z4540,(R (R Z7566 u88 88) u118 118),(R u15 Z726 15)⟩,⟨Z1606,(R Z5174 u106 106),Z1606,Z1606⟩,⟨(R u127 Z2834 127),Z6071,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,(R (R Z6861 u68 68) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7036 u118 118),(R u1 Z45 1)⟩,⟨Z976,Z4778,Z976,Z976⟩,⟨Z2125,Z5460,Z2125,Z2125⟩,⟨Z3071,Z6302,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),(R Z4100 u76 76),Z7169,(R u79 Z343 79)⟩,⟨(R Z1208 u22 22),(R Z4918 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u38 Z2362 38),Z5730,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3253 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,Z4346,Z7387,Z576⟩,⟨(R u26 Z1410 26),Z5060,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2545 49),(R (R Z5976 u68 68) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3445,(R Z6731 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z748 79),Z4648,(R Z7644 u98 98),(R u79 Z748 79)⟩,⟨(R u38 Z1729 38),Z5209,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2877,(R Z6114 u88 88),Z2877,Z2877⟩,⟨Z3649,Z6893,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z149,Z3959,(R Z7068 u88 88),Z149⟩,⟨(R (R Z1017 u68 68) u88 88),Z4827,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R Z2158 u44 44),Z5499,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u108 Z3116 108),(R (R Z6368 u88 88) u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u104 Z394 104),Z4144,(R Z7214 u88 88),(R u104 Z394 104)⟩,⟨(R u26 Z1290 26),(R (R Z4959 u76 76) u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5747,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R (R Z6590 u99 99) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4428,(R (R Z7491 u88 88) u98 98),(R u79 Z646 79)⟩,⟨(R Z1468 u30 30),Z5098,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2635 113),(R Z6015 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z6760 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z765 15),Z4698,Z7684,(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),Z5246,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6162 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3716,(R Z6923 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R Z7105 u118 118),(R u65 Z225 65)⟩,⟨Z1075,Z4854,Z1075,Z1075⟩,⟨Z2300,Z5628,Z2300,Z2300⟩,⟨Z3175,Z6434,Z3175,Z3175⟩⟩,⟨⟨Z455,Z4196,(R (R Z7254 u98 98) u116 116),Z455⟩,⟨Z1343,(R Z4998 u76 76),Z1343,Z1343⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5845 u106 106),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3318,Z6659,Z3318,Z3318⟩⟩,⟨⟨(R Z696 u30 30),Z4500,(R (R Z7530 u88 88) u98 98),(R Z696 u30 30)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5136,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2739 113),Z6042,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3547,(R (R Z6808 u68 68) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4734 u76 76),(R (R Z7757 u98 98) u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,Z5288,Z1977,Z1977⟩,⟨(R u26 Z2980 26),(R Z6198 u99 99),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3761,Z6959,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3767,Z6974,(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R Z4743 u76 76),(R (R (R Z7766 u98 98) u116 116) u118 118),(R Z887 u22 22)⟩,⟨(R u104 Z2006 104),(R Z5296 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2986,Z6212,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z237 65),Z4026,Z7112,(R u65 Z237 65)⟩,⟨Z1129,Z4879,Z1129,Z1129⟩,⟨Z2318,Z5643,Z2318,Z2318⟩,⟨(R Z3200 u30 30),(R Z6443 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z472,Z4210,(R Z7269 u116 116),Z472⟩,⟨Z1366,(R (R Z5005 u76 76) u106 106),Z1366,Z1366⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5851 u106 106),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3325,(R Z6668 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z708,Z4522,(R Z7542 u88 88),Z708⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5143,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u38 Z2765 38),Z6051,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3569,(R Z6825 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R Z7013 u116 116),(R u65 Z34 65)⟩,⟨Z964,Z4763,(R Z7838 u118 118),Z964⟩,⟨Z2084,Z5441,Z2084,Z2084⟩,⟨(R u63 Z3037 63),Z6248,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4072 u76 76),Z7146,(R u15 Z305 15)⟩,⟨Z1189,Z4903,Z1189,Z1189⟩,⟨Z2351,Z5694,Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z6488 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4248,(R Z7333 u98 98),(R u15 Z519 15)⟩,⟨(R u26 Z1396 26),(R Z5047 u76 76),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2534 113),(R Z5915 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z6713 u68 68),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),Z4550,(R (R Z7594 u98 98) u116 116),(R u15 Z732 15)⟩,⟨Z1631,Z5179,Z1631,Z1631⟩,⟨(R u127 Z2847 127),(R Z6090 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,(R (R Z6878 u68 68) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R Z7044 u99 99),Z88⟩,⟨Z981,Z4783,Z981,Z981⟩,⟨Z2135,Z5484,Z2135,Z2135⟩,⟨Z3093,(R Z6338 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z356,(R Z4114 u76 76),Z7176,Z356⟩,⟨(R u26 Z1242 26),(R Z4925 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2367,(R Z5735 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R (R Z6564 u98 98) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4354,(R Z7403 u88 88),(R Z589 u44 44)⟩,⟨Z1425,Z5069,Z1425,Z1425⟩,⟨(R u49 Z2550 49),(R (R Z5990 u68 68) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R (R Z6739 u68 68) u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),(R Z4660 u106 106),(R Z7651 u98 98),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5218,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2885 u40 40),(R Z6132 u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3682,Z6900,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3980,(R Z7087 u88 88),(R Z164 u36 36)⟩,⟨Z1023,Z4837,Z1023,Z1023⟩,⟨(R Z2214 u44 44),Z5506,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),(R (R Z6394 u88 88) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4164 u106 106),(R Z7224 u116 116),(R u1 Z415 1)⟩,⟨(R u26 Z1298 26),(R Z4979 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5752,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6598 u99 99),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4454,(R Z7504 u88 88),(R u79 Z659 79)⟩,⟨(R u94 Z1479 94),Z5119,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2668 u36 36),(R (R Z6023 u68 68) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3505,(R (R Z6769 u68 68) u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z787 79),Z4712,(R (R Z7735 u98 98) u99 99),(R u79 Z787 79)⟩,⟨(R u38 Z1930 38),Z5256,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2958 113),Z6168,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3733,Z6938,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z6980 u118 118),(R u65 Z21 65)⟩,⟨(R Z914 u90 90),(R Z4747 u76 76),(R Z7786 u99 99),(R Z914 u90 90)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5302,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z3013 u90 90),(R Z6222 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z251 38),Z4036,Z7117,(R u38 Z251 38)⟩,⟨Z1154,(R Z4887 u106 106),Z1154,Z1154⟩,⟨Z2330,Z5650,Z2330,Z2330⟩,⟨(R u94 Z3210 94),(R Z6454 u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4225 u106 106),(R Z7288 u118 118),(R u26 Z478 26)⟩,⟨Z1375,(R Z5009 u76 76),Z1375,Z1375⟩,⟨(R u49 Z2516 49),Z5858,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3351,(R Z6693 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z712,Z4530,(R (R Z7555 u88 88) u118 118),Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5147,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2808 63),(R Z6062 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3578,(R (R Z6840 u68 68) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R Z7024 u116 116),(R u1 Z38 1)⟩,⟨Z969,Z4767,(R Z7842 u118 118),Z969⟩,⟨Z2104,Z5448,Z2104,Z2104⟩,⟨(R u127 Z3051 127),Z6272,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4079 u76 76),Z7151,(R u15 Z318 15)⟩,⟨Z1199,(R Z4909 u76 76),Z1199,Z1199⟩,⟨Z2355,Z5705,Z2355,Z2355⟩,⟨(R u63 Z3244 63),(R Z6538 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4320,(R Z7341 u118 118),(R u79 Z550 79)⟩,⟨Z1401,(R Z5051 u76 76),Z1401,Z1401⟩,⟨(R u113 Z2538 113),(R Z5955 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R Z6719 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),Z4632,Z7622,(R u15 Z741 15)⟩,⟨Z1659,Z5186,Z1659,Z1659⟩,⟨Z2855,(R Z6095 u118 118),Z2855,Z2855⟩,⟨Z3633,(R (R Z6883 u68 68) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z7051 u118 118),(R u1 Z92 1)⟩,⟨Z985,(R Z4806 u106 106),Z985,Z985⟩,⟨Z2144,(R Z5489 u106 106),Z2144,Z2144⟩,⟨(R Z3097 u44 44),(R Z6350 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z374,(R Z4119 u76 76),(R Z7203 u88 88),Z374⟩,⟨Z1277,(R Z4933 u76 76),Z1277,Z1277⟩,⟨Z2378,Z5739,Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z6570 u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4360,Z7430,(R u15 Z620 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5089,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2594,(R (R Z5995 u68 68) u99 99),Z2594,Z2594⟩,⟨Z3463,(R (R Z6746 u68 68) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z758,Z4676,(R Z7664 u116 116),Z758⟩,⟨(R u38 Z1873 38),Z5235,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2921 49),Z6146,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3688,(R Z6907 u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3990,(R (R Z7093 u88 88) u118 118),(R u1 Z195 1)⟩,⟨(R Z1046 u22 22),Z4845,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2241 u99 99),Z5596,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3153 127),Z6402,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4175,Z7230,(R u65 Z440 65)⟩,⟨(R u26 Z1308 26),(R Z4988 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5832,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),Z6616,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z676,Z4464,(R Z7511 u88 88),Z676⟩,⟨Z1491,Z5124,Z1491,Z1491⟩,⟨(R Z2673 u36 36),Z6030,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3525,(R (R (R Z6796 u68 68) u88 88) u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z794 79),Z4720,(R Z7742 u98 98),(R u79 Z794 79)⟩,⟨(R u38 Z1934 38),Z5262,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2968,(R Z6180 u88 88),Z2968,Z2968⟩,⟨Z3739,(R (R Z6949 u88 88) u98 98),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z6995 u98 98),(R u65 Z25 65)⟩,⟨Z941,Z4751,Z7807,Z941⟩,⟨(R u104 Z2065 104),Z5310,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6228 u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z276 86),Z4044,(R Z7133 u98 98),(R u86 Z276 86)⟩,⟨Z1174,Z4893,Z1174,Z1174⟩,⟨Z2342,(R Z5656 u106 106),Z2342,Z2342⟩,⟨(R u94 Z3219 94),(R Z6460 u99 99),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4232,(R Z7292 u118 118),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1387,(R Z5032 u76 76),Z1387,Z1387⟩,⟨(R u113 Z2526 113),Z5864,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z6700,Z3357,Z3357⟩⟩,⟨⟨(R u94 Z716 94),Z4537,(R Z7563 u88 88),(R u94 Z716 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5171,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2820 63),(R Z6067 u99 99),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3593,(R (R (R Z6846 u68 68) u98 98) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,Z7033,(R u1 Z42 1)⟩,⟨Z973,Z4773,(R (R Z7852 u116 116) u118 118),Z973⟩,⟨Z2109,Z5453,Z2109,Z2109⟩,⟨(R u127 Z3062 127),Z6290,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4095 u76 76) u106 106),Z7162,(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),(R Z4915 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u38 Z2359 38),Z5726,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3250 127),(R Z6548 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4340,(R (R Z7360 u98 98) u118 118),(R u79 Z557 79)⟩,⟨(R u26 Z1407 26),(R Z5055 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2542 49),(R Z5963 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3436,(R (R Z6728 u68 68) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z745 79),Z4640,(R Z7631 u116 116),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5190,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2866,Z6100,Z2866,Z2866⟩,⟨Z3642,Z6889,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3885,(R Z7058 u98 98),(R (R Z139 u68 68) u99 99)⟩,⟨Z989,Z4811,Z989,Z989⟩,⟨Z2154,(R Z5493 u106 106),Z2154,Z2154⟩,⟨(R u108 Z3109 108),(R (R Z6363 u88 88) u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z378 u40 40),Z4130,(R Z7211 u88 88),(R Z378 u40 40)⟩,⟨(R Z1285 u90 90),(R Z4953 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5744,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R Z6586 u99 99),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4368,Z7485,(R u15 Z634 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5095 u106 106),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2598 49),(R Z6007 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R Z6751 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z762 15),Z4688,Z7677,(R u15 Z762 15)⟩,⟨Z1911,Z5243,Z1911,Z1911⟩,⟨(R u113 Z2940 113),Z6156,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3704,(R Z6918 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4000,(R Z7098 u99 99),(R u1 Z212 1)⟩,⟨(R u86 Z1053 86),Z4851,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5605,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3164 127),(R Z6414 u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,(R Z7249 u98 98),(R u65 Z449 65)⟩,⟨(R (R u26 Z1313 26) u30 30),(R Z4994 u76 76),(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5840 u106 106),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3300 127),(R Z6623 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z693,(R Z4488 u106 106),(R (R Z7527 u88 88) u98 98),Z693⟩,⟨(R u94 Z1529 94),(R Z5131 u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2717 49),Z6036,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3543,(R (R (R Z6804 u68 68) u88 88) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4728,(R Z7747 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1944 38),Z5266,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2977,(R Z6194 u98 98),Z2977,Z2977⟩,⟨Z3758,(R (R Z6956 u88 88) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7000 u98 98),(R u65 Z29 65)⟩,⟨Z951,Z4757,(R (R Z7815 u116 116) u118 118),Z951⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5432,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3024 63),Z6236,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4054 u76 76),(R Z7139 u99 99),(R u86 Z290 86)⟩,⟨(R Z1180 u88 88),Z4899,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,Z5662,Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z6480,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4240,(R (R Z7310 u88 88) u98 98),Z512⟩,⟨Z1392,(R (R Z5038 u76 76) u106 106),Z1392,Z1392⟩,⟨(R u113 Z2530 113),Z5869,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,(R Z6706 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z727 15),Z4542,(R Z7568 u98 98),(R u15 Z727 15)⟩,⟨(R Z1627 u30 30),(R Z5175 u106 106),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u127 Z2837 127),Z6079,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3614,(R Z6862 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7039 u88 88),(R u65 Z66 65)⟩,⟨Z977,Z4779,Z977,Z977⟩,⟨(R Z2130 u106 106),Z5461,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3073,(R Z6310 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z346 79),(R Z4104 u76 76),(R (R Z7170 u116 116) u118 118),(R u79 Z346 79)⟩,⟨Z1235,(R Z4919 u76 76),Z1235,Z1235⟩,⟨(R u38 Z2363 38),Z5731,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3254 127),(R (R Z6559 u98 98) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,Z4348,Z7394,Z579⟩,⟨Z1411,Z5061,Z1411,Z1411⟩,⟨(R u49 Z2546 49),(R Z5978 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,(R (R Z6734 u68 68) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),(R Z4652 u106 106),(R Z7646 u98 98),(R u79 Z749 79)⟩,⟨(R u38 Z1730 38),Z5210,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2880 u40 40),(R Z6115 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z152,Z3970,(R Z7082 u88 88),Z152⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4831 u106 106),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z2159 u44 44),Z5500,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3119 u116 116),(R Z6379 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4146,Z7215,(R (R Z400 u68 68) u88 88)⟩,⟨(R u26 Z1291 26),(R Z4962 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5748,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z6591 u99 99) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R (R Z7499 u88 88) u118 118),(R u79 Z648 79)⟩,⟨(R Z1469 u30 30),Z5099,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6016 u68 68),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3496,(R (R Z6761 u68 68) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z766 15),Z4700,(R (R Z7685 u116 116) u118 118),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),Z5247,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),(R Z6163 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3718,(R Z6929 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4006,Z7106,(R u65 Z226 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z4855,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2312,(R Z5632 u106 106),Z2312,Z2312⟩,⟨Z3177,Z6435,Z3177,Z3177⟩⟩,⟨⟨Z459,Z4204,(R (R Z7255 u98 98) u118 118),Z459⟩,⟨Z1357,(R Z4999 u76 76),Z1357,Z1357⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z5847 u106 106),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3319,Z6660,Z3319,Z3319⟩⟩,⟨⟨(R Z697 u30 30),Z4502,(R (R Z7535 u88 88) u99 99),(R Z697 u30 30)⟩,⟨(R u94 Z1536 94),Z5137,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2743 113),Z6044,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3550,(R (R Z6816 u68 68) u118 118),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4736 u76 76),(R Z7758 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,(R Z5292 u106 106),Z1989,Z1989⟩,⟨(R u26 Z2981 26),(R Z6199 u99 99),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3762,(R Z6961 u98 98),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37260 ok37260)
