import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s15674 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 882780298319101960) (lf 155653) (lf 155653)) (lf 59927477755949) (lf 778331) (lf 113262784528456)) (node (node (lf 94568470102148) (lf 7674611236765148987428) (lf 94568470102148) (lf 94568470102148)) (lf 1405154423445291048) (lf 16040943791) (lf 1080958476085526572)) (node (node (lf 1220745) (lf 891813885987192880) (lf 1220745) (lf 1220745)) (lf 1477224663142137864) (lf 1056887) (lf 116560715481146)) (node (node (lf 1466531) (lf 8117459212916736180292) (lf 1466531) (lf 1466531)) (lf 12544200348022960848916) (lf 3293511) (lf 105014769352746))) (node (node (node (lf 1409359877) (lf 8117513223126915891208) (lf 1409359877) (lf 1409359877)) (lf 26941189365801) (lf 942181) (lf 12214255632)) (node (node (lf 26940249612297) (lf 8117396144929766834212) (lf 26940249612297) (lf 26940249612297)) (lf 9224227823600260169882) (lf 16577880243) (lf 8265069181109560524844)) (node (node (lf 14698373275) (lf 936859778536783920) (lf 14698373275) (lf 14698373275)) (lf 7315628101) (lf 8658067553) (lf 131955623329876)) (node (node (lf 88859811084653856798556166) (lf 936859780415881290) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076798001593970114710) (lf 3408225) (lf 909832140035276850))) (node (node (node (lf 1105927) (lf 945837291111579668) (lf 1105927) (lf 1105927)) (lf 1089973376620322978) (lf 2023655) (lf 1008919572671741968)) (node (node (lf 12013756563) (lf 8117477209723059650596) (lf 12013756563) (lf 12013756563)) (lf 138551150198940) (lf 16577781975) (lf 123156980039726)) (node (node (lf 14832607389) (lf 8117504239017405317170) (lf 14832607389) (lf 14832607389)) (lf 5436465169) (lf 3178773) (lf 860290892048072712)) (node (lf 31338833158153) (lf 9224371956933029675162) (lf 3449251) (lf 909834889686761540))) (node (node (node (lf 79791760605864921497911300) (lf 8117477200926966628372) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 31339772796967) (lf 16040943787) (lf 6715398561528040243240)) (node (node (lf 5838921751) (lf 936842186350526506) (lf 5838921751) (lf 5838921751)) (lf 14228693186) (lf 16980598971) (lf 14362001460)) (node (node (lf 1564823) (lf 8117513249515194957880) (lf 1564823) (lf 1564823)) (lf 131956429430990) (lf 3162407) (lf 105014366699556)) (node (lf 129204227498123) (lf 68725718556701) (lf 1597492) (lf 666607518889443336)))) (node (node (node (node (lf 1138821) (lf 74774038839304) (lf 1138821) (lf 1138821)) (lf 12684992677) (lf 1827035) (lf 981897981551394894)) (node (node (lf 94568470102148) (lf 846766893926055972) (lf 94568470102148) (lf 94568470102148)) (lf 94905178124558541550665754) (lf 111225898279995991998988336) (lf 11543314476)) (node (node (lf 1515657) (lf 882808885621522480) (lf 1515657) (lf 1515657)) (lf 1053962173398212802) (lf 2105583) (lf 14227767368)) (node (node (lf 88255274414891845003001860) (lf 7748569367438147846212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1810645) (lf 3440975) (lf 882810541734133802))) (node (node (node (lf 4630683653) (lf 6936714443421567451156) (lf 4630683653) (lf 4630683653)) (lf 62125695688721) (lf 1990887) (lf 13825064976)) (node (node (lf 10035389090457605750792) (lf 7453331372673524531236) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 68723570860085) (lf 16980533461) (lf 95662343880750)) (node (node (lf 10478164982626875818004) (lf 990906273405468720) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 114912858300615) (lf 17249050865) (lf 14630715482)) (node (node (lf 8486285992611741450374) (lf 8117513262709334491216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1843413) (lf 3514795) (lf 860290895269298232))) (node (node (node (lf 9597689991) (lf 7231952420594004721684) (lf 9597689991) (lf 9597689991)) (lf 33538930286643) (lf 16040911015) (lf 95667980976156)) (node (node (lf 46732801187861) (lf 8117513238520078680100) (lf 46732801187861) (lf 46732801187861)) (lf 1564859) (lf 206716776947830) (lf 927837188803641390)) (node (node (lf 270351) (lf 7674692312553558081592) (lf 270351) (lf 270351)) (lf 6510223433) (lf 3326229) (lf 860280997248581652)) (node (lf 11342766217) (lf 53332555817045) (lf 3219847) (lf 107764958199876))) (node (node (node (lf 92368171745412) (lf 8117513229723985657876) (lf 92368171745412) (lf 92368171745412)) (lf 101717107859607) (lf 1126030764498567338) (lf 100066832859176)) (node (node (lf 1761431) (lf 7674674290458467172394) (lf 1761431) (lf 1761431)) (lf 47834058006599) (lf 16846250171) (lf 16912449588)) (node (node (lf 6509830173) (lf 7674728343549600366652) (lf 6509830173) (lf 6509830173)) (lf 102158438020455122562727954) (lf 3195179) (lf 882810541331480612)) (node (lf 8633859947400709554314) (lf 139103053766869) (lf 13087752250) (lf 6936714436824497684488)))) (node (node (node (node (lf 1138823) (lf 7305757404690416893960) (lf 1138823) (lf 1138823)) (lf 96218744414351) (lf 12987084341976450695248) (lf 1080956277062172688)) (node (node (lf 5301739535) (lf 90167201628196) (lf 5301739535) (lf 5301739535)) (lf 102816351084699) (lf 140753663541456) (lf 119858310889516)) (node (node (lf 6107144219) (lf 891820483057057840) (lf 6107144219) (lf 6107144219)) (lf 5436432453) (lf 2056383) (lf 16107044936)) (node (node (lf 774711505958748292) (lf 945863681135755332) (lf 774711505958748292) (lf 774711505958748292)) (lf 14832803989) (lf 3293523) (lf 105015977410608))) (node (node (node (lf 11074084997) (lf 8117306064141126238228) (lf 11074084997) (lf 11074084997)) (lf 62125695639569) (lf 1990851) (lf 15033171984)) (node (node (lf 3422724115) (lf 7453367401470543560740) (lf 3422724115) (lf 3422724115)) (lf 11658900734477227950124) (lf 16913416404) (lf 100067235512366)) (node (node (lf 10537361557) (lf 7674692309255023198258) (lf 10537361557) (lf 10537361557)) (lf 8191291231262545068174) (lf 3187075) (lf 16107110512)) (node (lf 26940786663461) (lf 121510733439179) (lf 3244397) (lf 105015709368376))) (node (node (node (lf 11208351879) (lf 846758101054357524) (lf 11208351879) (lf 11208351879)) (lf 33538661834773) (lf 1966310) (lf 10469572636)) (node (node (lf 83418980840616371454885892) (lf 936839987327270950) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 581699) (lf 1693423836756623416) (lf 12214255668)) (node (node (lf 1319063) (lf 7748515317645549535288) (lf 1319063) (lf 1319063)) (lf 6510223377) (lf 3490077) (lf 860290892853379092)) (node (lf 828755251310133384) (lf 8389369947) (lf 3383707) (lf 1004423676739420234))) (node (node (node (lf 1400971) (lf 6789149506826970382372) (lf 1400971) (lf 1400971)) (lf 9076653869361651925142) (lf 7584211023) (lf 138549740404776)) (node (node (lf 14429642887) (lf 936842188229836842) (lf 14429642887) (lf 14429642887)) (lf 1035945575865442498) (lf 14020102025499227553884) (lf 116560447045686)) (node (node (lf 1843361) (lf 891816087560699964) (lf 1843361) (lf 1843361)) (lf 8929188018558074372242) (lf 3211577) (lf 105014367191076)) (node (lf 26941055131685) (lf 123709890928797) (lf 14362894422) (lf 738665112927502344)))) (node (node (node (node (lf 1597579) (lf 8117450172732132589576) (lf 1597579) (lf 1597579)) (lf 855780147877691534) (lf 12987084341976450596896) (lf 1008900880973791248)) (node (node (lf 11745222791) (lf 801730900873592868) (lf 11745222791) (lf 11745222791)) (lf 7010609527555859234970) (lf 2056435) (lf 138550008840236)) (node (node (lf 12550643867) (lf 990899676335603760) (lf 12550643867) (lf 12550643867)) (lf 7315628107) (lf 9445859000902036996286) (lf 123159127523406)) (node (node (lf 30239724216359) (lf 8117513257211776352326) (lf 30239724216359) (lf 30239724216359)) (lf 14430134471) (lf 3359067) (lf 12818677808))) (node (node (node (lf 1613957) (lf 846758097833033748) (lf 1613957) (lf 1613957)) (lf 92487031301390908245950482) (lf 7315693605) (lf 113254932742160)) (node (node (lf 10403094675) (lf 882795694166409252) (lf 10403094675) (lf 10403094675)) (lf 139100906021021) (lf 8121147447) (lf 8264979110216524578862)) (node (node (lf 12684894365) (lf 8117450195821876772914) (lf 12684894365) (lf 12684894365)) (lf 1712209) (lf 3293449) (lf 860277697908342792)) (node (lf 26940786663433) (lf 138003407855771) (lf 3506545) (lf 936853738470637628))) (node (node (node (lf 13356032135) (lf 882786898073387028) (lf 13356032135) (lf 13356032135)) (lf 31339638464533) (lf 1925227) (lf 10469965852)) (node (node (lf 10537312389) (lf 990883184735125542) (lf 10537312389) (lf 10537312389)) (lf 1663171) (lf 8255135803) (lf 954865381221548084)) (node (node (lf 1269903) (lf 8117477220718175928376) (lf 1269903) (lf 1269903)) (lf 132506252353743) (lf 3227941) (lf 990896931314827284)) (node (lf 90068884478223274941366282) (lf 53332555767837) (lf 13087637548) (lf 122610311331932))) (node (node (node (lf 13624369291) (lf 747687705345048612) (lf 13624369291) (lf 13624369291)) (lf 31339772813353) (lf 16175194343) (lf 11543150636)) (node (node (lf 1237129) (lf 936846584397054000) (lf 1237129) (lf 1237129)) (lf 44535120453701) (lf 17249050845) (lf 131953610063926)) (node (node (lf 417827) (lf 945859283089244220) (lf 417827) (lf 417827)) (lf 51132995624981) (lf 3547567) (lf 909832139229970470)) (node (lf 59926403964965) (lf 1008927827197329564) (lf 16107724912) (lf 7674593206973476683784))))) (node (node (node (node (node (lf 155659) (lf 891787497708060680) (lf 155659) (lf 155659)) (lf 59927477723173) (lf 778327) (lf 117660831105096)) (node (node (lf 10470113412) (lf 765702103854563364) (lf 10470113412) (lf 10470113412)) (lf 12416639145) (lf 16040911023) (lf 100067101294636)) (node (node (lf 1515669) (lf 936849882931986480) (lf 1515669) (lf 1515669)) (lf 6107553867) (lf 1007735) (lf 123157785346106)) (node (node (lf 1351717) (lf 891820485607211076) (lf 1351717) (lf 1351717)) (lf 14295916741) (lf 3424585) (lf 860285396771553322))) (node (node (node (lf 2483101701) (lf 945830695786921992) (lf 2483101701) (lf 2483101701)) (lf 26941189365777) (lf 942187) (lf 100063611633680)) (node (node (lf 44533509398537) (lf 828752498637864996) (lf 44533509398537) (lf 44533509398537)) (lf 1548349) (lf 16846315731) (lf 819750793317351470)) (node (node (lf 8043618171440365453450) (lf 990902974870536240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 44535523139655) (lf 8658034801) (lf 14228062292)) (node (node (lf 100617059377319) (lf 8117513259410799607882) (lf 100617059377319) (lf 100617059377319)) (lf 15101255893) (lf 3440993) (lf 945860937054306354))) (node (node (node (lf 2617319431) (lf 990873288056373268) (lf 2617319431) (lf 2617319431)) (lf 1089971177395601554) (lf 1892551) (lf 113257751363600)) (node (node (lf 14161436819) (lf 909817291930681380) (lf 14161436819) (lf 14161436819)) (lf 516155) (lf 16577781943) (lf 131953073193006)) (node (node (lf 8117414157133615939732) (lf 936846586276347954) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 53331750412361) (lf 3195157) (lf 882810539452432392)) (node (lf 31339370061833) (lf 9224371956933029609626) (lf 3473785) (lf 1004413780731969604))) (node (node (node (lf 9740205152082650513412) (lf 909808495837659156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 93696104730989123407855638) (lf 16846250187) (lf 6862972514117985091624)) (node (node (lf 1237139) (lf 990885382684278826) (lf 1237139) (lf 1237139)) (lf 13222035588) (lf 16846315739) (lf 15033172020)) (node (node (lf 1564815) (lf 990893080339775544) (lf 1564815) (lf 1564815)) (lf 16107962577) (lf 3211559) (lf 860285396368900132)) (node (lf 129205167055019) (lf 8389369885) (lf 12215148598) (lf 6125057697579801018376)))) (node (node (node (node (lf 1204357) (lf 801715507710803976) (lf 1204357) (lf 1204357)) (lf 103365704237220) (lf 1827031) (lf 981902379597906006)) (node (node (lf 11544002692) (lf 882795691481890852) (lf 11544002692) (lf 11544002692)) (lf 103916399648939) (lf 13577380161132323012656) (lf 113261241024556)) (node (node (lf 828750302433935496) (lf 909830483788398640) (lf 828750302433935496) (lf 828750302433935496)) (lf 981897982089117834) (lf 2105535) (lf 14362001480)) (node (node (lf 88255274414894044026257412) (lf 8117504248913009967172) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14832803989) (lf 3457359) (lf 945860936517435434))) (node (node (node (lf 4630814725) (lf 7231862348601457147924) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 1892547) (lf 14227767312)) (node (node (lf 10035389090458612408334) (lf 7674692301558441803812) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 33539064438813) (lf 16913416404) (lf 954858784151732270)) (node (node (lf 85837127663781805736280084) (lf 114356457701424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 114912858267791) (lf 17249050849) (lf 131956428636256)) (node (node (lf 8486322021408760414342) (lf 945870278205522000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 15034138836) (lf 3539297) (lf 882810542673657912))) (node (node (node (lf 10134560903) (lf 7674674278363839266836) (lf 10134560903) (lf 10134560903)) (lf 31339638579237) (lf 16577781927) (lf 10469408796)) (node (node (lf 10182981046450943836164) (lf 945846088949710884) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1564855) (lf 1693423836756623416) (lf 1008901982096457774)) (node (node (lf 221207) (lf 846777892263657528) (lf 221207) (lf 221207)) (lf 7583965257) (lf 3375389) (lf 105013292957716)) (node (lf 12416524453) (lf 6510321755) (lf 3375485) (lf 122608700719172))) (node (node (node (lf 5033517067) (lf 945837292856688660) (lf 5033517067) (lf 5033517067)) (lf 135801968418983) (lf 8389533805) (lf 11274879016)) (node (node (lf 12282159251) (lf 7231970447087142141994) (lf 12282159251) (lf 12282159251)) (lf 98531217821732469624815622) (lf 16846119099) (lf 7822257256844736544822)) (node (node (lf 6509830161) (lf 8117450201319434911804) (lf 6509830161) (lf 6509830161)) (lf 133605361377491) (lf 3162419) (lf 909832139095752740)) (node (lf 8633913990596238000266) (lf 121510733455517) (lf 1597512) (lf 7231862342004387381256)))) (node (node (node (node (lf 1204359) (lf 7674692286165279014920) (lf 1204359) (lf 1204359)) (lf 131403384971431) (lf 12986944728738600452128) (lf 94561490010128)) (node (node (lf 5301985295) (lf 7231925407792333471780) (lf 5301985295) (lf 5301985295)) (lf 138001260109995) (lf 1990771) (lf 123156845821996)) (node (node (lf 6107389979) (lf 909834881834975280) (lf 6107389979) (lf 6107389979)) (lf 7315529803) (lf 2023663) (lf 983112)) (node (node (lf 92370051022980) (lf 990899677409542212) (lf 92370051022980) (lf 92370051022980)) (lf 14295802005) (lf 3424597) (lf 107764957872176))) (node (node (node (lf 13221568645) (lf 738671709997269012) (lf 13221568645) (lf 13221568645)) (lf 1466419) (lf 1990819) (lf 16107044880)) (node (node (lf 5570207763) (lf 7674728330355460833316) (lf 5570207763) (lf 5570207763)) (lf 11658900734476825231388) (lf 2064596) (lf 7822239238048180518958)) (node (node (lf 12684861595) (lf 846774593728774194) (lf 12684861595) (lf 12684861595)) (lf 8781650092566125297806) (lf 3293443) (lf 16912449656)) (node (lf 31338833174565) (lf 138003542139091) (lf 3285391) (lf 882810542942093372))) (node (node (node (lf 13355835527) (lf 7453367392674450538516) (lf 13355835527) (lf 13355835527)) (lf 29140480991253) (lf 16108011688) (lf 113260167282716)) (node (node (lf 10182981059645553156100) (lf 7674674288259443916838) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 680003) (lf 206716776947768) (lf 954863182198259764)) (node (node (lf 1319055) (lf 8117450199120411656248) (lf 1319055) (lf 1319055)) (lf 7583965201) (lf 3522845) (lf 882810540257738772)) (node (lf 32438747504683) (lf 6241869853) (lf 1597456) (lf 111063493083210))) (node (node (node (lf 1663115) (lf 7231871364596804927524) (lf 1663115) (lf 1663115)) (lf 9076653869361651826838) (lf 7584210991) (lf 95669054717996)) (node (node (lf 14429905047) (lf 828760191729549360) (lf 14429905047) (lf 14429905047)) (lf 963883583311200390) (lf 14020102025499227422780) (lf 117659958689846)) (node (node (lf 303139) (lf 8117477222917199183932) (lf 303139) (lf 303139)) (lf 8929206032956583854226) (lf 3359035) (lf 860285396503117862)) (node (lf 33538393350187) (lf 139103322218653) (lf 14631329882) (lf 747672308155727880)))) (node (node (node (node (lf 1597587) (lf 882780301003620360) (lf 1597587) (lf 1597587)) (lf 1071961176664260774) (lf 15101305041) (lf 11677319184)) (node (node (lf 13892706439) (lf 6936804524210208047140) (lf 13892706439) (lf 13892706439)) (lf 9224227824150620029098) (lf 1990867) (lf 927836086473392172)) (node (node (lf 14698127515) (lf 107759387836464) (lf 14698127515) (lf 14698127515)) (lf 6241787973) (lf 2105473) (lf 13825409102)) (node (node (lf 30239724199943) (lf 945864780647383110) (lf 30239724199943) (lf 30239724199943)) (lf 16577650899) (lf 3391835) (lf 860288695843356722))) (node (node (node (lf 11074183301) (lf 882786895388868628) (lf 11074183301) (lf 11074183301)) (lf 102816619585683) (lf 6778560549) (lf 123151745351696)) (node (node (lf 12013707411) (lf 7674737337554715590692) (lf 12013707411) (lf 12013707411)) (lf 139100905906333) (lf 7986667575) (lf 11677532206)) (node (node (lf 14832378013) (lf 882803390747803698) (lf 14832378013) (lf 14832378013)) (lf 5436465225) (lf 3408145) (lf 860278797419986952)) (node (lf 31338833174537) (lf 138003407790235) (lf 3252619) (lf 945860937725395004))) (node (node (node (lf 7305658333200028598407) (lf 7674737328758622568468) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661720085) (lf 7315742795) (lf 138548935098396)) (node (node (lf 14295474325) (lf 828755793683021866) (lf 14295474325) (lf 14295474325)) (lf 1728707) (lf 16980599027) (lf 589876)) (node (node (lf 1564827) (lf 909828287046959160) (lf 1564827) (lf 1564827)) (lf 15034097870) (lf 3260709) (lf 105013293449236)) (node (lf 102816082665643) (lf 8389402717) (lf 11678277678) (lf 6051198663690790535176))) (node (node (node (lf 13624500363) (lf 765702099828031524) (lf 13624500363) (lf 13624500363)) (lf 66524279136309) (lf 16175194319) (lf 94562832252972)) (node (node (lf 1515671) (lf 97863783039024) (lf 1515671) (lf 1515671)) (lf 40136939708425) (lf 17249050813) (lf 12214796342)) (node (node (lf 1351843) (lf 990895279363031100) (lf 1351843) (lf 1351843)) (lf 46734814781461) (lf 3195205) (lf 945860936248999974)) (node (lf 59927477723179) (lf 1135028616763703452) (lf 1335416) (lf 6789167505832317108232))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 936823494652854280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11611234469) (lf 778319) (lf 119859854393416)) (node (node (lf 11543855236) (lf 801730896981262372) (lf 11543855236) (lf 11543855236)) (lf 12416630952) (lf 16040714415) (lf 7822239236948668891180)) (node (node (lf 1319049) (lf 990893079265738800) (lf 1319049) (lf 1319049)) (lf 6107521035) (lf 2105595) (lf 12483231802)) (node (node (lf 88253503491431971867082756) (lf 7674755369545411149892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1745107) (lf 3359055) (lf 860288695306485802))) (node (node (node (lf 4630585349) (lf 990866692060708872) (lf 4630585349) (lf 4630585349)) (lf 62125695688749) (lf 106994141370981130044981282) (lf 12482723856)) (node (node (lf 44533509529617) (lf 7231970443788607258660) (lf 44533509529617) (lf 44533509529617)) (lf 33539064504365) (lf 16846315699) (lf 837765192095268910)) (node (node (lf 1286173) (lf 111057922768944) (lf 1286173) (lf 1286173)) (lf 100949364644900102929465358) (lf 8658034785) (lf 123159664394326)) (node (node (lf 100616656707719) (lf 945866979670638666) (lf 100616656707719) (lf 100616656707719)) (lf 1761493) (lf 3473761) (lf 990896933328093234))) (node (node (node (lf 4764803079) (lf 81371108605972) (lf 4764803079) (lf 4764803079)) (lf 1089973376418857106) (lf 1892519) (lf 117655797940240)) (node (node (lf 7748434236364146507923) (lf 8117504231320823922724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 516151) (lf 16577650871) (lf 11677925422)) (node (node (lf 270363) (lf 990889781804892210) (lf 270363) (lf 270363)) (lf 44535523123217) (lf 3277077) (lf 860277698713649172)) (node (lf 11342766245) (lf 9224371956382669815962) (lf 3506553) (lf 990899682979577924))) (node (node (node (lf 11342520455) (lf 8117504222524730900500) (lf 11342520455) (lf 11342520455)) (lf 101717107957927) (lf 16846250155) (lf 95668786282536)) (node (node (lf 1237127) (lf 93465736511530) (lf 1237127) (lf 1237127)) (lf 116561454579844) (lf 16846315707) (lf 16107044916)) (node (node (lf 8191210140627507527822) (lf 7305793462074738245692) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1728595) (lf 3309863) (lf 860288694903832612)) (node (lf 6862972516324592599178) (lf 139103322218715) (lf 13087719478) (lf 738665108900970504)))) (node (node (node (node (lf 1335429) (lf 7674674271766769500168) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 1827023) (lf 10469212176)) (node (node (lf 1171471) (lf 936838887815643172) (lf 1171471) (lf 1171471)) (lf 103916399583387) (lf 16175194321) (lf 116559775957036)) (node (node (lf 1269787) (lf 936852081955274800) (lf 1269787) (lf 1269787)) (lf 1053955576127045770) (lf 2056439) (lf 14630469704)) (node (node (lf 95119098552453) (lf 936856481880997956) (lf 95119098552453) (lf 95119098552453)) (lf 1745093) (lf 3490127) (lf 105015306240048))) (node (node (node (lf 1122437) (lf 7674584206371291693076) (lf 1122437) (lf 1122437)) (lf 62125695672361) (lf 1892515) (lf 14362001424)) (node (node (lf 10035389090458612408328) (lf 846766897147379748) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 68723570860061) (lf 2064626) (lf 1008901980485484590)) (node (node (lf 10478164998020239958042) (lf 990907372917112880) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 113813078204559) (lf 17248952545) (lf 15033368672)) (node (node (lf 8486322024707295297670) (lf 990906274479308880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1794139) (lf 3162467) (lf 891817741928415288))) (node (node (node (lf 11208302727) (lf 828743702544842772) (lf 11208302727) (lf 11208302727)) (lf 31339638579221) (lf 15503777959) (lf 100066027552796)) (node (node (lf 10182981059645553156114) (lf 990882085223497764) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1564847) (lf 1693423836756623416) (lf 9298167915131978907694)) (node (node (lf 86441664369572614215221262) (lf 7453367412465659838520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 5436416017) (lf 3391773) (lf 860285395295158292)) (node (lf 11342749833) (lf 68725987057755) (lf 3391869) (lf 990900782491205702))) (node (node (node (lf 1171595) (lf 990873289130475540) (lf 1171595) (lf 1171595)) (lf 7010591510958326464662) (lf 110016824881924623630630956) (lf 131952670539816)) (node (node (lf 14429642899) (lf 7674692304856976687146) (lf 14429642899) (lf 14429642899)) (lf 118211393151111) (lf 2072701) (lf 12214403126)) (node (node (lf 1319069) (lf 882808888305942588) (lf 1319069) (lf 1319069)) (lf 133605092909203) (lf 3424565) (lf 945860936114782244)) (node (lf 8633913991695749628042) (lf 139103053766813) (lf 13826023502) (lf 7674584199774221926408)))) (node (node (node (node (lf 1204363) (lf 846751503984590856) (lf 1204363) (lf 1204363)) (lf 131403384971407) (lf 12987084341976450695200) (lf 11543085072)) (node (node (lf 11745222795) (lf 7674647265562168016932) (lf 11745222795) (lf 11745222795)) (lf 138001260109979) (lf 7718199347) (lf 131952938975276)) (node (node (lf 10537361555) (lf 936856480001851440) (lf 10537361555) (lf 10537361555)) (lf 6241738821) (lf 1958111) (lf 16912449608)) (node (node (lf 94569074278532) (lf 8117477228414757322822) (lf 94569074278532) (lf 94569074278532)) (lf 1761367) (lf 3359063) (lf 108864469516336))) (node (node (node (lf 1220741) (lf 801722100888240148) (lf 1220741) (lf 1220741)) (lf 32439284441139) (lf 1089999768120737954) (lf 983056)) (node (node (lf 5570453523) (lf 7748515306650433257508) (lf 5570453523) (lf 5570453523)) (lf 103916399599773) (lf 2023543) (lf 8264961095818015064110)) (node (node (lf 14832345243) (lf 7674728338052042227762) (lf 14832345243) (lf 14832345243)) (lf 8781650092566125265038) (lf 3482023) (lf 1008919572671742024)) (node (lf 22542605918217) (lf 138003542139083) (lf 3457393) (lf 891817742196850748))) (node (node (node (lf 11208417415) (lf 7674728321559367811092) (lf 11208417415) (lf 11208417415)) (lf 33538930286629) (lf 1884328) (lf 117658213859356)) (node (node (lf 10537312403) (lf 7674692302657953431590) (lf 10537312403) (lf 10537312403)) (lf 1614019) (lf 8389615707) (lf 12482723892)) (node (node (lf 1564833) (lf 882806689282687032) (lf 1564833) (lf 1564833)) (lf 53331750363153) (lf 3359007) (lf 909832138022010900)) (node (lf 58827831894059) (lf 6510321749) (lf 13087506460) (lf 122609103372362))) (node (node (node (lf 11476787339) (lf 7674593222366639472676) (lf 11476787339) (lf 11476787339)) (lf 9076653868811560468630) (lf 7449731119) (lf 819749693805723692)) (node (node (lf 10134659209) (lf 846774590507466800) (lf 10134659209) (lf 10134659209)) (lf 1035941177349128326) (lf 16980599005) (lf 119858981978166)) (node (node (lf 319523) (lf 909830486070214716) (lf 319523) (lf 319523)) (lf 1744981) (lf 3277117) (lf 860288695038050342)) (node (lf 59926672416811) (lf 139103053717661) (lf 15033720928) (lf 6789149491433807593480)))) (node (node (node (node (lf 7158066364012550996100) (lf 909801898767892488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1071961176664260750) (lf 15101206689) (lf 95665565057040)) (node (node (lf 13892968591) (lf 7231952429390097743908) (lf 13892968591) (lf 13892968591)) (lf 9224227824150620029082) (lf 1990835) (lf 1008900880974020652)) (node (node (lf 12550627475) (lf 936857579513495600) (lf 12550627475) (lf 12550627475)) (lf 7315529797) (lf 8658067577) (lf 117661971955796)) (node (node (lf 56628540203047) (lf 990900776921169990) (lf 56628540203047) (lf 56628540203047)) (lf 16577650887) (lf 3318163) (lf 860290894866645042))) (node (node (node (lf 13221666949) (lf 909808493555744788) (lf 13221666949) (lf 13221666949)) (lf 133603213631667) (lf 6912794663) (lf 131948912115728)) (node (node (lf 14161191059) (lf 8117459195324550135844) (lf 14161191059) (lf 14161191059)) (lf 103916332482716) (lf 16577880279) (lf 113261375242286)) (node (node (lf 12684861589) (lf 891810590002561074) (lf 12684861589) (lf 12684861589)) (lf 6510223439) (lf 3457297) (lf 105012487651336)) (node (lf 31339370061861) (lf 9224371956933029675210) (lf 3375481) (lf 990896933999181884))) (node (node (node (lf 1122313) (lf 8117459186528457113620) (lf 1122313) (lf 1122313)) (lf 11363464596172608782356) (lf 7315742763) (lf 94569274638376)) (node (node (lf 954848892909928580) (lf 846770192460939306) (lf 954848892909928580) (lf 954848892909928580)) (lf 5704851525) (lf 16980599019) (lf 13825065012)) (node (node (lf 1826971) (lf 8117504242315940200504) (lf 1826971) (lf 1826971)) (lf 16107839694) (lf 3309861) (lf 860278799299035172)) (node (lf 102815948431499) (lf 68725987057693) (lf 13087653934) (lf 7231790284410349322248))) (node (node (node (lf 11611119755) (lf 6936741473815424745508) (lf 11611119755) (lf 11611119755)) (lf 66524279136297) (lf 16175194287) (lf 927836086473228332)) (node (node (lf 10805747849) (lf 846777889042399280) (lf 10805747849) (lf 10805747849)) (lf 44535120453641) (lf 16980353213) (lf 138550679928886)) (node (node (lf 1368227) (lf 7453376426261984362564) (lf 1368227) (lf 1368227)) (lf 51132995510293) (lf 3342661) (lf 990896932522786854)) (node (lf 33538393350181) (lf 1135030266232471708) (lf 1597560) (lf 6936741458422261956616))))) (node (node (node (node (node (lf 1106053) (lf 990866690986606600) (lf 1106053) (lf 1106053)) (lf 12684992683) (lf 1843423) (lf 963883583041880142)) (node (node (lf 11544002698) (lf 828752495148138532) (lf 11544002698) (lf 11544002698)) (lf 33539064487979) (lf 1974385) (lf 102266124582956)) (node (node (lf 1515681) (lf 101162317971504) (lf 1515681) (lf 1515681)) (lf 129207314800843) (lf 2105591) (lf 13825065032)) (node (node (lf 88255274378863047984037892) (lf 8117477227315245695044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295916693) (lf 3408207) (lf 860290894329774122))) (node (node (node (lf 2483200005) (lf 738671705970737172) (lf 2483200005) (lf 2483200005)) (lf 26941189333009) (lf 1925351) (lf 589840)) (node (node (lf 10035389081661512728584) (lf 7305757420083579682852) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 33539064504349) (lf 16309182643) (lf 11677368366)) (node (node (lf 51131384569877) (lf 945870276460675120) (lf 51131384569877) (lf 51131384569877)) (lf 100949364644900102929432590) (lf 8657969249) (lf 14362280022)) (node (node (lf 8486322024707362447522) (lf 990902975944425546) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1843415) (lf 3490145) (lf 105015306715186))) (node (node (node (lf 4765048839) (lf 7674647256766074994708) (lf 4765048839) (lf 4765048839)) (lf 8929061901273685835922) (lf 16040911047) (lf 94568469331996)) (node (node (lf 1220629) (lf 936838889694953508) (lf 1220629) (lf 1220629)) (lf 516143) (lf 1112522164304265398) (lf 138550143057966)) (node (node (lf 270359) (lf 7231970454783723536440) (lf 270359) (lf 270359)) (lf 53331750412305) (lf 3293461) (lf 860278798225293332)) (node (lf 12416524455) (lf 1810525) (lf 3187075) (lf 1004423676336767044))) (node (node (node (lf 11342520453) (lf 936830093601931284) (lf 11342520453) (lf 11342520453)) (lf 135802102669491) (lf 15772246187) (lf 11274715176)) (node (node (lf 1499287) (lf 7231952432688632627242) (lf 1499287) (lf 1499287)) (lf 1630279) (lf 16846250203) (lf 983092)) (node (node (lf 2214830097) (lf 7453367414664683094076) (lf 2214830097) (lf 2214830097)) (lf 50033618231379) (lf 3162411) (lf 860290893927120932)) (node (lf 8633913991695816810658) (lf 123709890977949) (lf 12483584058) (lf 6789140484234552836104)))) (node (node (node (node (lf 1597573) (lf 7231970428395444469768) (lf 1597573) (lf 1597573)) (lf 26941189349415) (lf 1843297) (lf 11274616848)) (node (node (lf 3154255887) (lf 990882084149395492) (lf 3154255887) (lf 3154255887)) (lf 138001394393259) (lf 17248952529) (lf 117659287601196)) (node (node (lf 3959660571) (lf 103361341259824) (lf 3959660571) (lf 3959660571)) (lf 1053962173196812426) (lf 2056431) (lf 15033172040)) (node (node (lf 94569275629730) (lf 8117513256112264724548) (lf 94569275629730) (lf 94569275629730)) (lf 1745045) (lf 3162451) (lf 105015708942384))) (node (node (node (lf 10000343173) (lf 7748371182666264117268) (lf 10000343173) (lf 10000343173)) (lf 62125695672337) (lf 1990891) (lf 14630469648)) (node (node (lf 1204243) (lf 7305793448880598712356) (lf 1204243) (lf 1204243)) (lf 68723570810909) (lf 1982676) (lf 6863008546213539004462)) (node (node (lf 10478164998020239958036) (lf 120953527566384) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 8781650092566125297862) (lf 3162371) (lf 138553498501216)) (node (node (lf 1384489) (lf 990907373990936658) (lf 1384489) (lf 1384489)) (lf 104576584825608357357895706) (lf 3178861) (lf 990896933730746424))) (node (node (node (lf 13355786375) (lf 7674692292762348781588) (lf 13355786375) (lf 13355786375)) (lf 33538661834789) (lf 16175128745) (lf 102265050841116)) (node (node (lf 10182981059645083369476) (lf 828753594659766310) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 565315) (lf 206716307161144) (lf 837769590141796404)) (node (node (lf 1319067) (lf 7674728341350577111096) (lf 1319067) (lf 1319067)) (lf 7584096337) (lf 3440925) (lf 860288693830090772)) (node (lf 12416524425) (lf 6241869909) (lf 3416479) (lf 108864469827654))) (node (node (node (lf 1269899) (lf 747687701318516772) (lf 1269899) (lf 1269899)) (lf 9076653869361651925158) (lf 1957999) (lf 11275272232)) (node (node (lf 12282159239) (lf 846770195682263082) (lf 12282159239) (lf 12282159239)) (lf 127007486173319) (lf 68726792364093) (lf 113261912113206)) (node (node (lf 15100813469) (lf 7674737350748855124028) (lf 15100813469) (lf 15100813469)) (lf 8929206034056162730178) (lf 3359031) (lf 990896932388569124)) (node (lf 1417261) (lf 139103322218709) (lf 14228676692) (lf 8117306057544056471560)))) (node (node (node (node (lf 1335435) (lf 7453367386077380771848) (lf 1335435) (lf 1335435)) (lf 131403384938639) (lf 106390194929471084095471648) (lf 94562832187408)) (node (node (lf 13892706443) (lf 8117369123332002562084) (lf 13892706443) (lf 13892706443)) (lf 138001260044443) (lf 2023667) (lf 11543707692)) (node (node (lf 10537361547) (lf 945863679390810160) (lf 10537361547) (lf 10537361547)) (lf 7315480645) (lf 1958079) (lf 116562057658446)) (node (node (lf 1368103) (lf 936857581392625734) (lf 1368103) (lf 1368103)) (lf 12618104422856248573974) (lf 3424599) (lf 114362027737136))) (node (node (node (lf 1351813) (lf 828743699055116308) (lf 1351813) (lf 1351813)) (lf 63225878470707) (lf 7315693637) (lf 16912449552)) (node (node (lf 10134659219) (lf 8117450188125295378468) (lf 10134659219) (lf 10134659219)) (lf 139100906021037) (lf 8121147479) (lf 102266258800686)) (node (node (lf 10805813397) (lf 7748515314347014651954) (lf 10805813397) (lf 10805813397)) (lf 8781650092016033906830) (lf 3211529) (lf 1080987063388209224)) (node (lf 31339370061863) (lf 138003407855819) (lf 3482023) (lf 909832140706365500))) (node (node (node (lf 13355901063) (lf 8117450179329202356244) (lf 13355901063) (lf 13355901063)) (lf 33538930286613) (lf 1966248) (lf 123155772080156)) (node (node (lf 117108525670547) (lf 846767996659007526) (lf 117108525670547) (lf 117108525670547)) (lf 1630403) (lf 8389615675) (lf 102259413696564)) (node (node (lf 1269911) (lf 7674755362948341383224) (lf 1269911) (lf 1269911)) (lf 62128917192721) (lf 3178789) (lf 945860935041040404)) (node (lf 90068884532267570048622626) (lf 68725987057749) (lf 11544059948) (lf 990907379560972370))) (node (node (node (lf 11476885643) (lf 8117315080136474017828) (lf 11476885643) (lf 11476885643)) (lf 1515577) (lf 16175194347) (lf 837764092583641132)) (node (node (lf 1237141) (lf 882803388063301680) (lf 1237141) (lf 1237141)) (lf 1035945575395639430) (lf 16980598973) (lf 123157516910646)) (node (node (lf 352291) (lf 936852083834486844) (lf 352291) (lf 352291)) (lf 51132995625029) (lf 3350935) (lf 882810541465698342)) (node (lf 33538124898341) (lf 1135030266232520916) (lf 15033983072) (lf 6936723444023752441864)))) (node (node (node (node (lf 1089541) (lf 936823496532164616) (lf 1089541) (lf 1089541)) (lf 1071961176664227982) (lf 9445746397716005126304) (lf 426000)) (node (node (lf 927837190347636870) (lf 7674674287159932289060) (lf 927837190347636870) (lf 927837190347636870)) (lf 9224227824150619963546) (lf 16577880275) (lf 1080958476085690412)) (node (node (lf 12550627467) (lf 108858899480624) (lf 12550627467) (lf 12550627467)) (lf 7315628113) (lf 8658067569) (lf 123159530176596)) (node (node (lf 88858040197222780681601030) (lf 8117504252211544850506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14430036119) (lf 3375457) (lf 882810542271004722))) (node (node (node (lf 13221798021) (lf 936830091722620948) (lf 13221798021) (lf 13221798021)) (lf 837769598262853778) (lf 1958119) (lf 8053653520)) (node (node (lf 12013723795) (lf 891802893421166628) (lf 12013723795) (lf 12013723795)) (lf 138551150198956) (lf 16577880247) (lf 117659421818926)) (node (node (lf 14832345237) (lf 909824988512075826) (lf 14832345237) (lf 14832345237)) (lf 7583965263) (lf 3490065) (lf 860288693024784392)) (node (lf 26940786647049) (lf 8191345281055680184474) (lf 3424633) (lf 105015977803836))) (node (node (node (lf 40134926016521) (lf 891794097328144404) (lf 40134926016521) (lf 40134926016521)) (lf 1499191) (lf 16040943819) (lf 783718697629237288)) (node (node (lf 1237015) (lf 882798990016774186) (lf 1237015) (lf 1237015)) (lf 97926681115941660810297348) (lf 16980599003) (lf 14227767348)) (node (node (lf 1237135) (lf 936849884811231288) (lf 1237135) (lf 1237135)) (lf 131956429430990) (lf 3326245) (lf 860280998322323492)) (node (lf 129205167038635) (lf 6241820701) (lf 1335348) (lf 8117233999950018412552))) (node (node (node (lf 11611119749) (lf 7231889378995314442276) (lf 11611119749) (lf 11611119749)) (lf 66524279119913) (lf 16040943823) (lf 963864884029063212)) (node (node (lf 1319061) (lf 882806686598234160) (lf 1319061) (lf 1319061)) (lf 44535120437257) (lf 1153060609606779068) (lf 12482838586)) (node (node (lf 1400995) (lf 7674737355146901635140) (lf 1400995) (lf 1400995)) (lf 1531274456545771588) (lf 3162439) (lf 105014501408806)) (node (lf 59926672416805) (lf 794719) (lf 16913031292) (lf 828737101985349640))))))
set_option maxRecDepth 524288 in
private def p15674 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbe017804b003924864908914945f10bc2574a2d8abe0b7a334c52b0cd128ae29489d2945303a41d04587822a045c00e45758aea161a4fcc11913f1289e1738326897b141c28684fe88eb12f428c4325860611d41924a2589ca055c250c4a10a310e1e01d838689d313a414f4a2387ba14841ff4a218a5a107a2b4c40b0ad1287e06c80d5003915f62c783688903086410f848103d5157e2af857c89b3057c08543af89b20c0c1d74a1d84ee042a50dc093064d28660b8841e93ff13ac1e249e181ce09c24ebc0350105273611d826c936311140d4466982de0fcc20f45d182360f0a2e7c44d05ed173601881928b93012c03445c78b4e16e22e0c47d043916de242821c8b6b110c22a45b38b0a1682025c049009605922d6c47d043516a62aa82888b3b030c25382448b3700d44d84217859a085a2ccc0351399165e1e586688b1b0b2c4ff441789ba275a200c2d913c1075e0168068830b05cc0c2417782ee075a0ecc17703b10ffe1ff8416834305d40d0419f82ea067a0c4c1730311062e0b9818a875f10041d74325880a0c922a8c5a90aa115de2d4858c8a7f16a429f455f8aee157a002c59d000916462ce85908b2b16dc2da458b8b6e162a2c9c5c10b2515b62e0856c8b1f17042cb45838b82160a2c2c5cf0b9915d62e7859a829b17440a645738ba216622b8c5d10b2915be2e885848aab17442b945338ba215ba297c5b30ae910962e48570872f171c1cb42c38b8e0b0a201c5c70b1d0e5e2d68424829b15540a640058a660012161c52f00090a26161828886d3100c1cb4327880a0c9a169c2d306d110561ff841488230ffc208441387fe104a50bc2c9142d0b9616a82e4938b10244e2429d82fe0a72500c2c9140106560bd819493d705ac4f5430b85b20c2a4eec2d913b9063e0bd818e93c70b644f142eb85a20baa4e3c2cd138d19be1f6866e84370b3410d419382f6064a19bc40d066d07960bf81e483d305fc0f441e782fe079a1dec40907790b8616a82e086130b641844331881a0cc2197c40d065d0cd6206833484df0b2c1374273859609ca13ac2cb04e90dbe16d836e85430b24150429b85920a6a14cc2c9053106ae0be81aa834f05f40d341ad82fa06b20f5c17f03d508fe0c0823e8487060412142f785ae0bda1d0c40b074109b6165826c84e30b2c13842478302091a120c181048109160c0824483db05fc0f642f585ae0bd2178c2d705e10bce16b82f2861b0b64186430f85b20c3a1b9c2db06e50f1620483c4878310241e043bf88120efa1e1c409078526e616c89b8883f101c20f49f782fe27da07ec2cb01f9270601c82e28b5705f44e04393807a0e4a2bcc4290959085e28c821702c9154e04c809500390b7e16782de83bb047c0ee422d845608b4319412b8a4a0f6450481690b5604ac2bc8552942f138414d482f905e22d44158379116d10661ff841885cb00cc1724a158816101c1d54a13888a1152508c47908ee10d2507c2cb01ce09b2506c4c91417168c2dfc5c10b7d28261ff816907b21052503c2cf0052033c2a482de853b0b64233843482af0b2414e414f829e055c085444b940a11260b68157028508e622584490a3105e60bc8238940b05b40854a0384521b12500c4e1053920be500882f06ee20c2500c37d06f623224ebc52913ad0dc616d83708a73167429c49ff81ce09ca4fec2d708860bd24fdc17d088a069a14fc2c9053d27e616484e1053d27de233807b03d527d628e84f2843f0b3410f49f38906120421a49f182f608240ca45458a8a033a2a3c59d0a8d065601b81948a9315f42bb854893df00fc04549ed819204aa4f5c3ff0a4e0d5c20b49b180fa26c4028801c8a8315042b5c5c70ad50b160bd803b0325098e16282628af714dc2bd430b80e60c2a4f4c01d022a05924f3c5a10a9b173c2a649e589ba136c21a4191911a23440da8804811705ec0c84087810e002404541a982fa06a24f1c07306192486495831712412786231830d0612005c271843493bf137c1f684fe93bb01cc18745a78b52169a4edc035016e00724ecc2c909d2275e23b851893ab125c25742eb887a011c17545378b9214da4e9c47d092127460228062939f138428c49cd810204c409b81648b7715842d745b18b7616c207ec4c501e609c207ac0fd01ea05924e5c0d10a8b156c2d98544939311ec24849c788fa087a4e2c4df0781270e038808081730b6405c49c1888a071c1348055035502e6233807b061902de05c80b702c90876166821c936304c409b807d02ca02dc0be8083003a04c409b89b0937706044dd45818632244a199c40d066515fe2ce85808a6314c42bf45678b8e159a2b4c0e902c90e4e16a839305c9086616682188ac7158c2e48568937f0b5417245618b8e1582171c2d505c50e1e0bd8194817b02f41c380dc937b169429ec5b70a7903ae07780eb0039039607280e3003919be26f811b078119a61a785270802023c0b584170a6b169429a853d015509e633486fb04f219ba334c27b04fe19a2380c2a50e0126ee05d849d048526e608b811b061d061e0b98186936f05f4214823d03590776285850503ba0a7a4dac50b0a0a046414e47378bf2174c11485dc8c7b26d4320873706a218f2320c349069a0cec32049b586960d3c19f8734936701444d8c05502c921ee01a80dc83f707ec100820310f5) (q (ReplayFast.packedGroup 6 0x1d640a084fd07f60eb41d88757046f02d411b4395887600ac165818b030e092c0d782850e9d0dbe0fc843b00560b3c12482b104a60ace0c5819d833a155a158c3210f4909261648248846f12541694203817a299c101879d0f661d44167802b0876094c11f85570f7e08dc18b87b70c8206743c342378ea20dec3dd849b06fa1ef43df802b08761e74129823f0aae14c401d83170f6e0c7416e83b10f720c2c1b78329072a0bac3da419d807605d416482cb059a1b4c36c86ab046e067211fc03b031206c43c84203817a299c11f875314ce1e7c127803b05920b341018789050e0954352420385661f2421784b109da009c127843904061cf42ad85590a5e16c4158878905661164213846d090e1142158c28705611cf601d8189031606c40f781f7007e1e02212c20f0e9508fe164823f0e7a1d3412786d9050e109239ec25b0dbd08fe11f874d06f61b5c3d1423f847e10941bd873d145e0aca39ec78b0daf126c25744258e920a063208755062e1d6a11fc24f050e0b2416e86d6817b299c3b1823f017a1d143b382510ed200ec16482cd05021d7c1438424817b299c3b480bd02061d92212c73d0d490a06320876b062e1dc211fc76905920a041608141047d0a0627e823e8493050427e82c0817b0b241408425049202f43b6837b0e8a04f416040bd8492109416480bd058205043b7424984921d8a212c763084a09263b3824900760af613082bc884b1d043b68425017b0df43a2803501791d061bb842589fa1dba15ec2cb0da102f609e80bc85031d8c1408745084a00ec13082c905960b341248767027a0af4103875f0ec2083c35844258e8a00ec130838f05961b4a140c763007609843b081b7049a00a405880cf0a861094140473d841e1d8239cc2cd04ae1a9a361c205007d15ee008808489df002c00a808283ab0bfc2bd419d833a07541cb444d831206c40d9878e85670b24166873484ab083c3c9404184461b0a01dc03b05960b344e089fb038a07243d7877f1376010401580250e71010616582cd088a06b4008800713f607140208083027e08fe3b783210ee1010616582cd088a06b4009800700820954125823f143a1e72020c43b05960b3422281ad008227ec0d781c9089a06242ae853905661e5439e82fb00c50ace21d82cb059a27ec0d78189088a06b40088007056607bc0fe81f10eee1e1c09e80888567156c297855d0a720b2c1668445035a0044020800713f606bc22687410106018c09f8125027a0bec3e687b5056613bc3e747418ab614bc16582cd088a06b4009800713f6072450e8741071e0374259812509da0aca50ec38f027a03724ddc77f0f5e0b2c1668445035a004400389fb035e07240e287690e861e4c01189bb0f3e092c50e81850ab614bc3d887c90f8a020c092813d0f6613bc1594a1d83de07c43bb87888f6304fc041457b804a0b7c2bd80608f5f0b2c1668445035a004400389fb038e1eac04182cb059a27ec0e3877f027e1ebc19087b08eff0b2c16689fb038e07243a3477785920b2c16681e70eee07923bec0b1019d1dee21784ac8ef328b40c4423f85920b2c1668241047e10a400981ac8e6b01c40f6464185920b34172c07305c90b0e161855703110016002855c8c7718e43208735068218ea226c2cb059a113402c81ac8eef109c00881ac8eeb004404147738a8a062a3aec49b09550b8e2d8846c82ab18d411186c4807f0b241668182807b00fc4df403b807600f43ae82e3039607343ba816102aa28723a3c16102aa042a01dc77f007a1d7401d83930eee0c8418b877d0ef204fc39dc07301050b9623381ec807b299c3b9803d04a61d1c1258a6c807b0b8c01e81cf0e76008c3bd877702061d1c1728a730aba151c067837505c129ce01e82e3039e1cec01181af031210e43bf477b807a0b8c0e7873b004606bc21d81890aba151c081877b0e8d29c609f887a830701c40f2403d83061ddc1c6803c94d3009c534403d82c2055401e418383061d1c01582e3035e10ec0c4855d0a8e1dee17280cf06f61dec24d8375095d060e171818314df04040e84a6b88860bda534c54503110b8e171875d14d20b2c53786d085c729bc1658a6b0da100ce01982e285cb0b2416580af016208fc3b9403d937e0b9401e810a94df29bc16586e7050a1dd413e866694d3299c3b982cb14d129be5338773059629ac3ae8a69849629a2536c1030ee929ae533877305960b143a3824d14d30a143ba4a6785920b2c24e8240947b11cc51e4a658db60aa437f455f8abe061a1b6c42905ea0db2252c17f02fa086a1b6c36d0741128625284a094c71bdc37683550c41298601381848b2f08a42cb4a5f896e13221e0c12109d60f022d9c5210b6529761e58303067a267a52dc16b06aa106252cc8ad102a06fc48749db80e205fc4ed4a5781e60e8252ac2c902320592529c119053d29462828490949f121404e8334946b038451a4a4d80e207a24fcc2b913f118e619e8351069218e2525c1191401292624e84ae948f00b40404a4581b6050a521c35d146f121451b4a4182be09d251fc46503d528f611484888b17162c2d24a3b817608fa2d9c4150b6613ca364c091011e1b2251cc553043d0efe16d82d9077d28de04e821e946b12ec131457d8afa1622519c035010116de04e85b69463144427f4a2182de2882512c2c91449) (ReplayFast.packedGroup 6 0x1d944f0826f01de17643238265086a1efc4db812b021e1a1a12ec25d0c8e14941fd8a0884bb11e423b850f0a26039c141827104de08cc3238525019228242d185d90ada10d43df825c8fa719e43e787d30c8d0fee2d183fb0d051f4e29287b914111f3e13f865c8ebf1d7c34a47cd86d619ba3dfc2a3054e1a1c375c23d05361bac0ab411f823e07a23dec0e907551eee08782a713d909be0be818104dd1ee650584d28f6f10fc228475f890e120c3af47b5868a12ea241c47d090611423d7c0e513d1038607083688e53060416d84a7086914061a280910975134e2698501099d19b635d82230c4d15f62be866c87d318c411186c08703104c23785130b46167c2c9856f1436069417382e90e521c9c1f483ed01d20e84391865906ca0b7406483808f4f1a9c111861e8f4b0e9434747a38d121e561a1868a8b97027c0b245a98a4a0f543ca41458b9605142d444cb8a4a132a3b1c4b90a4a1d8a265c4110b4616842df8585099519c603a81e884431a6436382210ce11e8608985758aea06922bec1ff0af91a76070869c8f330cec350c0930977038425d469d867612ea2bec8f103e2231a25dc2e9097615f234dc69b06920cec350469b8d3a0cf434d4795856210423c5c3ed0ba1199629284188c1f199430786150442186a307c60f0ccb199411582270ce5199632e82230cc904be157812e8ec31d8424042eb85d6092220ac52107ae10522bec57d064d1d7e020875e86030b74180477f80821d7c34a47778eee207a0c4c02b03111df61aa85250edd1de615c84fe85c70b8c2ac4777931a0bec4cb476f82d6106436cc9bd014d092621e82488ae715cc08944cb93ea140c26543dd804e061a095c0c9025504be1ee86d913ce04ba118c22d04621a523b5c62104f6187a315c22f0c55089611786348083010411782250c3506ae02a81aa836f070c0db87e28c231c441178626845b1844116822f0c1d1d5e3ab88c311720c544664761812a1d82336c8c703ea2202319c7ed0ede22ca10cc1590ed608621cfc057073e0bda020c0410c651846336822d0c2115fe1d2862a8a3b14742664425800e10922b1c7650d2d06862b181a085d715942bf82ea8ee70e8c178476f85f622ea3b6c05913f9075605181d48ed70a3403b84808ecf14943ad476584f61a0a3b1c1690eb51d86038821886d30ba41b4435f890a0d7a3afc673045218523adc2b108311d6625c84d08eaf1d5c45b831911611d5e18b832111810fee25c83fa8cdb08ac33642318c2a08c432e4755941610623a9c68705521a623a2c07101091d063f8873d805a0212375c07703d1079e10981e68d570454062459b82fa166a29ac50f14a10ebe06086aa864b05ac29a428185920a020d2c0930649044e08983ae81df03bc0d2426581ce099236cc1691445022e018808a8cdf102433740b7816e037236bc43f08821462131c4b904c50db6038806d0439022e0e6808a81db004c076836c888f111c17a427380a605920d2c1a504e51b4e38c83450e1d1ace11786888b9b07342e646ab82ba056c342c4a1048919063208321062e25ca320c96b0632259a2e7c46700f60fb4187418f8396063a29ac229011e0d5c29a89ea8b8f1274255457180e207aa0ccc49d0331156e24e84ac8a93009c4e581888a8b15c42de4193806e064a298c13d146514be29b8542898b00ac3bc44898b8e1222258c0bb0489113624e8244884b004404043fb8b7e13421dec54901950eb6204840d06150e5615d84fe86df051c20c42c3841e0682159c0590b9d0ac650584cc850314a44e74265850609ca124c0470341066e222819a847f137c1de420388ce0c3a0e9c10701f605920cec3f702360ff20cdc265035506661328242824f131452b40bd80220c32035c0bd14ce01ac0cc819b024e067412782530ea10676093843b00560dd40ce8751047e02c42ab855d0806151c0688375070a0e243dd82550f790676093843b00560dd439e855d0a8e1df401d82c9059a0672093c43b00561d343ce825b0e7a15742a382b3024e0b0a0cec2810e920a1c21286a48337066403580bd14ce074c0cd82490405066e0ce824903350676158819d0f4e0c84161c3890f490ace1ba80d101660e143d142b1887600ac226803a833b02c4015819c84ab0f4c11b41d3817a06640358a670492074c101c2030eb6094c3d342038336094c15841d3887600ac101855d0a8e066c0e980b105621e9a0cdc19b0eb1080e1658189035e0a120e9c375019d06660358375017a299c3cf8753004e094c05881d303321e2410187c903f21dca0e9c79f0ea6094c01387b303a61cf4101c4390f91074e3cf87530162094c013819d86ea1512035c20300d606743a94015802a02120cec0bd14ce1e7c12982cd0d4e06643c48255007501ae10180bd14ce01ac0ce837d06ee1b5c3ab419d80d606741bd82490dae1f5a0cec2490eb1066e190875a80d70664035874903321e0c12986de8333081c01f418b81621512035c18b00d6092418a875880d701ac01d82cd062e1e9c12980b1072a0674355843b00560b3c0ba819903360b0a0cec2c905960b3437586b303a61a120c5c18b087600ac16787a10eaa094c3e981f90565062e1b7875b0f4e10ec0158253033a062c0f88798833b0b3c0ce4395887600ac16781ef05650dbe0fc836f0e9a0e542ab84030642))) (q (ReplayFast.packedGroup 6 0x972070c52514b6168c2df8a5f0be20972052c5fd04b9024e08380910f6e11ec079846f0c6a189c30d86290c6218b404983430a4a0da2048c43f08de038404887b7091a11ec1d382f109760ea417080a501d209ec37686ef0de61bc41a282e905ba25fa052c0910a1205c43db848d0752107c170847b08de03841d38107022603a405284b3072a133c2778483019229c4426831d109102961d480a481d3190c36840a585c211dc23d89e3091a178a048c0e1020e11bc289812f091a11ec05280ed070209ec20886ed0dde298c2f286f70d622844048852502d60fec3b782210b46167c37985930ade0e9407483270de20b9c17d83a106ca0dac1bf83c90de90e0623d86dd0dc61b4429284b9045328341fd40ed88f6044c287850908de144c37386c90bf617f439684bb142218e40b583a501da1c4c38d86c50e4612cc11482bb09fe0f541c042298e4605ac373887b0cb20f6406484130b3e1694170856f0a7a215419382fb014d029623d8229014a11ec23785130aa203a420c85f50e3217dc50880910aed08a623d84770226143c284846f0a261b9c2fd85fd0e5a12ec508863902d60e94076895f0e261c6c36284b304520aec4f184ff12ae0c641c042298e461b9c43d86590192212a097c6eb0dca08a413d812f0df108a635e86eb0d821afa070c58f04521edc23d83a701c20e9c23d846f0c3908a62c781070f6e1234114458f8ed618d2114c47b08ee27044f1863b0bc502963698a63014a169a0a2c12b074103ce21f847708f603ca097c2290d61041e3db81cb022604bc0838283028a0e542c4c3a90965051608189c108f6123413b846f0c7605142a883a508321624387441982d614943dc84188b131b8c38f82dd116621545248253126915fe0b5863e8aa316240b585250b4e1bb437786b104421bca0a2c63b0dce1cb42c78713074a1c8c16e83d5116621544c5825b028225a2083c12f0f6e11ec24685170a2a11bc08380fb0506051451083a7026a059404686270c4218a434e862c828b11ec13b846f0c6a189c310861b0c5218c431d84b9028a16a42bf862c825f1edc23d848d04ee10fc2378103020e03ec1418623025e0e9c1d482f10976154432486510c9a194c38186548aa311ec2a886d10dda1bbc37986f1068a0ba4064885a8aa3059c284841f078e16cc23d85170a2a11bc3218691013e059408684d30b8a16f42a88533025204b412880c9146a1c72321c6a70db61b7438186e0825f04bc32186450dee1bb4360c5250f72296a322c16708f611bc28985a70da61c642fb86c10bea16240498a110aef134c2e2849b0aee289c1d045a78972149431f87590e0e17142d383fa8c87194432b864d02d612e431fc52506aa1d6a097c47b08de1b9c39686390b1e196438d87130d8a05ac1d2872301920f64097886507021cca311c47b04ee1c141d3863501c3189c310862d01c218a230ec63f0c3a188c32187990c891c1623d86350c4e188431486310c1a0d0c3b1470381261ed225dc6c909761c6c1a287128df70bb402d46e58dca08a435346bd8d7a1c4235fc6310d7e1caa375c63514061cc235fc2290d811af611486ba8d43003400b80828d23001c3ba468b89de0912343c2a70e090e56287850907e60e52341c6570e060ab4397466f893a090a19dc5eb067617b22f1c95f129e176618b89568b1f178c39645898d821c9438c80930bb112ee38987270e3612ec37d436f88be0c321b4c4b705d20c9c2c4856f0b1e167c1b783688bc71b1438987270e36051437d45d98e321c3c25d86f68b67145c28a854580de01b40b24223800e002404f412b80a60bd2089c7b7022604aa097c169025d044e3db81130a8a088c141847708f2144c073827104de11f42ec85dd0b65176628980e704e209bc2ec4223874e11f4336847b08de088c30d86b10d7a140435f422388fa19b423d846f044618a431087990c59176623b84790226088c2e985b3893a10d22a2c47d022611dc526847b0c7612342a2457583fe23ba2b6c24504e915160ca857c899f194c19d865089071c5c19d8708890318e42fb441184de178a19ec33d08250f5e008809909010cfe19f830313410d7e23e835e856307d443e40fd8cca12dc15840f38a2603bc07e80f3088e1ca41d0423d8ff206fc43a422186860ba4110841882271a5c08983a90ebe11ec08983a5090611bc34986890d1e14943ca86730d16185417483fb0443162c50d414581260d0c25d40e1896e03842a284ce8227120c089875f0d1211ec23783a704421d7c0a281130a2611bc241847b0d120e9c11e826f13c2176412ec49d142108f614182218d1618541a286730d161a3c3508682828b1d7c095c47908a9044e34b86930cf204ac3af868d08f211ec23b84830a26088413b876504de278433985d90d1608cc3948435047a1a1c0a2866f0d220f24089833d0ae9051634386990ea60f5c26b89f5028a16ca110c2210ebe1a3423d868b04ba1a0c25c833d0b510fee0b58347083109762eb847908ee176421a851301ce0a0c24e827084431d7c346812b08f608843e786830f4612e42d442218d1a1f3c241852508f211ec23b850f0ce6175c2ec868b086a1e8c11083d50b52104425b859f0d1e15bc3e681a50d2108863e7822107ae132c15186eb0ea504ae3af868d09061f4c33c847908ee143c289825d04ee) (q (ReplayFast.packedGroup 6 0xf9c2f983d102de0b5c16c841f144214242fc832f08d626742f689ad0646269a25cc2d905b6135c26a433b85ae0b6423d8359065d076e16a82d90bd60cec0ed442b87ca04b211fc317133d04b616c82db047d027604e85f7085604b40cfc3a9033d10c600c800f024a020a1a0c3a90bdd0ba616a82d705b20f9c2f985eb06060f444c3899505ba0ba42f783a30be104b604e85f7025a10aa0edc2dd08362612096c52d0b8902762e9809d0bda0d0421882d905b605ac28283c703b617cc31c85e90a3617fc29083ff0b42153409685d507d612aa093c2d705b612e425b85e5024e17c228dc40f013a10ac1ad8a2a83b7174c0b5840f013a17b41a0842b0032003c042808303b60d6c4e94505881e02742f6835b0c11076e1e5809d0bda146c28283ff03b6167c2b985e88c13006400782d914ba17cc1df80828b730b5416b899d05f6264a29fc3bf0be510ae215845087cf0f9c1df40a98b7214fc054409d890a027226ac5e909aa18e42f9409d85ae0b6404e83368c0b067c301c6030c09181e16b82d908f60cda302c4310955180e25e82d705b60d2a300c47b065d067e2f7819f0032003c041419f877e067c16a82d705b2180416e86030c1218141d3860b05d225f418c89828c0b0b5416b898105d20e9c305460385ba0b5416c82db079e263c4c3836706060e9c303460185b20b6c3008605079e0c0c4d18367074e180a1dfc11b077d1676226859d01822712322c16d14a90ede28c83b70c87127c1b945cd809e075a2e5c25901a50e0623d83808acf15142e5455f8876157a2b0ca3706de02e410d455f8056157c16f4555913e07fc4af44eb946e02e2262c47d003511d6038820a881b10ec262427d84fa1b42205c353147906ae07381aa876b118c1da830e88130ca43b642ad86520bd2096c10f055a04b2176c47b05da0cd2083c64b020e193a1e2c2ad0da90ebe361806a86d7102c23a414988521152056c8db11e60a1c47e40a98152052405640f3855203ca0d9c1b3036a1ffa0bcc36b119d02d605a81788617109c2284295859a14b423e8518833f0d64510417780760b2416582cd0f260c2c1d78789052a299c3cf83c50e8606e40bb82090f660a1c357866304c2072c3d541778f2600ec1e287430372010c533879f0f920ebc3c4845d052a0c2c0f782cd0ed210e401181870aae159c2b08177033e08d435343c5878a1e4c1d7829505920b3420484eb039e103433144eb8ed20ebc533879f0f260a5401d82cb059a1eac130824b0d4510361d78a670f3e1e4c14a82cb059a198411a865e88130f14533879f0f260ebc14a878906160b241668209039a1ecc1438662878b1e4c01d81b10b9a1da21d7c30b040a1f24035803500e20b3416482e50f820c643d887c4861700fc3e487930f120a540fa82cd0ce50a5601d820f0f11076607382cb0a3209d414a83ae834306844e087c683431024206830b0fa20c5c3ec414b83420762079c27b046a12e426b80f30a6615540a543a1823605bc1f3814286670cbc1d0833283172984013818a8243048427581568743056419683c486630cbc198851302be0e8231fc159078918e609089fe89c7138c27384348c5b11ec199462b88860bc2101c1ef010d05e624a8178802f01ec101401580160052006c00d002e0212314c9b303590a3e1478a3e8c2f11f44e386170435188e21384548c3b1284120461b90da216418a88628947081c043449f8946127c28c4617812a07aa2fdc9fd088604ac02c89c68beb126424b85188bc7071c50945c58836274a2d3c5290921164e36b84508b17299438a45778d7a189a2a8c0d901aa0b342a98165022e287a293c4a5003a154c026821e8a3b039c085450188521142267c6110c2e1acc34f44bb8d1a1c0436f44a78d1a18ac39042258d2e0894398448986fa245a238c4710a01014e17b80530665120e027806888df2464496837b1085111e39a820a8833039c13a4185889e2792069c43b06f603360598a688003034c00080cc800b00140c24411838e115a1fdc0b3016224da0f3c46103cd0f7e26f878a87ab0ae45254313862625321e4c45f06110e0602784468513149c144437f82fe05ec105436b83821fca1b4c0b306f6281a1b2c83d10860c5441d4345868a24541b28800868b0d141b282f910050d161a2880486cb0bf417f8910869f24ac0fc88e0869728a41d540a5894e02921a2c2fb12390d0e47f890105f61ffa193c91b123e0bec40441f783ee0c9a19ec313063a244a0fdc8df03f2222a0fbc1fb11ca07dc448432791ba243c0fc888884df09bc1a7834b0e1d0b9e3de810a856b003400b8088854f23ac3fe82ff11d90a26244841284df1c441a4872a823f285c08f8a0083b7076c08c82b5053d09961ef87ba84bb0aec4ef4229897209ec3b3414b84c6052c1444221834a162c19e412f8c6e0abc30f4107854e0aa432d40fd805a020a079c5bd0a3903b6374827b0df903a60b5866481c31b1c35382a90d6d030e36c83fe8127083c46940918a4a03f200dc093020e0244070848d0a12144c13280e702e2030c0e4810b083e006c1d48a7081c3024c04881070e6e030e28980ef04de099407389e102e207242d9810b075200d405d8a1f01b9029606183728127041c289809104de1edc23d80f30126278405280e10e1e1c1c3858525096e08a2070c0e10bee) (ReplayFast.packedGroup 6 0x16445589c1091e22941b382fb0972229a02cc2ff05fa229402c88a6823b07fc40a81ef00e20794526877f0cda04744bb89c1091e25b41b382fb12e212e61ce82b2823b0bfc17e896d12e2016601c8059023912960f781a5094300b43a2411d949a01c4213811d03c906960a881a503110a7e29a829e834b06940a8c1fd03e608040a88882890303e411dc3db010905be08280f902c905460a8849e823b067c00e81ad023a08ec0b7415183de01c439e81ef00e207945268427040207f43b88481033e07440a884a10102039408c8a05082e0b5a250c007006a14740d6415183de01c410081fd0ee205440a983971066095c3d3449f83de183a240c48103fa0804451449985b60592240c89b03fe252a235c06502da0b6c0a144358ac619e2219c5070a2612420fcc88f11c607e449743c187820b92110c57d0441090e1df824287730ee405343c385be0f0a218c29703d90cf6490833d124a0c4448d442b82a6136220fc2cb01ce0592183c30709ce18fc19b441780aa01440b240b7816e104e098816487230e44538440b80ee0592203c4ab080e125c24c848d091e0d5a203c5010955068613c866680af068402b4173834205ca1ffc1a10c39056e0d0815a87e306842b343b783420eda1f7c1a10c850f9e0d0864483a706840e941d9834207621f0c1a10d090f7e0d0859285b3068416c43db834215121ecc1a1093d0f460d085f4879f068431443cb8342172205bc1a1016d03d60d080f4878f068436b428183420a021dfc1a109410ef60d08a5485ab068416a402f834200ba1d6c1a11449012e0d0804a842f068410b4397834216621bfc1a1082d08e60d08238855306841544367834227621abc1a10a3105960d0816486a701340e489b0869f10f41cb433f8a5e033a0dac429095d018e0118043036a018a0cdc1c70335068619f81a1071228520eac1b903a90d1e00880688683001c2bd433f875a270419f87d5062a1f2a19fc32106321f0a19dc3e109e50cc61588490865f14b4139c47b06b212420edc25310c90036350800d033e0aec0ed405780ae09ca192c07b08ce07a2096c11902590c8e187846309fd0c0e04d801c85db13b43bd42d381660b4a174c42d088a110c02d801c82e705a420b8450800b05cc002400f801e28e216fc00f09c50b76007852685b7003c2c34185801e061216cc00f0aa10b5e0078a1e85ab003c4ed42b5801e27ca017c00f005d0ac60078a108553003c2cd42a5801e2792075c00f01d5039600780e4803b003c00e4169801e10d20adc00f059a0db43d78a46814f056c05340c982d203220d9c1b10365006601580188533026c1764295880e0a52088c0710221081e007820d040e154a0ddc0c310de221c0dd87e484430d3c446419f833e0882147c641121d067e0cf828f06fe175c15285de85270d64334428f8bce06040bf8299023208840f782b485130c6440c422186fe175a103c5db02fe05f4252850f0a2a14242d682cd0b25076e21984ac833f05ec0bf81f7033e06960f88574833f05ec0bf8189856222b20bcc399056505be0ab829908ca29320aec07313ad04b615c8142825300a41de82de824f0a4c1224111840e0a3a064c3d90f75030e0d98178815719044ba896d062a25ea054c8db110e07e448340a782ba146204ec43b0311006621d8186801f17ac05385ef0152006404e800f0e6e0b5416e8918814f029c1d485f6815302a42ff80a70bee006409685f3079e0d02053c0a90bfe006409685f3013a003c2fc85dd0b2e174a00cc00f0bf2174c04e85dd078e006419285f6803302a42ff842b0be6027400787370bf217742e9808f078e0fcc1f785d50bde0d4c0b38111015614ec2a6812901921782007c0a90bfe14a42e98019001e020c04282bb014e17bc1fa84ff09c217a40cf85f702de02a42ff83f505b20f7c2f9809d0bba0f2c3d08288814f02a42ff82bb018604fc04e85dd011e0b6405485ff07be17cc15d80c307e617dc0b5816f034a17b4303815f079e104c2d2853d014e017450285fd04ee049c2d441a5879e0882061c3750c0902a60d280c3015217dc21885d5078e0f3429f41a5815217dc2e9816f86720d5c1a385f9055217b2061c0a90bee148425c80c302de174c0b583ff0b42161427982a30c0505be06180a90bee148425c84ed05b20b6c2e9816b07fe16842c284f303b60fda061c5d3015217dc21885d505ae0fac2f9809d0bba14840b583ff0b3e15bc0d285ed02de11ac2fc860702be168c2df808f027e030c02e8a050bfa09dc09384cc85af02a42fb85210862175425c809d0bba0efc2f985d302d60c941ff85f90b3e16842b7858509e60a8c0d282898bda181c0ac8153148905be0b785f901520a2419c848105530b5c16c86008513174c05485f707b6148425c816b07fe16842c284f083b718e42f482a90bc105be05485f703b60f1c0b741db815217dc21885d5077e17cc1e6816f813a177423984870ba61cdc0b58357051102a621885d507ce17cc05483f10bde05bc19d85ed0606076a0b7c4310baa02a41f885ef07ce17cc16b82d905b617e4235841b067e17b419885f10ba60d9c1a989aa815310c42ea816f05d217e423580a885d30ba419d85ec81530ce421885d507ce17cc1e8809d0bba0b644d383030bda0cec2fc85d30e6e17ac28f840b0b7202a20b7c4310baa)))) (q (q (ReplayFast.packedGroup 6 0x15410c800d0a620a0c07c808d0072003c4df408d83de01040898059038e087c04c8a3713fa02e40e781cb011903e61458241085e15c2046c1ef06c218f40ff84ce80bb1d1410d4059817205440f7822501f2044c020800d02b601740e4802d043e28dc10d84cf061602341b0863d0efa01642c7855482b702e407c81d1028f1114228414182b6074207cc1ef011601540e282dc8083010405cc0f9017207240f784a10b5902e607c82cd017214b40f7811302570ea410940b981f2113c12480b9038e0a0c51b835b146e271c09589c1057e18ec0fe40b981f207bc02a811306da14c4124844f03a210ac0d185c11382015408881ef02260db4298814f059a080c09c8141140a0b9c1cf80b9091e051c1ab40b9801a293c31d80b903fe0f0c383870d14ba1c3a0a3c3a507a2131a07cc147006607bc02a80f9040604f409c802d011601ac11d415588d205a20a3c05503de0d9c4e08249028e05c41ac8087027a04cc03581d300da088c042414783e209241b389c102aa19b40f7811300aa0fa40a3803b00d6065c119c10303a1051e2478339089e00340438139027a04cc0e9842b04ee0a0c0a3850d030a0aca0a3c52506ae12d42bf876709a2187c31081470b7a14cc1318233046a0a8431241f184920d9c02a81ef007e060c14681f102e20d643a2822303a507c61b3848f03de044c01f805502220d5c25a8183051a01c4298832504920ce40aa866d05460fa4101813902820ae42e881d3085609dc2bf81f086cf19b40f78113092214b41f4824906ce07bc08984910a521dec52641d3883e074c16ac2d503a10d9e1a4822085fb202c49e82fb12750be627b83de85eb0f4425642eb938201aa044c0f701110b764f881d085ab11141e742bf8c7607fa159c20d057d09264f880548487217c17d87e0841b0b241ab8367041907fe3bb81ff0c6508be05f824281130f6c044422b87b20dc2114c05705ed084e1e884ae831308e41e740c580220622007c383018a003a106c4e502d10626003818884030dac260816883fb1b6c313870f0e261bb40b5822883eb24ec129885883e318dc31886350c5e0f3426541e5870a12ba0d2c85d10ae0bec3ef4199898612fc0b4415b8942086a0abc46306ad0546395822f0c6104760f2811d10220be4407411d85fa0bfc4b240a18dda09ec389405580aa07bc0ca4063830a13fa030c7fb11d20bfc4734059843e003c0af8075139a07aa02ac1ef00c6055c03880a10402015439e87e880ab07bc02c806302ae015403080a1040213344528a3705f6229c221812b034902860f7815700e2018c3a081ef00b2018c0ab807102b6133402a8061117228dc17d88bf0bf6110c4fe836102560e7c00383d7083a0ef4040406180b2015451b81ef02ae133403180610402229418b80b9115101860f7815b00b2015451b84cf0456055c038873d03a209dc2fd81f5099a0ce4031820d10f222e43f88025008622fc17582490aca14e403080a10e260244387841b0ac21d5a02ac1ef02b6055c266807100c601640cf82110426066402a88ad114a01343f482fb114e102418b88a880ab06640f78059059a055c108805502a2084c0ad84cd00e2018c0cf82011172111402687f105f622fc0bc82b311960e741bd811d091e0d5c04384650ae204641d681688333018c0cc81ef00b2055c109861102b6123c22288ad099a229404383171152119c4fb89b9075a0a720ccc20100c607bc02c815704220b3402a81510456071c45182570db5056e0ab807103de1cf40ad418980260b720adc06302b606643f481891155066610087f1118e0626051862682b7018c0ad87f1118e0bfc26b415b84021fa445582ff09a9054e0ac81530285055e03184a5031105460318833040220a202ac07100aa28ca031c1ff03fa07c4477805903de018c0ab8151146e128440a82fb05fe25c44bb844305ea17ec1cf812b000e0f5c1b089c3083a0ef20abc071059a067c1088213009a205452c8151088a01c421d82fb12e205e41cf8979072e21441bd80b3010e04940ad854880c707fc0fe81f111de016410681ef02ae28dc46b81b10942205426785fb12e209242b2853900c5055e03882cd033e08441098445009a29640ab89c112da06642068375010e005402a885106fa0dec203897b12f2114429483ed07dd0666038819900aa21440adc2590bc6252a0abc97702ae13344b6415780e20c4418d808712ea25ec23389dd13ee26e41da85cf07d6171c0ab404d805a0134523816d02b501560388397026e015416a4199810228cc005885104b2094c4a58199126508ae33581f58456189a0f9c16d0ad107964b7881305f625a20d2c113043d047625383a306c5016608e8201034a01640f781f3110629342138455039e1fc403881e503ea19b424f84d7938222e224fc42705f60bfc45f849f118d13564e088a4893f123c24f836683eb06940f781f503e6080426a888283eb06940f788ad03ea21f426ac30b1499133601c874489730f440b4411d834a07bc45681f510fa0c9445489c1023912960f98201110506960ff81f103fa01640f788ef149a01c421381e508aa11440e788150cda109c0d289771382123c4b6836705f625c424fc39d05ee001c3a241a585fe05464e0896c823b0c5c452405983de06940a884a5093e074408e807103ca29343f4877f0cda) (q (ReplayFast.packedGroup 6 0x96c1278846805311bc1bc8488804b009401487da81db0944138888481bb066405540bb882e09a411640b984a220b204bc097060502ae20c82848147068c32e409b826e08ea030c13b026a0fc202dc6df0de209ec391401b8036018400680a301360afc07b83a706b218ac24783a9091a01f416b805b02c6084a04dc0610146006c05580db0756003403e82d701360d6a055c0610146003415f40618036123405180ab0596018450780bb091e0f84006858d0332077c286815d08d102ae03080a301da07440c680ab075213bc06e40ab80c2006c0768121029e0b74227848d091e04bc1d5838b00c605740aa80b90155053e030814f07560e2c0ae81fa829f0184097c3a509de21ea090c0a301da08140e8411d8a4a1d5429284c882170e9404c406181da0b7400d848f091a1d1c03080ec81e70eb4155824481db028c0a480ed021603dc07f8121056e12c450780a90b6a047416680f2823b04740bb87ad0e7e1e3c17d81e082530e3c2574121821603b416082c9023b03fc07b80f28217006c3a380ed091e042c060c0c108a903b6051811d058a03b208ec01b0c46028c246842b138e042c22a84410502064c223410b8e8e006c083c48d091e0bd2079c3db13ad03b623a89d68147021c05180db070e0744070c149095d028e043816d024a006c246848f029e10ac3a38a050a3a07cc0b081b7044602a413f88f3120e20dc47f8343016210dc09483750425018617a83d103fa12ba029c00f0d11006e172800d00360b9c16c80a100a601840b6807d027e036c0988a2105ae0eac14c863b014613142d384b281470d143cb805680c3014c172801b05ce0b640ff80a1040a16b42c7820900c2131424885a70a5a038451d80b901460a9c46a8931041e098435840e1841207744eb406180a60b9400d82d90142113c1a2839f01fe08944eb405385ca006c17382d903fe02841028209006e113c006814f057e0a7c03084c50b4e02e408e873b00a502e608381b3035603b2051c0a306aa1a0c07982a7041e1fda029c053074a12ca030c44f001a0afc21580a1006e0d141cf810b02e21cec03040938a52018a030c62d0c76248200dc1ff05ca0b9c10482050a6a07c400d85290a5a02e40908061053616b4006814f057e0a7c097820106aa024c07042e7832a07fa172c19303ff074416c80a9053607fa171c1990b1907fe0e8842b03fe188c4f1847b0b6a0cd216cc4330b190afe03f807d01ca2812050c0a10db501d603a840a856b0d241a68618848b0eb412241fd8712018a05ec2f105e6109c05e4063801a018a00dc5ad0922006c0fe42b382261242146c39b076d088e0ca81d081e30e2407c409b81e2026a090c8ff04461ffa03dc07b0241026e04d86fa817307c42c58a53017104be097860c817307c414686da807f00fc05c857084470bfc48141fb8566088c19081fa856725544b1831512b50abe25481688447254c18c894c83c3088c335408383c2020a155c1df02d1078603981e108d106f60de81c30fd90a6e14d813f03a50a6e0ae81fe80a7014c315420d85c6061a0ffc1ff12aa0c4c4a74155801a0b24106850d02aa0efc14d4229862a24920d0c141034106ee09f808680e305fc01a8071007e03941cb41b7888608a20d1c1a30cf1069e44688050382240a061c1bb034e030c0db42a1878e05a2122c4e902d102fe05f8244851b1c541578650851724c4129884e818313dc1e340bf817e030213fc231138e183a13ec157061109e641d8377108109c612d825311e909b6443883704a623ca0abc45f02ad098e1b7826282431584090426388020d5a090c01702420b92124c42908a5087e15a821e83f3003c0fc41d580860752120c0e70ad908e6157833a845f05b416c416182c208ba0fbc00f03ed08d623f83068283065c0a04233870a1d72116c09f02c907fe0ff831d0bb107fe4ad831112bd074e0ff81d2844f20ec445825311ed08962d983db0a1612420aac00d02a9088e31382270d750026004834684030804397417d864224a2026c04d02fa09b20fec1fd1205086640681bf113d07fe0ff831b063e2552100c6e3055e195a0d9c1b3020d07fe4af894f064225720fec907063a23fa0fdc31712b107c64a58949063a251a0e9c96312a60c744ae40c1818205920e4c4c5067903ce36686b50d961ab407986b883671a1c3734155856205520d5c2af078906a61008356834f030c44387e7037221c2061c0c3036606fc0de87f4834709fc34b41a1882e06a20adc3b307ed054628784fe828f065c0d38141807608e2088c2ab0c9503e61e884aa815309e4054405d801e017205cc46506ad02a60d0827d0dcd017602e891a813311042634095921a2424188890a811b124423b89e30679017600781fa80b3003c05440558052209a026c19904e100e60808232801f003c01c822c8083057c2d5821e807301042f1800f03de183c16680550b5a044401c852d078e115201cc00f03de183c3118617146e0d6c00781ef0c1e16b402a828b008211f4248850700720a12020c1ef00aa003c307847d001a0db42988041138e111402681ab140a021a020c09903ae10aa01cca41138d003e00781ef0226010416680b900aa00e41d48059038e086c08884b309f60f7a02cc1ef0226051c0a04039838a00dc02e400f808207bc0898059038e087c04a815f0436) (ReplayFast.packedGroup 6 0xec0b6849881c705744eb404d8076072c227800d0ab612741528529056201340a5405b93c2016a05ec3290179037e24d81e4814302844d083151359027e215821c80ef1584009406b88ea03f201dc9c101c600ec16482cb01d201dc0768a6700d61d2c3c0878d01be0944143809f0f1d03a6071807701da299c03580df00ee00ec07487490f061e1412882bc81c7038c01d82cb059a1e4403b80ed14ce1d4403587870f3a037c10780eb0f5103b603b83ae81d7098412686a281d300ec10782c9059a03a43a7879b04a204fa074c03b05960b3439c86b104c21d32071c0770431037e0e582cb05090116022843d03720b0a064c2d1069d030624e818102e612b205bc077016d022603b808881430c740f5407d81c601f2040c035010204dc03b84128107020c0434097851a08aa047c4fb0181018e15180ec809b0b2415b806301d6025a009c0c90e1e004c328803f03121c52009c6db0aee0324387852d04e61c1c20281e1098a124419c8013089e1c4c35d82c70c4e023c029800d024a059c074871500c603cc15b86ff021a1674026826507521c22026c54f0a9616fc0a684d301be09dc050804d075228ba086c14f0e1903a606481890e1d0326029840f01921944024817b0e29032636d86270e260d4407485a10b0a1534292857703c2131408684b50a0612dc38583a50e1208e4064871505021bfa086c62706a21c4c0b5811c81e7043408786ff056e03ca0c4c4ed0b1105ee38784ed0966189c0b58713074a1c2c25b8351023905664c9882505f626720a3c321045104fe14386a480ef01dc1c389f102f6142c1c784b3045a0124277839080ef04fc288850b059a04041c9807708ad04fe081803b032e29ba095c7b709360ac2090c67b0cfa184c33a868108e219fa06bc1c10b9502ee22b8a130035022607f8088814b072c2da409b8a5208c203fc389012e12aa03ec0d50d550126024807d07ea029a03ec04900fa01fc228850101360aec05281cf02da04a422480570285029615d8049014a112c15d819f0092026c052807f08d502962808128813f0984367409b8092115a04bc4f909ea0f4415040778596040c0a3801a809314a412e82bb007e01dc1ad804900c6169c1fa82e107920722024c03f00ee0d6c51580e107ea064c024407780ee025c1fa82e1013601840c9409b80ee025c1fa82e108f614a40358212812f11ec294825d0576067c27f82a50332110c0a9833680ef14a412e82bb033e04fc0a884ff00c60a94221807700fe066419b80e101ae025a03bc39300ee04fc01f835b1456012203bc2c500c3072c04f4049938205b415d819f0a5213fc15280631426012400d810301f601f40a1807f00af056408a82e8809300cc1a98529057601dc0e7828500ae0b2c0b680e700fa01240b281d9097a12fc1fa84ae80af01dc294825d057600fc289851708fa054423d83f5050a039c0b6813500fe01f403080bb00ae02941a5407780ee0aec23b815107ea11f4105847503da29241ea40778a520aec03b85a700c604fc17583f503d101de03b83f50a52097401f84550852110422284430036002c1b9834a80ef14a412e82bb033e048425e837f1426006c00482e3061e082201fc03f0752038201fc0770cd2270404d841d0256058401f412b8cd2087c112403f807e0a4c334841d00ee2704095852b0682087c0da84f7026606220dac9c107e60ea410f800d0a5613fc0a884dd036901de334803f0256026c20e852b07e60aec1ca8143097a01dc0318193041504ae01f847d0a560b34095420d8872083210ac4e10ef106d60da84b8807f19a410a800d0136107429583f31382087c01f825d05760e5403f814309fe06640ac82db066e0bbc152421f87e6087c090403f87520fcc0d18151042a026c334852b083a050c25e803f0b6e005404d81a307420fcc29584ff09b60dcc0cc89c1013619a420e83f3028604643bf8365051e00a425d422d89fe06d415241bd8c3606f442b831910a5089620e802d0901088e01683ca843f026c10cc9f100d508561ae8668831306241f880fb0035026e04d82bb0a560fcc1ca8121071e084a104c0a903f5026e09e83f3024203dc04d40f986ae061407c4031806207342414191829212b2097c12f0321053e0a787a0808f10f40234205931a261418c898a83d70c8411f41518a1205420f4c48d0425071622182ac82ff1ee420a414b86ae099c1ff409f838a073400d406982fe03940f581e9040e0f9a009c41b06b5002e005801300d10126024809e808f083c023814a84030924257412f825e08f2053c501095d01e619b80790402029a03bc077014e11942184089806a022201fc0a7052e00fa100c3bb061d04862858a308173048444a80b9115507fe2a080b483bf23344368253128903ae0ef820a8177003407580bb04e907f618d891a83e30fec2a441dd90360a2440b41bd86420c5c430413b810e04ec11d41b7849e20d20d9c83904e222220d8c00f0d19026e04380350135069e0d381ad837a08620a0c1410359057606a815c8357003410f416388c2058a0d1c4fb05f102de01a80b6833301cc191418d802a021c4fc824682ef044c10d877e82231b54088867882e313ac1924163842a19c20b0c2830a3905760cb803b0551037606e828482ab025c19a414f8ca20f4c386412f837206c43f641218516))) (q (q (ReplayFast.packedGroup 6 0x764e08061003a008c0f7800f00ba20ec01a8744803b2704030801d1055008e4e0807910b2270400480790fba008c00588570072131422781af001a121c18f8855091e084c22c818880f32704030801c80732704030883b003b007401c400b8712002a038c32f0ee5002e005841b0a5a2704197806e80172704227800b06b601c4294806e80e30d6c21983ab07fa06740c0823301e5002e03e83ab089e003423d8079091e01c409b8199073a002c11a800707ed01f6227800d05be06141fb407988f60eac219853513920a6429483fd07ee07941cc83b10c0101d604b81b502ca0f0c1cd83b880e30eac1cd814f02e6056c09b406f83c20232035c0a1040901a641182fb1335019617d80d7133101461f1820c809722fc45c82fb0fe100b6246838f091e06e200ec0ff01ee057407180f701fe057400680890102014416b400b86b608d41fc4009801200b40724009801204240058069071207341c7847500ca03f2005c00900d20e1403780fd005a003409c8133000e012c2ad807d003900260a484ad020a11542208479021e0a0400a800b0012048c0e5406981c201ac03489d50a5a003407c848d143101ae034832f0a5a0734019800d083612440f0843313a611dc15884b3093a005427e83e5020201ac03181a3023e044404a406989662754227800d0a5205cc07c849b07020d2a02cc18b0965013e3db830b0a0201fa024c26704d60742018c01500620adc0434031893a0054345402f9356231c4af8867131a035c40f401580ea01240b6801507ea036c254802f025a00c427b84dd02a615c405f80ee806300c4003852908ad00c600381e8805f001c02481130462026c24881eb002a0fd4024800701360854307800d09ee0a942228070802b001c02480150226073a00ac049009e00bc4fc8015089900be017816d009228bc2b884e102320ae40a184f9002a19bc20f803102c6099c09b404f80920f540278a2f0ae1013e4ea802f02da01d4003804901de13ec27b8133009e0164034826c809f09dc02780a280b319e402c806981f602a4055402f81aa29c407b813d097a04c409e80d901aa05b403a8007009200340ae80b705ae00bc103817b00f227e4517806880f3060c22680ed0156030a03ac00703250196225844902a60192038c76107ae057c117815280db23ec44882531089019e27d84f7026d015e422837d125d00fe466837d1065001e02b87b7001a001c099805700ce10fc289803f021a0eaa033c43f0a2606043db812b08f603ca02bc0570506001c27b84fb029a04dc08581b880af001c099813d009205b402b8067083e052c27b84fb026e053404c405580da0154445406d8056009c41d4057800e04f4024805700cf01b421580670109015e0248113000e04cc15c819502da00fc20f80570ec211f4242835f03ce18f448182210869015e20f816f0381001e02480ad032a05b40068151097a001c098805700ea01c420f80f5043a070203ac13101b203540b6806d040e0b5c01780dc80af040c003c0ad026a02b425e8007027e0c2a003c16d015a054c2248065074a05840a181150232113408b811b02a201240ca800d007e15c4157821d03ee015c0038a6b00ea0c3c29483370efe018c0904075897a054427f80790d360d6c05c85350241015e08b805680d305b403a8068826b024c05340ad8092065402481bb02da04ec01884f909ea051409a8015001a02b424e818d048e05a43a281e3005a0702056c4f909fa0fd402483d50372044c0318a2f0ae207dc33b8435015904ee02481bb002a13e427e83f50506063c517866f03720f54089857101df07dc33c80638366018c0db882681cf039c49581fd125d039e0738915063e2462073c31d02f9037607781c08153085c0d040a594260372027c05913c202a2018c51d01ce00b409d4029805209e42374011891a123c00881dd1382029448c800f08b600c445b8209009e20640df8487031308342768188814b0c640ee40318062029403080ba83bb004422189c11226086445881ed035e06fc2e681dc8433018422a41ed83da00444e08913001e110c246848f001a121c104820d08b2084e0a681688413008c01381dd020206f20f6c4ed0075004624781c506520044315839d03d908061ce80bc83e70964059837914d103960378084809f01bc006802d01ca03f4074804f06b501be036806f02dd07b60ab830c83d7123c0f4c14508a9079608d80e902da0ccc1a582f7065a052a074c3a9007e12ca032c00d00ce0194074404f801a0cac02780e883c3131424841d9826e137c0d141cf8402062e29481b882cf094c0c541078c8e059c30a403b8076041a060c03b018101d601d8074839700ec111407f807601fa07cc03b01f1072601d8406838300ec16a413b807604ea04bc03b012d06e601d8212811f00ec04740f1807603c20d0c03b034106d601d822a817f00ec05f41a98076098a0abc03b02ad068e01d827c833300ec0d441978076068a0c4c03b05e905be01d816e830300ec0f9417b8076105a0b9c03b02e5059601d83ee82bb00ec1ed414f80760f620a6c03b07a1052e01d856881eb00ec07a414580760f1a017c03b005d012e01d804a827f00ec1bf413780760d5a08ec03b02c9043e01d852909be0f1a086c03b001a0dfc15740f382be0512076c1f70cb903ae2bc845081d3) (ReplayFast.packedGroup 6 0x250200cc01504060004009802b000e270422781af003e009402c4013800e01e4000800b1382018400c8013064220c200cc9c100c20004003800b007600b2009c005138201840098001000e002c0498031064222841268896802700440e38001000e10dc00589c100c2113c0068321004a1d5c016888f10ee225c02c848f0076003c0ba8385042600a409f88c908b216bc1008495019222f2003c00500f2000400589c100c20024227800d004a001c466889100321d5c18d81c700e61584463848f0076084c09f82010096004a003c9c1004a00741ba800500f200040058061001206bc00881df00da0c6c18a800f0abe001c12982fd128624fc247803b065208040ec401d800a01e400589c100c2016425984c5012600c40364019914620cc1268257113222b4018855a800b00bc000801d0876008c00881c700f2009c00589c1001206bc012805906ea157c00280e700320c6c00381671285006646c89ad03aa2092002c001035e0dd42af83850032155c201802b00f20b3c00589c10012113c19c8007007201c41ad8329006a23644a289a7104a26bc02180b1046e0c14002403588760c5449f8035134900e621d815905fa01a401ac0b1046e0f4c2a4402f80f2009c0d78001003a00642ac85b10876002c4e0844f06420c74012805900520e1401d89a901a62192012c509091a11ec037401d804a2704030800100160074016c321063a231200ec0250012270403080010046071c005844f001a123c246821306421d5c3f7807302ae080445e82fb0039009601181c70002002c4e080610012113c00688cd112221e4262831b0eae231c0398561091e084c0ab84671106083c100804b0d51008e016807913820184017883300121fc40058001007e233401280270046131400d844f035e0c6c3ab88c7091e102401a88bf0096232c4e880b3067d00be0168079004e008c26280091382006c000800b00c2113c21b802f0fde20c418e8757118a123c2048035117a232417d8368805f0c84000402d800200b4190802d00f2009c01184c50016113c017803910d608cc2948034807301e400081af06ee157c18d8006805f00b400489c1003601e4000800b00c20c6c18a803902f21db4017832903f6207406b89a4807300040168027063606bc1be855f0046131400489c10016113c3bb848f006a034c034402d80f2009c0d780010032157429c802b0012270400d800b005a21b4412896301ae26bc0bc815913a22672016c079004e06bc00080190ab216c421d8023098a00244e0801b0016113c18b802909660dd42af831d005a0694432840910c100b600081af00f2009c01184c5089e10ec00c85590b6200a425983750012002c4e0801b062e08cc2af80d3134621a44108961063a26a4204806480530034243802c804700244e0801b00f200040058061089e06bc0068487004610ec00c85590b6200a4403892f1086241406b892d046604ac016c4ed0a52084c22c846c805301e4000800b138200240d7832101ce051c02b8409064e157a011c023111d009e4e080270016003c0734027801e000400589c100c2113c006848f091a084c0148023035e2704030800b000200b4227800d091a123c1098029001e0024013832100ad00a600781f9125e119c18b8922804f003c0f7840d0642051c19383410389008e1908890803b01dc44740078002002c4e08009089e06f4121886700e602f4194848f073a06a2001c015010d000600e89c100c2000445c80270016264c01184c5000e031c0d7805900220dd41c281f512760fec4c88a610aae15742018547046e0f4c06840018046131402c8385089e007401184c500b20dd44e080610012000c000401f801a121c27682af08b20832008c00b0ab600c40494003815e0fec337804901810006008801d035e000c21c800707ba15742a385570806009c000800b1382059c0658125010e013449b893907a60b4a008c01d035e000c0038027089e00342438423092608341768168800700040e38023098a001c00e80c7001627040308009089e06bc00688b70fd61d5c439831f004222cc247801104260534457845908ce21fc02280470aca000c2a38591006a20bc01480cb08420f8c00f4035801a08cc1c2801509de01d2014c8b7018e22d441782d307a6032a00fc00d090e05a414e845910fe11b42dd8044800300244e0801b00461314003801d018e002c030844f035e0034243800109da14a40c280150126019c1098691010600c42518459003e27541068375070a227445a889307f6027c1268141019e097c0ff40018046002c4e0806109660dd40008439116e0c7c01d88b2800300ec119801d0016270403081af03a6000418f88b7131e0964066400180162704030898b116600740d7800707ba15742a38027046613144e0844f001a121c18f80291312254424781c904b2084c1ba800108b20142014c01d00162704014803b03a500a60d781f28047001c00e80c70016270403081af1116246c02a8439030e155c201802313820074063806100aa246c4458007001606bc24384ed002a024c10684a308ba237a011c919018e08cc011855b0052245c12a88f68047222c06382330ab600a411381f0800f007400589c100c206bc0f7800f00ba021c48c888b1236001c21c80230bc623fc0f98233122d008e48c81710b01)) (q (ReplayFast.packedGroup 5 0x1ac04384ef000e28dc0aa80370416005c03d83851491001600280028013004400a8578800700442228002800f18f44f1806a8007002400d40018006007400680010149000e00082850016099c00081490006082c00280e9000e14b4246813709de049a005c0010325001601180010292001c1ad8003000214a40c980050415001e0068006800b007400c85e309c228dc39a4003804a063c00280010006063c081801f0cf100160f781f7003a29342b8847d0082002c0138291000a08440cd811d02da1092002c1f703de00740058535149a10cc14a800f000a28dc31d400b83de002a013c1f703de00742b88a4d08fa12444da8086804b009429484ff097a138400081490bc6005414284ef0481009629484f50031008e0008190804300442bc8441087e019a00bc3c1002d007e2ad80628037270400d400b8016007c0cb80ea803f002c000808f0075002e005801f0002052400189c1091a067c0c7801d021201fc52681f7004220244008321100d002e00f80010292123c246819f003a040c00580f10bc606ac0a9808680431a2430a805f0cb9007e00f801d149a1044521401f831e07dc34a841102ee063c0fb86970822007c3db821a803f063c0fb833904ee134c29185c30b2a122c2398672800b037c002838d0712039a002c9270042001400f8029107d007e1628001014d00160118903124e009c44681a7000a20fc1c98915149223e4125809d0aae15ac05a8261003e2342002c027111a008c06382e10009008e0108927020620fc1bd82e1122900860138021035e064c00f812e8043008441f8103120604a424b849d00b5008601084af004a127401188f8804b22341298a4911f1008649380b3004e201401080cf0a8614dc01382e10026009440240278066009a011c251004500a61bd803d1229009e0068009009e039a012c34513a22472011c9f11219007e2228010803b109c0084019828a0042009c4430023114400084548017084c0f5844509c2185a001c003001e002c00986928017003c34c8011001e1a5c30a816b082a168c2c1865d00160ce400c81c30602014a00cc00f0c2a05ac0bf401381d2021a008c1b1001e1a5c009800f0c2a03a4349816b00160ce40084013801e06c400983a90d25004e0058339001e041c34b81b10023028c04887a4801708c400582b30a5a003c15a80528017002c13b8231001e0acc04d852d0d2e1a6430a869302d602440bf868f074a06c2005c60f0226002c06281d68017002c00781ad0cb9002e04589ef0175001e2568529066100164818805107e245406b8926800301e4000800b000a001c0098011003200ec190831d03b6) (ReplayFast.packedGroup 1 0x8400180010752029a001c00506c600060008002800b0024008843f085a0074214807f088a004c4e0800504de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15674 : (runProg 6 (evenMask 217) (s15674,get4 s15674 0) p15674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  intro h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u124 := (R u122 (R u116 (R u108 Z3111 108) 116) 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15674 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6796 u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1091,(R u63 (R u15 Z2417 15) 63),(R Z4560 u100 100)⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z7195,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,(R (R Z1415 u12 12) u32 32),(R u127 Z2847 127),(R Z5337 u90 90)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z7503 u88 88),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R (R Z1844 u44 44) u52 52),(R u63 Z3233 63),(R (R Z5656 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7737,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2158 u44 44),Z3649,(R Z6294 u88 88)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6870,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1183,(R u49 Z2511 49),(R (R (R Z4827 u32 32) u72 72) u96 96)⟩,⟨⟨Z370,Z7234,Z370,Z370⟩,Z1499,(R u113 Z2953 113),Z5393⟩,⟨⟨(R u79 Z660 79),(R Z7539 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1941 38),(R u63 Z3267 63),(R (R Z5735 u32 32) u96 96)⟩,⟨⟨Z940,(R Z7801 u118 118),Z940,Z940⟩,Z2241,Z3759,Z6418⟩⟩,⟨⟨⟨Z88,(R Z7089 u88 88),Z88,Z88⟩,(R Z1283 u90 90),(R u116 (R u113 Z2622 113) 116),(R Z4879 u72 72)⟩,⟨⟨(R u65 Z449 65),Z7268,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1549 u90 90) u96 96),(R u127 Z3061 127),(R (R Z5460 u32 32) u96 96)⟩,⟨⟨(R u70 Z717 70),Z7614,(R u70 Z717 70),(R u70 Z717 70)⟩,(R u38 Z2034 38),Z3412,Z5986⟩,⟨Z984,Z2344,Z3861,Z6538⟩⟩,⟨⟨⟨Z164,Z7148,Z164,Z164⟩,Z1343,(R u113 Z2739 113),Z5209⟩,⟨⟨(R u15 Z531 15),(R Z7404 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R (R Z1759 u100 100) u102 102) u114 114),(R u127 Z3154 127),(R (R (R Z5536 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z752 79),Z7674,(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R Z2081 u72 72) u100 100),Z3498,(R Z6178 u88 88)⟩,⟨Z1059,Z2367,(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z6746 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6804 u88 88) u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u70 Z1119 70),(R u127 (R u79 Z2443 79) 127),Z4632⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z7204 u88 88),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,Z1470,Z2883,(R (R (R Z5363 u32 32) u96 96) u100 100)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z7512 u88 88),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R Z1918 u102 102),(R u127 Z3250 127),(R (R (R Z5710 u32 32) u96 96) u100 100)⟩,⟨⟨Z888,Z7748,Z888,Z888⟩,(R u122 (R u108 Z2174 108) 122),Z3683,Z6310⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7042,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1192,(R u113 Z2531 113),(R (R (R Z4851 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z376 u6 6),Z7240,(R Z376 u6 6),(R Z376 u6 6)⟩,Z1507,(R u122 Z2997 122),(R (R Z5421 u90 90) u100 100)⟩,⟨⟨(R Z693 u6 6),(R Z7548 u88 88),(R Z693 u6 6),(R Z693 u6 6)⟩,Z2004,(R u127 Z3292 127),(R (R (R Z5745 u32 32) u96 96) u124 124)⟩,⟨⟨Z966,Z7819,Z966,Z966⟩,(R u108 (R u76 Z2281 76) 108),Z3763,Z6450⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7108,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1289,(R u113 Z2633 113),(R (R Z5091 u32 32) u96 96)⟩,⟨⟨Z478,Z7279,Z478,Z478⟩,(R u127 (R u79 Z1595 79) 127),(R (R (R Z3092 u44 44) u52 52) u58 58),(R Z5486 u124 124)⟩,⟨⟨(R u15 Z728 15),Z7636,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u38 Z2041 38),Z3420,Z6110⟩,⟨(R u116 Z1006 116),Z2349,Z3868,(R Z6562 u118 118)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z7159,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1375,(R Z2750 u118 118),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z7427,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1770,(R u127 Z3165 127),(R (R (R Z5541 u32 32) u90 90) u96 96)⟩,⟨⟨(R u15 Z762 15),Z7690,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2108,Z3519,Z6194⟩,⟨Z1072,Z2380,(R (R Z4472 u32 32) u96 96),Z6753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6830,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1167,(R Z2475 u44 44),(R Z4781 u72 72)⟩,⟨⟨(R u15 Z309 15),(R (R Z7213 u88 88) u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1490,(R (R Z2909 u88 88) u118 118),(R (R Z5368 u32 32) u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z7522 u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u38 Z1925 38),(R u127 Z3256 127),(R (R (R Z5714 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z913 u114 114),(R Z7757 u118 118),(R Z913 u114 114),(R Z913 u114 114)⟩,(R u122 Z2181 122),Z3704,(R Z6358 u88 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7049,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1201,(R u113 Z2537 113),(R (R (R Z4855 u32 32) u72 72) u96 96)⟩,⟨⟨(R u1 Z414 1),Z7249,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1522 u32 32),(R u122 (R (R Z3016 u90 90) u114 114) 122),(R (R Z5432 u32 32) u96 96)⟩,⟨⟨(R u70 Z702 70),Z7581,(R u70 Z702 70),(R u70 Z702 70)⟩,Z2025,Z3318,(R (R (R Z5750 u32 32) u96 96) u124 124)⟩,⟨Z971,Z2326,Z3813,(R Z6486 u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7126 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1294,(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u124 124),(R (R (R Z5138 u32 32) u96 96) u100 100)⟩,⟨⟨Z484,(R Z7313 u88 88),Z484,Z484⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z3096 u44 44) u52 52),(R (R (R Z5510 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z743 79),Z7646,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u38 Z2045 38),Z3456,Z6126⟩,⟨(R Z1017 u88 88),(R u38 Z2356 38),Z3881,Z6616⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z7176,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1390,(R u63 Z2814 63),(R (R Z5267 u32 32) u96 96)⟩,⟨⟨(R u79 Z556 79),(R Z7472 u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1812 u100 100),(R Z3198 u58 58),(R (R Z5601 u32 32) u96 96)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z7703 u118 118),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2133,Z3582,(R Z6226 u118 118)⟩,⟨Z1077,Z2387,(R (R Z4532 u32 32) u96 96),(R Z6762 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6844,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1176 u88 88),(R Z2479 u44 44),(R Z4795 u72 72)⟩,⟨⟨(R u79 Z343 79),(R Z7225 u118 118),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1494,(R u122 (R u113 Z2943 113) 122),(R (R Z5372 u32 32) u96 96)⟩,⟨⟨(R u79 Z647 79),(R Z7527 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u38 Z1932 38),(R u127 Z3263 127),(R (R Z5728 u32 32) u96 96)⟩,⟨⟨Z922,Z7783,Z922,Z922⟩,(R u108 Z2217 108),Z3733,(R (R Z6394 u88 88) u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z7084 u88 88),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1259,(R u49 Z2548 49),(R (R Z4860 u72 72) u100 100)⟩,⟨⟨(R u65 Z437 65),(R Z7255 u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1536,(R u63 Z3025 63),Z5450⟩,⟨⟨(R u70 Z711 70),Z7593,(R u70 Z711 70),(R u70 Z711 70)⟩,Z2030,Z3357,Z5962⟩,⟨Z976,Z2340,Z3831,Z6506⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7135 u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1302,Z2700,(R (R (R Z5146 u32 32) u96 96) u124 124)⟩,⟨⟨(R u76 Z496 76),(R Z7393 u118 118),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3140 63),(R Z5525 u90 90)⟩,⟨⟨(R u79 Z748 79),Z7663,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2064,Z3491,Z6154⟩,⟨Z1046,Z2361,(R (R Z4272 u32 32) u96 96),(R Z6696 u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7186 u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1396,(R u127 Z2837 127),(R (R (R Z5329 u32 32) u90 90) u96 96)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z7494 u88 88),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1819,(R u122 Z3215 122),(R (R Z5605 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7721 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2143,Z3620,Z6262⟩,⟨Z1083,(R Z2396 u102 102),(R (R Z4544 u32 32) u96 96),Z6772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6797 u88 88),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1094,(R u63 (R u15 Z2420 15) 63),(R Z4568 u100 100)⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R Z7200 u118 118),(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,(R u76 Z1428 76),(R u127 Z2850 127),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z7505 u88 88),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,(R u38 Z1873 38),(R u63 Z3237 63),(R (R Z5659 u32 32) u96 96)⟩,⟨⟨Z864,(R Z7739 u118 118),Z864,Z864⟩,(R u108 Z2164 108),Z3654,Z6298⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6872 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1185,(R u49 Z2518 49),(R (R Z4836 u72 72) u124 124)⟩,⟨⟨Z372,(R Z7236 u118 118),Z372,Z372⟩,Z1500,(R u113 Z2955 113),(R Z5418 u90 90)⟩,⟨⟨Z669,(R Z7542 u88 88),Z669,Z669⟩,Z1978,(R u63 Z3269 63),(R (R (R Z5736 u32 32) u96 96) u124 124)⟩,⟨⟨Z948,Z7804,Z948,Z948⟩,(R u108 Z2269 108),Z3760,Z6426⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7091 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1285 u90 90),(R u116 (R u113 Z2623 113) 116),(R (R Z4881 u72 72) u124 124)⟩,⟨⟨(R u65 Z452 65),(R Z7270 u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3062 127),(R (R Z5461 u32 32) u96 96)⟩,⟨⟨Z720,(R Z7616 u118 118),Z720,Z720⟩,Z2035,Z3413,Z5990⟩,⟨Z987,Z2345,Z3862,Z6540⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z7150 u118 118),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1364,(R u113 Z2743 113),Z5210⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z7407 u88 88),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),(R u127 Z3162 127),(R (R (R Z5538 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z754 79),(R Z7683 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R (R Z2082 u72 72) u100 100) u102 102),Z3500,Z6182⟩,⟨Z1064,(R u38 Z2368 38),(R (R Z4426 u32 32) u96 96),Z6748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6816 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1124 u88 88) u118 118),(R u127 (R u79 Z2446 79) 127),Z4676⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R Z7205 u88 88),(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,Z1478,(R Z2884 u52 52),(R (R Z5365 u32 32) u96 96)⟩,⟨⟨(R u76 Z612 76),(R Z7514 u88 88),(R u76 Z612 76),(R u76 Z612 76)⟩,(R Z1919 u102 102),(R u127 Z3252 127),(R (R (R Z5711 u32 32) u96 96) u100 100)⟩,⟨⟨Z889,Z7750,Z889,Z889⟩,(R u108 Z2175 108),Z3684,Z6326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,(R u113 Z2532 113),(R (R (R Z4852 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z377 u6 6),Z7241,(R Z377 u6 6),(R Z377 u6 6)⟩,Z1508,(R (R u122 (R Z3012 u114 114) 122) u124 124),(R Z5424 u90 90)⟩,⟨⟨Z694,(R (R Z7550 u88 88) u118 118),Z694,Z694⟩,Z2010,(R u127 Z3293 127),(R (R Z5747 u32 32) u96 96)⟩,⟨⟨Z967,(R Z7821 u118 118),Z967,Z967⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3764,Z6454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7111,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1290,(R u113 Z2635 113),(R (R (R Z5104 u32 32) u90 90) u96 96)⟩,⟨⟨(R Z481 u12 12),(R Z7281 u118 118),(R Z481 u12 12),(R Z481 u12 12)⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z3093 u52 52) u58 58),(R Z5504 u124 124)⟩,⟨⟨(R u15 Z731 15),(R Z7641 u118 118),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u38 Z2042 38),Z3451,(R Z6114 u88 88)⟩,⟨(R u116 Z1011 116),(R u38 Z2350 38),Z3873,(R Z6564 u118 118)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7161 u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1382,(R u38 Z2767 38),(R (R (R Z5258 u32 32) u96 96) u100 100)⟩,⟨⟨(R u79 Z550 79),Z7434,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1789,(R u127 Z3166 127),Z5591⟩,⟨⟨(R u15 Z767 15),Z7693,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2121,Z3553,Z6202⟩,⟨Z1074,Z2381,(R (R (R Z4516 u32 32) u96 96) u100 100),Z6754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6832,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1168,(R Z2476 u44 44),(R (R Z4785 u72 72) u90 90)⟩,⟨⟨(R u15 Z320 15),Z7217,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1491,Z2912,(R (R Z5369 u32 32) u96 96)⟩,⟨⟨(R u15 Z634 15),(R Z7523 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1927 38),(R u127 Z3257 127),(R (R (R (R Z5715 u32 32) u96 96) u100 100) u124 124)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z7764 u118 118),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,(R u122 Z2182 122),Z3710,(R Z6362 u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7051 u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1235,(R u113 Z2538 113),(R (R (R Z4856 u32 32) u72 72) u96 96)⟩,⟨⟨(R u1 Z415 1),Z7250,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1526 u32 32),(R (R u122 (R (R Z3017 u90 90) u114 114) 122) u124 124),Z5436⟩,⟨⟨(R u70 Z705 70),(R Z7586 u118 118),(R u70 Z705 70),(R u70 Z705 70)⟩,Z2027,Z3325,(R (R (R Z5752 u32 32) u96 96) u124 124)⟩,⟨Z972,Z2327,Z3823,Z6494⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7129,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1296,(R (R u116 (R Z2695 u114 114) 116) u124 124),(R (R Z5140 u32 32) u96 96)⟩,⟨⟨(R Z485 u12 12),Z7336,(R Z485 u12 12),(R Z485 u12 12)⟩,(R u49 (R u1 Z1679 1) 49),(R (R (R Z3097 u44 44) u52 52) u58 58),(R Z5514 u90 90)⟩,⟨⟨(R u79 Z744 79),Z7648,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u38 Z2046 38),Z3458,Z6130⟩,⟨Z1025,(R u38 Z2357 38),(R (R (R Z4008 u32 32) u72 72) u96 96),(R Z6622 u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z7178,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1392,(R u63 Z2815 63),(R (R Z5316 u32 32) u96 96)⟩,⟨⟨(R u79 Z557 79),(R Z7489 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1813 u100 100),(R Z3200 u58 58),(R (R Z5602 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7708,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2134,Z3589,Z6242⟩,⟨Z1078,Z2390,(R (R Z4536 u32 32) u96 96),(R Z6765 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6846 u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1177 u88 88),(R u108 Z2491 108),(R (R (R Z4802 u32 32) u72 72) u96 96)⟩,⟨⟨(R u79 Z344 79),Z7227,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1495,(R u122 (R u113 Z2946 113) 122),(R Z5374 u100 100)⟩,⟨⟨(R u79 Z648 79),(R (R Z7529 u88 88) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u38 Z1935 38),Z3264,(R (R (R Z5730 u32 32) u96 96) u124 124)⟩,⟨⟨Z934,(R Z7785 u118 118),Z934,Z934⟩,(R u108 Z2218 108),Z3735,Z6402⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7085 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1273,(R u49 Z2551 49),(R (R Z4864 u72 72) u100 100)⟩,⟨⟨(R u65 Z440 65),Z7258,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1546,(R u63 Z3037 63),(R (R (R Z5454 u32 32) u96 96) u100 100)⟩,⟨⟨(R u70 Z712 70),(R Z7595 u118 118),(R u70 Z712 70),(R u70 Z712 70)⟩,(R u38 Z2031 38),Z3393,Z5966⟩,⟨Z978,Z2341,Z3854,Z6510⟩⟩,⟨⟨⟨Z139,Z7138,Z139,Z139⟩,Z1305,(R u49 Z2706 49),(R (R Z5147 u32 32) u96 96)⟩,⟨⟨(R u76 Z498 76),(R Z7399 u88 88),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3151 127),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100)⟩,⟨⟨(R u79 Z749 79),(R Z7665 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R (R Z2078 u72 72) u100 100) u102 102),Z3493,(R Z6162 u118 118)⟩,⟨Z1051,(R u38 Z2362 38),(R (R Z4326 u32 32) u96 96),Z6731⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7188 u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1398,(R u127 Z2840 127),(R (R Z5330 u90 90) u100 100)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z7499 u88 88) u118 118),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,Z1822,(R u122 Z3216 122),(R (R (R Z5606 u32 32) u96 96) u124 124)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z7728 u118 118),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2145,Z3633,Z6270⟩,⟨Z1085,(R Z2399 u102 102),(R (R (R Z4546 u32 32) u96 96) u124 124),Z6781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6799 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u70 Z1108 70),(R u63 (R u15 Z2421 15) 63),(R Z4572 u100 100)⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z7202 u88 88),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),(R u127 Z2852 127),Z5345⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z7508 u88 88),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R u38 Z1880 38),(R u127 Z3248 127),(R (R (R Z5661 u32 32) u96 96) u124 124)⟩,⟨⟨Z885,Z7741,Z885,Z885⟩,(R u122 (R u108 Z2165 108) 122),Z3680,Z6302⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6879 u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1186,(R u49 Z2524 49),(R (R (R Z4838 u32 32) u72 72) u96 96)⟩,⟨⟨Z373,Z7238,Z373,Z373⟩,Z1505,(R u113 Z2956 113),(R Z5419 u90 90)⟩,⟨⟨Z671,(R (R Z7544 u88 88) u118 118),Z671,Z671⟩,Z2001,(R u63 Z3270 63),(R (R Z5739 u32 32) u96 96)⟩,⟨⟨Z951,(R Z7806 u118 118),Z951,Z951⟩,(R u108 (R u76 Z2272 76) 108),Z3761,Z6434⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7093 u88 88) u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1286 u90 90),(R u116 (R u113 Z2624 113) 116),(R (R Z4892 u72 72) u124 124)⟩,⟨⟨Z455,Z7274,Z455,Z455⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3063 127),(R (R (R Z5462 u32 32) u96 96) u124 124)⟩,⟨⟨(R u15 Z726 15),(R Z7628 u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2037,Z3417,Z6102⟩,⟨(R u116 Z1000 116),Z2347,Z3863,Z6554⟩⟩,⟨⟨⟨(R u76 Z175 76),Z7154,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1369,(R u113 Z2744 113),(R (R Z5211 u32 32) u96 96)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z7409 u88 88) u118 118),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R (R Z1762 u100 100) u114 114),(R u127 Z3163 127),(R (R (R Z5539 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z757 79),Z7688,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2083,Z3505,Z6186⟩,⟨Z1070,Z2377,(R (R Z4428 u32 32) u96 96),(R Z6750 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6822,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u127 (R u79 Z2447 79) 127),(R (R (R Z4757 u32 32) u72 72) u96 96)⟩,⟨⟨Z300,(R Z7208 u88 88),Z300,Z300⟩,Z1481,(R u116 Z2891 116),(R (R Z5366 u32 32) u96 96)⟩,⟨⟨Z618,(R Z7515 u88 88),Z618,Z618⟩,(R Z1920 u102 102),(R u127 Z3253 127),(R (R (R Z5712 u32 32) u96 96) u100 100)⟩,⟨⟨Z902,(R Z7752 u118 118),Z902,Z902⟩,(R u122 (R u108 Z2176 108) 122),Z3686,(R Z6350 u88 88)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z7046,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1195,(R u113 Z2533 113),(R (R (R Z4853 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z379 u6 6),(R Z7246 u118 118),(R Z379 u6 6),(R Z379 u6 6)⟩,Z1510,(R (R u122 (R (R Z3013 u90 90) u114 114) 122) u124 124),(R Z5427 u90 90)⟩,⟨⟨(R Z695 u6 6),(R Z7553 u88 88),(R Z695 u6 6),(R Z695 u6 6)⟩,Z2016,(R u127 Z3298 127),(R (R (R Z5748 u32 32) u96 96) u124 124)⟩,⟨⟨Z969,(R Z7828 u118 118),Z969,Z969⟩,Z2295,Z3765,Z6458⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7116 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1291,(R u113 Z2636 113),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R Z482 u12 12),(R Z7288 u118 118),(R Z482 u12 12),(R Z482 u12 12)⟩,(R u127 (R u79 Z1599 79) 127),(R (R Z3094 u44 44) u58 58),Z5505⟩,⟨⟨(R u15 Z741 15),Z7644,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u38 Z2043 38),Z3452,Z6118⟩,⟨(R u116 Z1012 116),Z2351,Z3874,Z6586⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z7168 u118 118),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1388,Z2775,(R (R Z5265 u32 32) u96 96)⟩,⟨⟨(R u79 Z551 79),Z7437,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1809,Z3177,(R (R (R Z5598 u32 32) u96 96) u100 100)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z7695 u118 118),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2125,Z3566,Z6210⟩,⟨Z1075,Z2384,(R (R Z4524 u32 32) u96 96),Z6757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6837 u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1171,(R Z2477 u44 44),(R (R (R Z4788 u32 32) u72 72) u96 96)⟩,⟨⟨(R u79 Z340 79),Z7220,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1492,(R u49 Z2932 49),(R (R Z5370 u32 32) u96 96)⟩,⟨⟨(R u79 Z645 79),(R Z7524 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u38 Z1929 38),(R u127 Z3260 127),(R (R (R Z5716 u32 32) u96 96) u100 100)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z7772,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z2189,Z3716,(R Z6366 u88 88)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z7082 u88 88),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1236,(R (R u113 Z2540 113) u114 114),(R (R (R (R Z4857 u32 32) u72 72) u96 96) u124 124)⟩,⟨⟨(R u1 Z426 1),Z7251,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1534,Z3018,Z5439⟩,⟨⟨(R u70 Z706 70),Z7590,(R u70 Z706 70),(R u70 Z706 70)⟩,Z2028,Z3335,(R Z5764 u100 100)⟩,⟨Z973,Z2329,Z3829,Z6498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7130,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1299,(R (R u116 (R (R Z2697 u100 100) u114 114) 116) u124 124),(R (R Z5142 u32 32) u96 96)⟩,⟨⟨(R u76 Z486 76),Z7346,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u113 (R u65 Z1695 65) 113),(R u63 Z3127 63),(R (R (R Z5521 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z745 79),(R Z7650 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2048,Z3460,Z6138⟩,⟨Z1038,(R u38 Z2359 38),(R (R Z4148 u32 32) u96 96),(R Z6624 u118 118)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7181,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1393,(R u63 Z2826 63),(R Z5327 u90 90)⟩,⟨⟨(R u76 Z593 76),(R Z7490 u88 88),(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1814 u100 100),(R u122 Z3209 122),(R (R Z5603 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7710 u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2136,Z3602,Z6246⟩,⟨Z1080,Z2393,(R (R Z4538 u32 32) u96 96),Z6767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6861 u118 118),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1179 u88 88),(R u108 Z2498 108),(R (R Z4811 u72 72) u124 124)⟩,⟨⟨(R u79 Z346 79),Z7228,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1496,(R u122 (R u113 Z2947 113) 122),(R Z5378 u100 100)⟩,⟨⟨(R u79 Z656 79),(R Z7532 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u38 Z1936 38),(R u63 Z3265 63),(R (R Z5732 u32 32) u96 96)⟩,⟨⟨Z935,(R Z7792 u118 118),Z935,Z935⟩,(R u108 Z2223 108),Z3756,Z6406⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7087 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1274,(R u49 Z2610 49),(R (R Z4865 u72 72) u100 100)⟩,⟨⟨(R u65 Z441 65),Z7261,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1547 u90 90) u96 96),(R u127 Z3056 127),(R (R Z5456 u32 32) u96 96)⟩,⟨⟨(R u70 Z714 70),(R Z7603 u118 118),(R u70 Z714 70),(R u70 Z714 70)⟩,(R u38 Z2032 38),Z3395,(R Z5974 u88 88)⟩,⟨Z981,Z2342,Z3858,Z6518⟩⟩,⟨⟨⟨Z141,Z7141,Z141,Z141⟩,(R Z1311 u58 58),(R u49 Z2707 49),(R (R Z5197 u32 32) u96 96)⟩,⟨⟨(R Z510 u90 90),(R Z7400 u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,(R u38 Z1723 38),(R u127 Z3152 127),(R (R (R Z5534 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z750 79),Z7669,(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R (R Z2079 u72 72) u100 100) u102 102),Z3495,Z6170⟩,⟨Z1057,Z2364,(R (R Z4328 u32 32) u96 96),Z6738⟩⟩,⟨⟨⟨(R u70 Z281 70),Z7191,(R u70 Z281 70),(R u70 Z281 70)⟩,Z1403,(R u127 Z2841 127),(R Z5332 u90 90)⟩,⟨⟨(R u76 Z602 76),(R Z7501 u88 88),(R u76 Z602 76),(R u76 Z602 76)⟩,Z1825,(R u122 Z3222 122),(R (R Z5607 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7733,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2154,Z3641,Z6278⟩,⟨Z1087,(R Z2400 u102 102),(R (R (R Z4548 u32 32) u96 96) u124 124),Z6782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6802 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u70 Z1110 70),(R u127 (R u79 Z2437 79) 127),Z4628⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R Z7203 u88 88),(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,Z1452,Z2859,(R (R Z5352 u32 32) u96 96)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z7510 u88 88) u118 118),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,Z1911,(R u127 Z3249 127),(R (R (R Z5709 u32 32) u96 96) u100 100)⟩,⟨⟨Z887,Z7744,Z887,Z887⟩,(R u108 Z2166 108),Z3682,Z6306⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7039 u88 88),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1188,(R u113 Z2530 113),(R (R (R (R Z4849 u32 32) u72 72) u96 96) u100 100)⟩,⟨⟨(R Z375 u6 6),Z7239,(R Z375 u6 6),(R Z375 u6 6)⟩,Z1506,(R u113 Z2958 113),(R (R (R Z5420 u32 32) u90 90) u96 96)⟩,⟨⟨Z690,(R Z7546 u88 88),Z690,Z690⟩,Z2002,(R u63 Z3272 63),(R (R (R Z5741 u32 32) u96 96) u124 124)⟩,⟨⟨Z965,(R Z7813 u118 118),Z965,Z965⟩,(R u108 (R u76 Z2275 76) 108),Z3762,(R Z6442 u118 118)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7100,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1287,(R u113 Z2632 113),(R (R Z5077 u32 32) u96 96)⟩,⟨⟨Z459,(R Z7276 u118 118),Z459,Z459⟩,(R u63 (R u15 Z1573 15) 63),(R Z3068 u124 124),(R (R Z5463 u32 32) u96 96)⟩,⟨⟨(R u15 Z727 15),Z7633,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2039,Z3418,Z6106⟩,⟨(R u116 Z1005 116),Z2348,Z3866,Z6556⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z7156 u118 118),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1371,(R u113 Z2745 113),(R (R (R Z5224 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z7424,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1765,(R u127 Z3164 127),(R (R (R (R Z5540 u32 32) u90 90) u96 96) u124 124)⟩,⟨⟨(R u15 Z760 15),Z7689,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2084,Z3517,Z6190⟩,⟨Z1071,Z2378,(R (R Z4470 u32 32) u96 96),Z6752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1130,Z2454,(R (R (R Z4773 u32 32) u72 72) u96 96)⟩,⟨⟨(R u15 Z308 15),(R Z7211 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1482,(R u116 Z2902 116),(R (R Z5367 u32 32) u96 96)⟩,⟨⟨(R u15 Z621 15),(R (R Z7520 u88 88) u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1922 u102 102),(R u127 Z3254 127),(R (R (R Z5713 u32 32) u96 96) u100 100)⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z7755,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,(R u122 (R u108 Z2178 108) 122),Z3697,(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7047,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1198,(R u113 Z2534 113),(R (R (R Z4854 u32 32) u72 72) u96 96)⟩,⟨⟨Z406,Z7248,Z406,Z406⟩,Z1519,(R (R u122 (R (R Z3015 u90 90) u114 114) 122) u124 124),Z5431⟩,⟨⟨(R Z697 u6 6),(R (R Z7562 u88 88) u118 118),(R Z697 u6 6),(R Z697 u6 6)⟩,Z2024,Z3317,(R (R Z5749 u32 32) u96 96)⟩,⟨⟨Z970,(R Z7838 u118 118),Z970,Z970⟩,Z2319,Z3810,Z6478⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7121,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1293,(R u116 Z2680 116),(R (R Z5127 u32 32) u96 96)⟩,⟨⟨(R Z483 u12 12),(R Z7308 u88 88),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u49 (R u1 Z1669 1) 49),(R (R (R Z3095 u44 44) u52 52) u58 58),(R Z5509 u90 90)⟩,⟨⟨(R u79 Z742 79),Z7645,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u38 Z2044 38),Z3454,Z6122⟩,⟨(R u116 Z1016 116),(R u38 Z2353 38),Z3875,(R Z6594 u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z7174 u88 88),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,Z1389,Z2806,(R (R (R Z5266 u32 32) u96 96) u124 124)⟩,⟨⟨(R u79 Z555 79),(R Z7442 u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1810,Z3197,(R (R Z5600 u32 32) u96 96)⟩,⟨⟨(R u79 Z788 79),Z7698,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2130,Z3572,Z6218⟩,⟨Z1076,Z2386,(R (R Z4528 u32 32) u96 96),Z6760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6840,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1174,Z2478,(R (R Z4789 u72 72) u100 100)⟩,⟨⟨(R u79 Z341 79),Z7223,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1493,(R u122 (R u113 Z2940 113) 122),(R (R (R Z5371 u32 32) u96 96) u124 124)⟩,⟨⟨(R u79 Z646 79),(R Z7525 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1930 38),(R u127 Z3261 127),(R (R Z5725 u32 32) u96 96)⟩,⟨⟨Z917,(R Z7780 u118 118),Z917,Z917⟩,(R Z2214 u44 44),Z3719,(R Z6374 u88 88)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z7083 u88 88),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1248,(R u49 Z2547 49),(R (R (R Z4858 u32 32) u72 72) u96 96)⟩,⟨⟨(R u65 Z434 65),Z7253,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1535,(R u63 Z3024 63),(R (R Z5443 u32 32) u96 96)⟩,⟨⟨(R u70 Z708 70),Z7591,(R u70 Z708 70),(R u70 Z708 70)⟩,Z2029,Z3352,(R Z5783 u100 100)⟩,⟨Z975,Z2338,Z3830,Z6502⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7133,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1300,(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u124 124),(R (R Z5144 u32 32) u96 96)⟩,⟨⟨Z492,(R Z7351 u118 118),Z492,Z492⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3128 63),(R (R Z5522 u90 90) u100 100)⟩,⟨⟨(R u79 Z747 79),Z7660,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2050,Z3488,Z6146⟩,⟨Z1045,Z2360,(R (R Z4270 u32 32) u96 96),Z6658⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7184,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1394,(R u127 Z2834 127),(R Z5328 u90 90)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z7491 u88 88),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R Z1815 u100 100),(R u122 Z3210 122),(R (R Z5604 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7716 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2141,Z3613,Z6254⟩,⟨Z1081,(R Z2395 u102 102),(R (R Z4540 u32 32) u96 96),Z6768⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6867 u118 118),Z35,Z35⟩,(R Z1180 u88 88),Z2504,(R (R (R (R Z4815 u32 32) u72 72) u90 90) u96 96)⟩,⟨⟨(R Z349 u72 72),Z7231,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1497,(R u113 Z2952 113),(R Z5379 u100 100)⟩,⟨⟨(R u79 Z658 79),(R (R Z7537 u88 88) u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u38 Z1938 38),(R u63 Z3266 63),(R (R Z5734 u32 32) u96 96)⟩,⟨⟨Z938,Z7799,Z938,Z938⟩,(R u108 Z2224 108),Z3758,Z6410⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7088 u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1282 u90 90),(R u116 (R u113 Z2621 113) 116),(R (R (R Z4866 u72 72) u100 100) u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z7263 u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1548 u90 90) u96 96),(R u127 Z3057 127),(R (R Z5458 u32 32) u96 96)⟩,⟨⟨(R u70 Z715 70),(R Z7610 u118 118),(R u70 Z715 70),(R u70 Z715 70)⟩,(R u38 Z2033 38),Z3397,Z5982⟩,⟨Z982,Z2343,Z3860,(R Z6526 u118 118)⟩⟩,⟨⟨⟨Z160,(R Z7143 u118 118),Z160,Z160⟩,Z1341,(R u113 Z2738 113),(R Z5208 u90 90)⟩,⟨⟨Z512,(R Z7401 u88 88),Z512,Z512⟩,Z1736,(R u127 Z3153 127),(R (R (R Z5535 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z7671 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2080 u72 72) u102 102),Z3496,Z6174⟩,⟨Z1058,(R u38 Z2366 38),(R (R (R Z4378 u32 32) u90 90) u96 96),Z6744⟩⟩,⟨⟨⟨(R u70 Z290 70),Z7192,(R u70 Z290 70),(R u70 Z290 70)⟩,Z1409,(R u127 Z2846 127),(R Z5334 u90 90)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z7502 u88 88),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,Z1831,(R Z3227 u118 118),(R (R (R Z5653 u32 32) u96 96) u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7734,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R (R Z2157 u44 44) u58 58),Z3642,(R Z6286 u118 118)⟩,⟨Z1089,(R u63 (R u15 Z2411 15) 63),(R (R Z4552 u32 32) u96 96),(R Z6794 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15674 ok15674)
