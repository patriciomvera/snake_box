import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s36222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 945860937456959544) (lf 57349)) (node (lf 85837127663781805736230924) (lf 107214866432046) (lf 7453367402570055188518) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 131951596797976) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 113261777895476) (lf 1876069) (lf 1876069))) (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 1099000918718709842) (lf 79790579942186610048679940)) (node (lf 88255274414894044026257412) (lf 16107724912) (lf 1044943972181000252) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 8855446047466539712540) (lf 15503777927) (lf 15503777927)) (node (lf 2056427) (lf 131956025983066) (lf 2056427) (lf 2056427))) (node (node (lf 5301723143) (lf 3178869) (lf 765688906493804556) (lf 5301723143)) (node (lf 33538124898341) (lf 9150359758868735950864) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395921) (lf 9298167911833444024360) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028069) (lf 1004413776973873164) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 13087473688) (lf 909808493958610964) (lf 5838675991)) (node (lf 64325255864341) (lf 8855446040869469945872) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605901) (lf 963869282075574318) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 1004396186532397094) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204359) (lf 3277077) (lf 122609640030268) (lf 1204359)) (node (lf 270351) (lf 138551552344110) (lf 93463857561642) (lf 270351)) (node (lf 9224227823600260169882) (lf 9297915703657241051164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 9298276004821570879540) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268844169) (lf 3342663) (lf 747672307484622856) (lf 10268844169)) (node (lf 1384489) (lf 5756068777307456864272) (lf 8560199085085080240196) (lf 1384489)) (node (lf 58829174317131) (lf 810740295393460264) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554573144236) (lf 120959097626716) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 909804095509331980) (lf 82209907356971112272592904)) (node (lf 385065) (lf 7600869285471334072336) (lf 385065) (lf 385065)) (node (lf 981902380672499858) (lf 7600869300864496861228) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 860285395295158292) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 981874339434151964) (lf 909820588183601188) (lf 31337759285257)) (node (lf 1499191) (lf 6715371531134182948888) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520860) (lf 102259682132014) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050869) (lf 1004418176765280294) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 1004423676336767044) (lf 4630618117)) (node (lf 1564815) (lf 1080971125167358006) (lf 9002920932959310135346) (lf 1564815)) (node (lf 1564855) (lf 85767007617052) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 981897974504865868) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3424599) (lf 8560117987306438590472) (lf 13624254603)) (node (lf 57727112224777) (lf 702640709794234384) (lf 1098993765584617552) (lf 57727112224777)) (node (lf 44535388921925) (lf 8264952085320225423400) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323209296) (lf 122604673794056) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013707411) (lf 107212047761424) (lf 990868890010124300) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 837748700628860944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843415) (lf 102266124582956) (lf 1843415) (lf 1843415)) (node (lf 13872528070710125199416) (lf 1004423673115541524) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416458905) (lf 13087604776) (lf 108856349261860) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 9297933715856727310360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600452128) (lf 1008919572671741998) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056431) (lf 1044940128319766570) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 1004418179181199434) (lf 2617368583)) (node (lf 15100813469) (lf 123158389325900) (lf 8560172056890246201400) (lf 15100813469)) (node (lf 1459221259480481796) (lf 837755297698627612) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789388457) (lf 1117024657037197388) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743115) (lf 3514795) (lf 747674506507878412) (lf 95117487743115)) (node (lf 58827831861259) (lf 6862945479326081286160) (lf 58827831861259) (lf 58827831861259)) (node (lf 100949364644900102929432590) (lf 1008898681950797864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 1004384090159480844) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 981891930814890000) (lf 9002812830075578630164) (lf 86321931657363)) (node (lf 8929061901273685835922) (lf 8043708236831480463376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694811) (lf 119858310889516) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712016057) (lf 122608700391460) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698373275) (lf 107213927055404) (lf 127550328799268) (lf 14698373275)) (node (lf 8120639529) (lf 8855247886883911794712) (lf 8120639529) (lf 8120639529)) (node (lf 106994141370981130044981282) (lf 1135030259721961518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 1004418177570586674) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 548869) (lf 3211529) (lf 1044957721445335096) (lf 548869)) (node (lf 88521223348365) (lf 113262784528430) (lf 909818389563260966) (lf 88521223348365)) (node (lf 33539064422427) (lf 9298140881439586730008) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564549) (lf 119858847760436) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740061028098951421956) (lf 3440961) (lf 1099005867393450088) (lf 9740061028098951421956)) (node (lf 56628540203047) (lf 1080981571400237142) (lf 1098989367538040892) (lf 56628540203047)) (node (lf 15637995717) (lf 6641602578033813061672) (lf 15637995717) (lf 15637995717)) (node (lf 16040943787) (lf 138553498501216) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892722831) (lf 3342709) (lf 7231925394598193938444) (lf 13892722831)) (node (lf 3020201997) (lf 837748699420803088) (lf 3020201997) (lf 3020201997)) (node (lf 12396716465226540220432) (lf 837764092583591980) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9298276040563618513076) (lf 990896930777956364) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10268893319) (lf 756694358065217564) (lf 765703198936973348) (lf 10268893319)) (node (lf 64324987297813) (lf 9298239956233342550032) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555702301) (lf 1116991671687872558) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727732084829) (lf 1004403883113906214) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1335435) (lf 3408153) (lf 127558314950716) (lf 1335435)) (node (lf 1319067) (lf 98966985867316) (lf 990885382684540970) (lf 1319067)) (node (lf 8389107771) (lf 6862963500321660567580) (lf 8389107771) (lf 8389107771)) (node (lf 6912794663) (lf 136351656640566) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3293515) (lf 74772159692808) (lf 1138699)) (node (lf 57727112241189) (lf 6715299469142098378768) (lf 1044942872669454404) (lf 57727112241189)) (node (lf 58829979639883) (lf 11274666024) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 860268901815189512) (lf 7584211023) (lf 7584211023))) (node (node (lf 720655664502898824) (lf 3408255) (lf 1098955282677465100) (lf 720655664502898824)) (node (lf 368681) (lf 8855247882485865283600) (lf 368681) (lf 368681)) (node (lf 1761367) (lf 8855247897879028072492) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 105013293056020) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428896601853558792) (lf 1080971123422527516) (lf 828760191729549348) (lf 10330428896601853558792)) (node (lf 11437512781245968695318) (lf 8264898033328603856920) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 794719) (lf 1008908577555300398) (lf 794719) (lf 794719)) (node (lf 1153060609606975708) (lf 1044957720237375526) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 1099000917779185732) (lf 9463472261)) (node (lf 2214830105) (lf 927843788759089210) (lf 9003056040948131495986) (lf 2214830105)) (node (lf 565315) (lf 1080949679992455196) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 1135020364117164108) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624369291) (lf 3440987) (lf 909801896486076424) (lf 13624369291)) (node (lf 57728185999369) (lf 702640711807500304) (lf 57728185999369) (lf 57728185999369)) (node (lf 42336231399437) (lf 819747496258879528) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 1004411577682149384) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 878301992559493136) (lf 801722100888141844) (lf 12013756563)) (node (lf 133602945179827) (lf 8264979093723850162192) (lf 133602945179827) (lf 133602945179827)) (node (lf 2040033) (lf 11543347244) (lf 2040033) (lf 2040033)) (node (lf 16712130793) (lf 1099000914557960212) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946378259) (lf 1080971124227833896) (lf 120952453562404) (lf 1946378259)) (node (lf 31339772813337) (lf 83567984361496) (lf 31339772813337) (lf 31339772813337)) (node (lf 17248821469) (lf 15033172014) (lf 17248821469) (lf 17248821469)) (node (lf 2023647) (lf 860288695843356722) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 1098989372571549770) (lf 9597689991)) (node (lf 303139) (lf 13826023502) (lf 8117477220718175928376) (lf 303139)) (node (lf 56630687948871) (lf 9297996768450533867548) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 131955220676686) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293082253) (lf 3309923) (lf 882782497342259212) (lf 95118293082253)) (node (lf 90068884532266470469812234) (lf 8264898028930557345808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998051014) (lf 7896134297435675148328) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 1004393985764278284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339658901) (lf 1080971122617221136) (lf 7453313349478921994260) (lf 99516339658901)) (node (lf 64325255864371) (lf 9298086833846011674640) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 138550008840236) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 122609103093796) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069845) (lf 13087637548) (lf 1099005860212703268) (lf 51129237069845)) (node (lf 101717107875993) (lf 100065759117336) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876163) (lf 6863008549512073887796) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 1044957721042681906) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 286739) (lf 3522827) (lf 122608700391484) (lf 286739)) (node (lf 720662262378037388) (lf 119859854393390) (lf 1098969576328790054) (lf 720662262378037388)) (node (lf 11585104750433446281242) (lf 6641584557038233780252) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16443580645) (lf 8265105214304626065460) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001325703) (lf 3178821) (lf 630578718649188360) (lf 92919001325703)) (node (lf 100616656707719) (lf 1135026963804553306) (lf 134148203872316) (lf 100616656707719)) (node (lf 15637995657) (lf 7600833269868454576168) (lf 15637995657) (lf 15637995657)) (node (lf 16175161517) (lf 9150593986731289870426) (lf 16175161517) (lf 16175161517))) (node (node (lf 1187857) (lf 3449251) (lf 7231952416195958210572) (lf 1187857)) (node (lf 11611226252) (lf 963849490866225168) (lf 11611226252) (lf 11611226252)) (node (lf 12470512453668972421186) (lf 963864884029014060) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1135043461982748852) (lf 1098983321835044876) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12282159239) (lf 107212853067804) (lf 909818389160312868) (lf 12282159239)) (node (lf 134702322573461) (lf 702645109854011416) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839492372788972978204) (lf 927841584031383598) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 14020102025499227619420) (lf 1004410480183771174) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 1004411581708681284) (lf 7158066364012550996100)) (node (lf 1826977) (lf 1080971125033140276) (lf 97861904072754) (lf 1826977)) (node (lf 4094074909) (lf 8043555121041219354652) (lf 4094074909) (lf 4094074909)) (node (lf 15638257831) (lf 123157785346106) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3490127) (lf 747672310303211528) (lf 2885804043)) (node (lf 31338833174537) (lf 83572547584016) (lf 990900775847329862) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 1134999473395974184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 860278797419986952) (lf 16175194347) (lf 16175194347))) (node (node (lf 87970662154376) (lf 734170311808974864) (lf 8117450174931155845132) (lf 87970662154376)) (node (lf 925741) (lf 819734302119346192) (lf 925741) (lf 925741)) (node (lf 12618104422856248672278) (lf 7600878308063751618604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 891817739512496148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101715094462601) (lf 774711505823563816) (lf 1098976173398310948) (lf 101715094462601)) (node (lf 135802102669491) (lf 6641602569237720039448) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 113254932774958) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 860288695306485802) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 122608834707526) (lf 13221601413)) (node (lf 2214797329) (lf 1080966176089964602) (lf 101160438956088) (lf 2214797329)) (node (lf 1614019) (lf 6862999529118679597084) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 16107044940) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143965709) (lf 3244381) (lf 1098953083654373384) (lf 42333143965709)) (node (lf 128105521160329) (lf 8264843985735028801552) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132727140365) (lf 837761894768394280) (lf 51132727140365) (lf 51132727140365)) (node (lf 8255332435) (lf 945860934235734024) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 878304191582781456) (lf 1098959680723779604) (lf 1220629)) (node (lf 102816619585683) (lf 927820693310636048) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354475983000) (lf 1135001672419475500) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249018101) (lf 122606955348004) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361555) (lf 107213926809644) (lf 107757508788260) (lf 10537361555)) (node (lf 8120639543) (lf 981868287690653720) (lf 8120639543) (lf 8120639543)) (node (lf 942181) (lf 1008923970718318638) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 882810542271004722) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 122610311200848) (lf 11208351879)) (node (lf 1368227) (lf 1135020366734786638) (lf 8560280143281303289912) (lf 1368227)) (node (lf 12027664488512300269574) (lf 1134992876326453276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052579048063144) (lf 8265123242996786741326) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 774704907479523466) (lf 3309929) (lf 990868890009763852) (lf 774704907479523466)) (node (lf 1053944578930204834) (lf 6641602564839673528336) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092016033906830) (lf 123156577386536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 860288693293219852) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702645114753925252) (lf 1135014318145765392) (lf 882786895388966932) (lf 702645114753925252)) (node (lf 29140480991253) (lf 131951059927056) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 9298167914032467279916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 122609640030244) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 1080958479508570156) (lf 828753594928267302) (lf 51129237020685)) (node (lf 136901614280873) (lf 10201169944) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892547) (lf 102266661453876) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 122607895019576) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 12818448444) (lf 1204357)) (node (lf 990878240020267148) (lf 131954482479150) (lf 828755795293700138) (lf 990878240020267148)) (node (lf 855786745484361882) (lf 92369446043676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547845) (lf 8855419039062914973748) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907717) (lf 3342661) (lf 666607514057605128) (lf 9731907717)) (node (lf 1035927981128999074) (lf 1117015865977405536) (lf 891820483728162884) (lf 1035927981128999074)) (node (lf 1908873) (lf 8264916056523206393896) (lf 1908873) (lf 1908873)) (node (lf 16980517037) (lf 105012756471820) (lf 16980517037) (lf 16980517037))) (node (node (lf 1140957193) (lf 3219847) (lf 8560117989505461846028) (lf 1140957193)) (node (lf 3154436111) (lf 1134986279256440848) (lf 3154436111) (lf 3154436111)) (node (lf 120410953375891) (lf 1135001672419229740) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 860278798225293332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 89620667269148) (lf 828755793682972708) (lf 1253401)) (node (lf 1098979476296319124) (lf 9297861658262689251352) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218653) (lf 1008906378532012078) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020088513050675216444) (lf 1004413778718703654) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 122608700489796) (lf 2483101701)) (node (lf 1826971) (lf 1135014320561684532) (lf 882803388868755506) (lf 1826971)) (node (lf 8389107741) (lf 9297933718055750565916) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 9150566947541339553850) (lf 16577781927) (lf 16577781927))) (node (node (lf 80396297311661228071944203) (lf 3227987) (lf 9002812823478508863496) (lf 80396297311661228071944203)) (node (lf 2751766537) (lf 9150269686876188377104) (lf 990902974870585418) (lf 2751766537)) (node (lf 981897982089117834) (lf 7600869298665473605672) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 1004400582565707784) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 756694357259911184) (lf 909804095912099852) (lf 5570256915)) (node (lf 925713) (lf 8264961079325340647440) (lf 925713) (lf 925713)) (node (lf 16577650887) (lf 9150404810258172526636) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445950943288) (lf 105013293219860) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268876937) (lf 878301994170105896) (lf 990893079265738788) (lf 10268876937)) (node (lf 135801968418983) (lf 94568200896536) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 136347495530542) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 909832139498405930) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1044957722384859206) (lf 1006706695)) (node (lf 6509830161) (lf 622627) (lf 1098979471933276216) (lf 6509830161)) (node (lf 1613893) (lf 8855247889082935050268) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 1135026961187029068) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 666609714691473420) (lf 81000833945388945089052676)) (node (lf 1044936279962468488) (lf 6346436645261274316816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028331806791) (lf 9297996775047603634216) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846332147) (lf 1044957718224109576) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931263069331474) (lf 927848735286345744) (lf 765693304540315668) (lf 10182836931263069331474)) (node (lf 6863008549520194945170) (lf 1080943082922934288) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278171) (lf 8855364991469339918380) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712114361) (lf 122607894986788) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 878301994438541356) (lf 111056043720740) (lf 12550627475)) (node (lf 8120639541) (lf 1134990677302951960) (lf 8120639541) (lf 8120639541)) (node (lf 843843) (lf 1117012562409111598) (lf 843843) (lf 843843)) (node (lf 1056893) (lf 909832140035276850) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 1004423677276291154) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 14631329882) (lf 990899676335603772) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 123155772080156) (lf 15503843527) (lf 15503843527)) (node (lf 8255266891) (lf 119861129461846) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154255887) (lf 3285391) (lf 747674507984289804) (lf 3154255887)) (node (lf 1417261) (lf 7600833256674315042832) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 8265123222106065813544) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250566708) (lf 1004410478438940684) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 810733705035423876) (lf 878296495538143256) (lf 990873288056471572) (lf 810733705035423876)) (node (lf 33538930286613) (lf 9298122862643030704144) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 837768490630152238) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 127558314950692) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 1135014320024813612) (lf 882796790993616934) (lf 85837127537679366701088780)) (node (lf 1116994424628740248) (lf 113259898847256) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925283) (lf 9297996781644673400884) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1004411580903374904) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 990896933730746424) (lf 90117)) (node (lf 86322065875085) (lf 10939367470) (lf 882796791798988838) (lf 86322065875085)) (node (lf 33539064487979) (lf 136349643374616) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 8265069185507607035956) (lf 7852597349) (lf 7852597349))) (node (node (lf 9739988966106397196292) (lf 3350935) (lf 1044957723861254236) (lf 9739988966106397196292)) (node (lf 1368103) (lf 16644595832) (lf 111056043720764) (lf 1368103)) (node (lf 127007486173319) (lf 9298167905236374257692) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925323) (lf 136354072559706) (lf 1925323) (lf 1925323))) (node (node (lf 5301985295) (lf 3195253) (lf 765688907835981836) (lf 5301985295)) (node (lf 24741897609229) (lf 9297933711458680799248) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 9298275998224501112872) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028021) (lf 122604942393356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838659603) (lf 1080971123154092056) (lf 990873288056635412) (lf 5838659603)) (node (lf 33538661720085) (lf 9150593946049359642640) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398229021) (lf 981883680853491758) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 860285396503117862) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335431) (lf 3293461) (lf 120959097602108) (lf 1335431)) (node (lf 221207) (lf 878301994975412276) (lf 990885382684377130) (lf 221207)) (node (lf 4094124085) (lf 774704900902060060) (lf 4094124085) (lf 4094124085)) (node (lf 7047274535) (lf 102266795671606) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342585993) (lf 3162443) (lf 765686706262540296) (lf 11342585993)) (node (lf 2751782949) (lf 6346364587667236257808) (lf 9002920942854914785348) (lf 2751782949)) (node (lf 43435877294091) (lf 837761893560336424) (lf 43435877294091) (lf 43435877294091)) (node (lf 138554170441900) (lf 127556167467103) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 79724190736521) (lf 3539325) (lf 76971183144972) (lf 79724190736521)) (node (lf 385041) (lf 98965710602256) (lf 385041) (lf 385041)) (node (lf 1089988771729391762) (lf 98967589650476) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 1004400583371014164) (lf 16577880279) (lf 16577880279))) (node (node (lf 84626873552489231146975240) (lf 981891931620196380) (lf 93463857414180) (lf 84626873552489231146975240)) (node (lf 31339772796967) (lf 756688305382555672) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944732) (lf 927843783054671918) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 990896932522786854) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 1044942878508122180) (lf 2483200005)) (node (lf 1826959) (lf 1135007172595253302) (lf 990889780731052082) (lf 1826959)) (node (lf 499769) (lf 927827290380156956) (lf 499769) (lf 499769)) (node (lf 66528037642281) (lf 1008919572671742028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3490135) (lf 9002839845076273135624) (lf 11476787339)) (node (lf 3825541129) (lf 6641530507245635469328) (lf 1044956066809086032) (lf 3825541129)) (node (lf 51132727140427) (lf 8855247895680004816936) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194345) (lf 882810539452432392) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 810737552788455440) (lf 1044912086343876620) (lf 14161191059)) (node (lf 92487031319405306755432466) (lf 7600896307069098344464) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2040023) (lf 8043618180232095678508) (lf 2040023) (lf 2040023)) (node (lf 136905775554793) (lf 1044940126843371540) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416393353) (lf 981877088682983464) (lf 111055640952868) (lf 12416393353)) (node (lf 9076653868811560468630) (lf 810731499300438040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1117005965339246638) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 1044957720505810986) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 1004423676739420234) (lf 4764852231)) (node (lf 10805780625) (lf 131952334995532) (lf 9002893914660080746552) (lf 10805780625)) (node (lf 11953940561512599404548) (lf 102265050841116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016101) (lf 117661569302606) (lf 16712016101) (lf 16712016101))) (node (node (lf 95118293049483) (lf 3539297) (lf 765688905285795852) (lf 95118293049483)) (node (lf 90067113590792198824411146) (lf 756683907336044560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644899552838074382) (lf 1080956277062467624) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315731) (lf 105012755988492) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516071190675) (lf 1008895936393117712) (lf 828743699323617300) (lf 99516071190675)) (node (lf 1482805) (lf 8265069165716397735952) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 123156845821996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 108864469516324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618171440365453450) (lf 927836092177694764) (lf 134148203872292) (lf 8043618171440365453450)) (node (lf 8120639513) (lf 9150395792063801491480) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 1117024657037197358) (lf 1892581) (lf 1892581)) (node (lf 1056881) (lf 990896933328093234) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 90119) (lf 3227913) (lf 1098983324787834936) (lf 90119)) (node (lf 121506840682645) (lf 1335342) (lf 8560199068592405823526) (lf 121506840682645)) (node (lf 67624059232299) (lf 9298167903037351002136) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564517) (lf 123157382692916) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 3506497) (lf 5460866824533992112136) (lf 84122371432583)) (node (lf 88859811120685952419553314) (lf 1135024766928781398) (lf 115454224498748) (lf 88859811120685952419553314)) (node (lf 13356277897) (lf 6715389554328785485864) (lf 13356277897) (lf 13356277897)) (node (lf 16846250155) (lf 136355548954736) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3252619) (lf 801717704855011340) (lf 13892706443)) (node (lf 4094009357) (lf 79169937850384) (lf 4094009357) (lf 4094009357)) (node (lf 1728595) (lf 94563100639276) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 1004423672578670604) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282175639) (lf 774708756574732316) (lf 828753594659684388) (lf 12282175639)) (node (lf 93089501971846011145191444) (lf 9298275985030361579536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68725987057693) (lf 1135006070465789998) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084797) (lf 105014501015590) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1597579) (lf 3424537) (lf 134153237332028) (lf 1597579)) (node (lf 1319063) (lf 927848737702264884) (lf 828760191998033970) (lf 1319063)) (node (lf 68723570860085) (lf 774704902915325980) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 12482871354) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812045835) (lf 3359055) (lf 990866690986508296) (lf 1812045835)) (node (lf 3825541159) (lf 6862873421732043227152) (lf 1098986069003206724) (lf 3825541159)) (node (lf 50033081278475) (lf 1008898681950552104) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 1004384089891045384) (lf 7584210991) (lf 7584210991))) (node (node (lf 79724123619464) (lf 3441023) (lf 7453367388276404027404) (lf 79724123619464)) (node (lf 3020234769) (lf 9150395787665754980368) (lf 3020234769) (lf 3020234769)) (node (lf 65426781003847) (lf 9150395803058917769260) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 122605479100436) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598984) (lf 1116982328255512604) (lf 97860561813540) (lf 10330428900450345598984)) (node (lf 11437512781245968597014) (lf 9150341748868272947224) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 778331) (lf 1080966172666970158) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 1098983323579875366) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 909835989198389318) (lf 10000343173)) (node (lf 2214830097) (lf 12483584058) (lf 882806686598266936) (lf 2214830097)) (node (lf 581699) (lf 1116978477548290076) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 14362001484) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624500363) (lf 3473755) (lf 74772159889416) (lf 13624500363)) (node (lf 101716168335497) (lf 7600761199080276983824) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688525) (lf 100066832859176) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986913395) (lf 909832137216704520) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161240211) (lf 837748699420712976) (lf 828743699055018004) (lf 14161240211)) (node (lf 102816485367955) (lf 8855274904083629555728) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843353) (lf 1008900880974053420) (lf 1843353) (lf 1843353)) (node (lf 136905775456441) (lf 105014500835364) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959660571) (lf 1116999921246863400) (lf 127550328635428) (lf 3959660571)) (node (lf 66524279136309) (lf 927825091356901400) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304993) (lf 16107044910) (lf 15101304993) (lf 15101304993)) (node (lf 2023615) (lf 1004403883919212594) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3326259) (lf 1099000918181838922) (lf 10134560903)) (node (lf 319523) (lf 981897981551394894) (lf 990893079265935416) (lf 319523)) (node (lf 47834057990151) (lf 927827290380402716) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803241) (lf 136353267253326) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293049477) (lf 3342691) (lf 891789696731217932) (lf 95118293049477)) (node (lf 102815948431499) (lf 9150341744470226436112) (lf 102815948431499) (lf 102815948431499)) (node (lf 999912930287337614) (lf 8265069178910537269288) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 860280996711710732) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 1116982327450206224) (lf 828743700665794580) (lf 99516071190661)) (node (lf 33538661834789) (lf 117657408552976) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439131) (lf 8855401020266358947884) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 12818448420) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477269) (lf 981879287706239020) (lf 765703200144965670) (lf 33537319477269)) (node (lf 136901614297257) (lf 9150404799263056248856) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876131) (lf 8264961099116549947444) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 1098983324385181746) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 108864469516348) (lf 77978150488493595035746308)) (node (lf 8117288054694580748428) (lf 123156241842222) (lf 8560280133385698639910) (lf 8117288054694580748428)) (node (lf 11585104750433446215706) (lf 6715371533333206204444) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15638241477) (lf 8855401024664405458996) (lf 15638241477) (lf 15638241477))) (node (node (lf 11342520455) (lf 3195205) (lf 7231754255613330292744) (lf 11342520455)) (node (lf 127005875314855) (lf 1135026965952036954) (lf 1098993765584617532) (lf 127005875314855)) (node (lf 1908933) (lf 94569274638376) (lf 1908933) (lf 1908933)) (node (lf 16980467885) (lf 9298167939321234718810) (lf 16980467885) (lf 16980467885))) (node (node (lf 9346855575561) (lf 3506553) (lf 7453313345080875483148) (lf 9346855575561)) (node (lf 3154468903) (lf 1008885487811018768) (lf 3154468903) (lf 3154468903)) (node (lf 12470512451469747699730) (lf 1008900880973807660) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 1099000914021089292) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 810737553593761820) (lf 91264834125860) (lf 14429642887)) (node (lf 134702591025301) (lf 8043483061248158040088) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218715) (lf 12214255662) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619388) (lf 891817740720455718) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1089541) (lf 3440925) (lf 909834889686761540) (lf 1089541)) (node (lf 1269911) (lf 1116991674574110772) (lf 990889780730888242) (lf 1269911)) (node (lf 8389107765) (lf 8264916049926136627228) (lf 8389107765) (lf 8389107765)) (node (lf 16040911047) (lf 131953878499386) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 3539279) (lf 8117315064743311228936) (lf 5033287691)) (node (lf 57728185999399) (lf 8043465042451602014224) (lf 8560280150977884684358) (lf 57728185999399)) (node (lf 99740291233316286277107722) (lf 6715425583125804515368) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 1004393985495842824) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 878285499884830736) (lf 8560172032700990390284) (lf 1204243)) (node (lf 7583670289) (lf 7600878292670588829712) (lf 7583670289) (lf 7583670289)) (node (lf 12618104422856248573974) (lf 100067101294636) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393785) (lf 1004411578487455764) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416393367) (lf 92369915854888) (lf 101159096746020) (lf 12416393367)) (node (lf 101717107859607) (lf 6715389545532692463640) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 622638) (lf 1827035) (lf 1827035)) (node (lf 14093889000144529899614) (lf 105014769451050) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 1004418178912763974) (lf 13221666949)) (node (lf 270361) (lf 1116994973108994106) (lf 945857082320977976) (lf 270361)) (node (lf 1630403) (lf 810733699934355484) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 16643981388) (lf 16175145191) (lf 16175145191))) (node (node (lf 42334217707533) (lf 3277149) (lf 8560280116893024223240) (lf 42334217707533)) (node (lf 101166412513416) (lf 8855139796094808195088) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132458639373) (lf 102265856147496) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332403) (lf 1004418174752014344) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004497941) (lf 89619861962768) (lf 6789149498030877360148) (lf 29139004497941)) (node (lf 133603213631667) (lf 9664299024) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 113261241024556) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 105015306240036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 810742501865848876) (lf 1044942872669356068) (lf 10537361547)) (node (lf 66524279136281) (lf 1008889885857529880) (lf 66524279136281) (lf 66524279136281)) (node (lf 827459) (lf 1080981565829988398) (lf 827459) (lf 827459)) (node (lf 8658067577) (lf 1004410480989077554) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 127556167467088) (lf 13355835527)) (node (lf 1400995) (lf 1135020368882270286) (lf 891820483057057852) (lf 1400995)) (node (lf 12027736546106338197510) (lf 7896134290838605381660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 8855446074954330406990) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 3342697) (lf 1044912086343516172) (lf 774704907278172292)) (node (lf 1053936882281627786) (lf 6715389541134645952528) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412365) (lf 131952670539816) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434676557187077582389300) (lf 1004403881369075724) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 810733705035423890) (lf 734172511369134104) (lf 891794094777925652) (lf 810733705035423890)) (node (lf 64324987412517) (lf 136349106503696) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 9150666019036560490540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 120959097602084) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 1116987276527599660) (lf 7231952430489609371686) (lf 51131384569877)) (node (lf 136901614182553) (lf 981868287690899480) (lf 136901614182553) (lf 136901614182553)) (node (lf 1892515) (lf 8264979113515059462196) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281824) (lf 882810542673657912) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 6375997500) (lf 1335429)) (node (lf 990879889489035404) (lf 136350381572142) (lf 882798990016872490) (lf 990879889489035404)) (node (lf 1126004372998078634) (lf 8264898035527627112476) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 9150593965840568942644) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325701) (lf 3162439) (lf 6789068426640514777096) (lf 92919001325701)) (node (lf 1035920284480454790) (lf 1135030264486920288) (lf 909834882237677636) (lf 1035920284480454790)) (node (lf 127556637982856) (lf 8855211866882985787432) (lf 127556637982856) (lf 127556637982856)) (node (lf 16980418733) (lf 105015709261880) (lf 16980418733) (lf 16980418733))) (node (node (lf 44531361882121) (lf 3375485) (lf 9002839847275296391180) (lf 44531361882121)) (node (lf 11142328842320922066958) (lf 6715425569931664982032) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 133605092909203) (lf 6715425585324827770924) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 1004393986301149204) (lf 16712130803) (lf 16712130803))) (node (node (lf 13745439023113) (lf 927831143905607708) (lf 93462515236900) (lf 13745439023113)) (node (lf 1098979476296319124) (lf 6346436649659320827928) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138553499295962) (lf 1080963973643681838) (lf 138553499295962) (lf 138553499295962)) (node (lf 14020102025498824769596) (lf 105014501179430) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 945863686705791044) (lf 4630585349)) (node (lf 1237135) (lf 837769597188259894) (lf 9002893911361545863218) (lf 1237135)) (node (lf 68723570810909) (lf 810733698323693596) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 9298167921729048674362) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3277139) (lf 828737102253850632) (lf 9597722763)) (node (lf 7046766629) (lf 9297843639466133225488) (lf 1044946171204337738) (lf 7046766629)) (node (lf 1053955576127045770) (lf 98967321215016) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913796814) (lf 860288693024784392) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5570453523) (lf 878294295977984016) (lf 8117477196528920117260) (lf 5570453523)) (node (lf 11216124825265393434640) (lf 8855256889685120040976) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14430036119) (lf 9297978762848117375020) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 122605479264276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393365) (lf 837761900606865448) (lf 1044936275599491108) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 8264916047727113371672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 70925010313297) (lf 138546787221550) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105567) (lf 945860936517435434) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 1098987173548294214) (lf 1543577607)) (node (lf 794657) (lf 1335372) (lf 7453367412465659838520) (lf 794657)) (node (lf 1459221259950268482) (lf 9150395794262824747036) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15638257833) (lf 1080987063388209228) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 7231790286609372577804) (lf 81000834017446539126980612)) (node (lf 1044936279962468488) (lf 756683905322778640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523106831) (lf 927833887450169384) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 1098983321566609416) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836929063844724740) (lf 10939924496) (lf 765693305882492948) (lf 10182836929063844724740)) (node (lf 8929061901273753084066) (lf 1116971880478769168) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626206978123) (lf 9150512896649229615148) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018089) (lf 12818284580) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111123) (lf 837764099630121004) (lf 1044946171204288548) (lf 14698111123)) (node (lf 31339638497305) (lf 6715425574329711493144) (lf 31339638497305) (lf 31339638497305)) (node (lf 843811) (lf 1135026961187029038) (lf 843811) (lf 843811)) (node (lf 8658034801) (lf 1004413779524010034) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 1044950575089516626) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 15033172003) (lf 1098986069003108412) (lf 88255274414894044227608610)) (node (lf 13893165191) (lf 131951865233436) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 123159664394326) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3457393) (lf 7231871351402665394188) (lf 5301739535)) (node (lf 3020251173) (lf 94567664025616) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 9150566937645734903848) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028083) (lf 891817738975625228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 89620398587928) (lf 1098959680723976212) (lf 1237015)) (node (lf 64325524332597) (lf 8855419019271705673744) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555817037) (lf 98961147199534) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 134153237332004) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 107214463729710) (lf 909818389160493094) (lf 85837127663781805736280084)) (node (lf 9150418326558640242840) (lf 117657945423896) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1990851) (lf 12080218164) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1004413779926663224) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1004423675531460664) (lf 155653)) (node (lf 121506572230805) (lf 13086851118) (lf 8560172046994641551398) (lf 121506572230805)) (node (lf 33539064487963) (lf 8265123213309972791320) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258181) (lf 8855364995867386429492) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740061023700435124228) (lf 3375425) (lf 1099000919389798492) (lf 9740061023700435124228)) (node (lf 30239724216359) (lf 16913031292) (lf 990902974870536252) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 9298239962830412316700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925291) (lf 131956428636256) (lf 1925291) (lf 1925291))) (node (node (lf 9731956875) (lf 3277173) (lf 8117333081340843999244) (lf 9731956875)) (node (lf 33538124898317) (lf 810727101253926928) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 810742494416715820) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641205941) (lf 945860934504169484) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838921751) (lf 1116999920173121560) (lf 1044916484390387732) (lf 5838921751)) (node (lf 64325524299813) (lf 9298167898639304491024) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605853) (lf 1008905279020367918) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 1004400584578973734) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597575) (lf 3326229) (lf 122610311200828) (lf 1597575)) (node (lf 188431) (lf 837768497676632116) (lf 1044928579018129450) (lf 188431)) (node (lf 4094124077) (lf 6641602571436743295004) (lf 4094124077) (lf 4094124077)) (node (lf 7449927751) (lf 1116992771199696950) (lf 7449927751) (lf 7449927751))) (node (node (lf 11342651529) (lf 3195211) (lf 828737101985251336) (lf 11342651529)) (node (lf 31338833174565) (lf 684626311284719632) (lf 945863679390908484) (lf 31338833174565)) (node (lf 58829979623499) (lf 92364077383720) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554573095084) (lf 860264503768612872) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 88520417976457) (lf 3359103) (lf 990868890009960460) (lf 88520417976457)) (node (lf 925743) (lf 8043591143241168617488) (lf 925743) (lf 925743)) (node (lf 1089990970752647314) (lf 8043591158634331406380) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 860288693830090772) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330320810210796666888) (lf 1008913529384468508) (lf 990885382684229668) (lf 10330320810210796666888)) (node (lf 30239992635415) (lf 92369177608216) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499295900) (lf 12482723886) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050845) (lf 1004423674323501094) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 1044957722250641476) (lf 4630683653)) (node (lf 8191210140627507527822) (lf 1135014320695902262) (lf 1098976173398556722) (lf 8191210140627507527822)) (node (lf 1056829) (lf 10469359644) (lf 1056829) (lf 1056829)) (node (lf 13282196226605860044900) (lf 1080977167783411788) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3359067) (lf 882780298319200264) (lf 13624270987)) (node (lf 7046897705) (lf 6715317483540607893520) (lf 1098999263142838352) (lf 7046897705)) (node (lf 44535388921869) (lf 9150395800859894513704) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952553) (lf 1004410478170505224) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013723795) (lf 878300893047848976) (lf 1098955282677628940) (lf 12013723795)) (node (lf 102816619602099) (lf 102264245534736) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761433) (lf 9297996777246626889772) (lf 1761433) (lf 1761433)) (node (lf 16712130805) (lf 1044957719029415956) (lf 16712130805) (lf 16712130805))) (node (node (lf 6789122479188201341064) (lf 1008898686447255592) (lf 5369200676) (lf 6789122479188201341064)) (node (lf 1515577) (lf 819738698689396760) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095471648) (lf 1135020364117164078) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 1098983323848310826) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764917767) (lf 3195187) (lf 1044946177043005514) (lf 4764917767)) (node (lf 15100813457) (lf 138551552344140) (lf 8117459206319666413624) (lf 15100813457)) (node (lf 125357547602052) (lf 8264979100320919928860) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835899561) (lf 119860592590926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321394720901) (lf 3162467) (lf 828739301008506892) (lf 86321394720901)) (node (lf 90068884532267570048622626) (lf 7600815242275805528080) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532717255) (lf 1116985074618302504) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 122604942032908) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626131) (lf 1008913528579162128) (lf 7231952420594004721684) (lf 99516339626131)) (node (lf 33538930286643) (lf 8855364976076177129488) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 131952938975276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 122608834625572) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 927848737165393964) (lf 1044956066809085988) (lf 1286173)) (node (lf 101717107974313) (lf 819738700165857304) (lf 101717107974313) (lf 101717107974313)) (node (lf 1925349) (lf 1135039055815114798) (lf 1925349) (lf 1925349)) (node (lf 1056865) (lf 1004423675128807474) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 1099000916973879352) (lf 155655)) (node (lf 121506840682637) (lf 1597486) (lf 990883183661285414) (lf 121506840682637)) (node (lf 32439015923739) (lf 6346436651858344083484) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 131953475846196) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454791) (lf 3522881) (lf 630578717038575624) (lf 92918464454791)) (node (lf 88859811084653856798556166) (lf 1008926176385433690) (lf 120952453726268) (lf 88859811084653856798556166)) (node (lf 1908935) (lf 6862963506918730334248) (lf 1908935) (lf 1908935)) (node (lf 15772246187) (lf 138554572243056) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3375481) (lf 9002812825677532119052) (lf 13892706439)) (node (lf 33538124849165) (lf 927820693310390288) (lf 33538124849165) (lf 33538124849165)) (node (lf 63228026216531) (lf 927836086473179180) (lf 63228026216531) (lf 63228026216531)) (node (lf 1117027414004498612) (lf 1044940126306500620) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159251) (lf 878296495806578716) (lf 91263491948580) (lf 12282159251)) (node (lf 101716973740181) (lf 6346382606463792283672) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718491165) (lf 837769590141796398) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558109) (lf 122606687060006) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1335443) (lf 3490073) (lf 134155384815676) (lf 1335443)) (node (lf 1319055) (lf 13087703092) (lf 828760193340211250) (lf 1319055)) (node (lf 68723570860061) (lf 7600833263271384809500) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 1135009369000869946) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3408207) (lf 1044909887320260616) (lf 2885787659)) (node (lf 2751782921) (lf 684626313297985552) (lf 9003056050843736145988) (lf 2751782921)) (node (lf 58829174300683) (lf 1080956277062221864) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960527) (lf 105012487553032) (lf 7449960527) (lf 7449960527))) (node (node (lf 87970662170764) (lf 3506559) (lf 882782498147827724) (lf 87970662170764)) (node (lf 7583670313) (lf 9297969740255699828752) (lf 7583670313) (lf 7583670313)) (node (lf 47834326425623) (lf 9297969755648862617644) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 882810540257738772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345582600) (lf 1134996726765027356) (lf 97861903990820) (lf 10330428900450345582600)) (node (lf 101717107957927) (lf 9297915701458217795608) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 1116994970222805038) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 1099000915765919782) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 1004413780866187334) (lf 13221568645)) (node (lf 270365) (lf 13087752250) (lf 891813885987225656) (lf 270365)) (node (lf 614467) (lf 1134992876326207516) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 14630469708) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1155085) (lf 3490139) (lf 990866690986704904) (lf 1155085)) (node (lf 128105521160359) (lf 85771570872336) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132727140421) (lf 8264961092519480180776) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679251) (lf 1004413776705437704) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 81367887282196) (lf 14161436819)) (node (lf 133603213615283) (lf 9150422809263519252496) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711950489) (lf 1080958476085723180) (lf 16711950489) (lf 16711950489)) (node (lf 16712130745) (lf 122606686879780) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107144219) (lf 1134999476013858856) (lf 134148203708452) (lf 6107144219)) (node (lf 3825655849) (lf 10200924184) (lf 3825655849) (lf 3825655849)) (node (lf 1153045214564941984) (lf 16643981358) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 105015306321970) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 122609640030288) (lf 11208302727)) (node (lf 352291) (lf 1008919579315667022) (lf 1044936275599687736) (lf 352291)) (node (lf 56630687883271) (lf 10469605404) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175145129) (lf 138552290541646) (lf 16175145129) (lf 16175145129))) (node (node (lf 702640716170477700) (lf 3178857) (lf 909804095509135372) (lf 702640716170477700)) (node (lf 129205167038635) (lf 9297915697060171284496) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071978770998050958) (lf 8855364989270316662824) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 860285394758287372) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 99516339626117) (lf 1116999919636250640) (lf 8560117993903508357140) (lf 99516339626117)) (node (lf 33538661834773) (lf 119856431841296) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139035) (lf 8855446056262632734764) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255266907) (lf 14965932068) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129505521677) (lf 981891932693938220) (lf 801731997163995174) (lf 51129505521677)) (node (lf 136901614297241) (lf 102264782405656) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925351) (lf 8855256909476329340980) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 1099000916571226162) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 122608834625596) (lf 1106053)) (node (lf 990879889489084564) (lf 123158389325870) (lf 801734196187250730) (lf 990879889489084564)) (node (lf 102816351084699) (lf 6862945485923151052828) (lf 102816351084699) (lf 102816351084699)) (node (lf 2007269) (lf 9150548929844295155764) (lf 2007269) (lf 2007269))) (node (node (lf 84122371432581) (lf 3260741) (lf 8117197971152999383048) (lf 84122371432581)) (node (lf 127005875298439) (lf 1080987066810892384) (lf 1044956066809086012) (lf 127005875298439)) (node (lf 1613961) (lf 7895981175048344272936) (lf 1613961) (lf 1613961)) (node (lf 16980517093) (lf 9150666047623862812768) (lf 16980517093) (lf 16980517093))) (node (node (lf 1140973577) (lf 3539321) (lf 828739302619283468) (lf 1140973577)) (node (lf 3154468879) (lf 1080943082922688528) (lf 3154468879) (lf 3154468879)) (node (lf 12470512453668770955282) (lf 1080958476085477420) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 105013292859412) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 819744752848519196) (lf 990883183660941348) (lf 14429905047)) (node (lf 101167217918100) (lf 8264843990133075312664) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709890977949) (lf 963870381587218478) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 1004411579695415334) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3490077) (lf 1004413780731969604) (lf 872488965)) (node (lf 1269903) (lf 1116999922052169780) (lf 1098976173398392882) (lf 1269903)) (node (lf 4094009373) (lf 8855211860285916020764) (lf 4094009373) (lf 4094009373)) (node (lf 16040911015) (lf 136351925076026) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033385995) (lf 3211601) (lf 8560036922513145774088) (lf 5033385995)) (node (lf 57727112241161) (lf 8264825971336519286800) (lf 9003002008747719229510) (lf 57727112241161)) (node (lf 120410416439435) (lf 6862999535715749363752) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 860280996443275272) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 734172510832263184) (lf 7453376395475658784780) (lf 3422724115)) (node (lf 335889) (lf 100065222246416) (lf 335889) (lf 335889)) (node (lf 14430134471) (lf 8043600165833586163756) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 909832138022010900) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805780629) (lf 107213658374184) (lf 882806686598234148) (lf 10805780629)) (node (lf 135802102669479) (lf 774702703892070424) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 123151745384494) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 882810541734133802) (lf 2105595) (lf 2105595)))) (node (node (node (lf 882786900221427845) (lf 3309863) (lf 1004423676470984774) (lf 882786900221427845)) (node (lf 6509830169) (lf 1135009371618508858) (lf 990893079265771576) (lf 6509830169)) (node (lf 1663171) (lf 98966515908636) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 16912449612) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3318163) (lf 666609713080860684) (lf 42334217805837)) (node (lf 127555698237606) (lf 9150287701274697891856) (lf 127555698237606) (lf 127555698237606)) (node (lf 1695823) (lf 8264979106917989695528) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 1004423672310235144) (lf 7718199347) (lf 7718199347))) (node (node (lf 83417800140907063963435012) (lf 107212048007184) (lf 747678906030800916) (lf 83417800140907063963435012)) (node (lf 133602945163411) (lf 981863889644388368) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 8043708252224643252268) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114409) (lf 122607492284452) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550643867) (lf 878300894926897196) (lf 1098986069003108388) (lf 12550643867)) (node (lf 3825639465) (lf 1080947480969199640) (lf 3825639465) (lf 3825639465)) (node (lf 876647) (lf 1135024762163740718) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 891817741525762098) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 127558314950736) (lf 11208417415)) (node (lf 1466531) (lf 14362894422) (lf 909834881834975292) (lf 1466531)) (node (lf 12027736550504384708614) (lf 117658213859356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960523) (lf 9150593980134220103758) (lf 7449960523) (lf 7449960523))) (node (node (lf 774704907479523460) (lf 3441003) (lf 1098955282677268492) (lf 774704907479523460)) (node (lf 8633913990596238000266) (lf 6862963493724590800912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434573) (lf 136350717116456) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724918087124272316468) (lf 122604942229516) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 810731505810817156) (lf 878294296514854936) (lf 909808493555843092) (lf 810731505810817156)) (node (lf 64324987412501) (lf 138548129792016) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 9298276000423524368428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 122610311200804) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 1116999921515298860) (lf 828753596270444582) (lf 51131384569869)) (node (lf 833265998702641304) (lf 1116976278525280280) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1990891) (lf 8855274923874838855732) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1004410481391730744) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 14965932092) (lf 1597573)) (node (lf 270363) (lf 136352529055790) (lf 891806189405831210) (lf 270363)) (node (lf 1126004372998078618) (lf 8855193845887406506012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449944167) (lf 9298167918430513791028) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342520453) (lf 3211591) (lf 666607515668217864) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 1117024662070427760) (lf 7748542345840383574084) (lf 8486322021408760414342)) (node (lf 1663051) (lf 9150359772062875484200) (lf 1663051) (lf 1663051)) (node (lf 138554573144292) (lf 107764958093380) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 5435957261) (lf 3391869) (lf 882782497342455820) (lf 5435957261)) (node (lf 385069) (lf 6862999522521609830416) (lf 385069) (lf 385069)) (node (lf 133605361344659) (lf 6862999537914772619308) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 860280997248581652) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301653) (lf 927848736091652124) (lf 882798990016725028) (lf 31337759301653)) (node (lf 134152566751380) (lf 756688303369289752) (lf 134152566751380) (lf 134152566751380)) (node (lf 123160135155868) (lf 1116992771199516718) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980599029) (lf 122606687223846) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1004418178778546244) (lf 1409392645)) (node (lf 1564823) (lf 927848737836482614) (lf 9002902918560800620594) (lf 1564823)) (node (lf 95509714816837451367415836) (lf 819740897712652316) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076870068535266164902) (lf 9298239979323086733370) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3342675) (lf 7231952413996934955016) (lf 10403029131)) (node (lf 31338833158153) (lf 6198808649475800924176) (lf 1098989367538090058) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 7896017203845363302440) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 1004403881100640264) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 774708755769425936) (lf 8560199054298754662412) (lf 10134659219)) (node (lf 1466419) (lf 9150404794865009737744) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 837764093791649836) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164280) (lf 945860935041040404) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715631349897) (lf 878304193193394216) (lf 1098979471933243428) (lf 101715631349897)) (node (lf 9076653869361651925158) (lf 8855211858086892765208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555735073) (lf 13825065006) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105535) (lf 990896932791222314) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 1099000917913403462) (lf 2617319431)) (node (lf 10805813401) (lf 1597516) (lf 882806687403638840) (lf 10805813401)) (node (lf 1459208065340948484) (lf 9297969746852769595420) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 136905372803301) (lf 1117015860944044108) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017453136196747268) (lf 3473761) (lf 7305577262904345001996) (lf 81000834017453136196747268)) (node (lf 127555698237576) (lf 6641584550441164013584) (lf 127555698237576) (lf 127555698237576)) (node (lf 61028197556295) (lf 11274911784) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1099000913752653832) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931262867980292) (lf 13087408144) (lf 801722101559345172) (lf 10182836931262867980292)) (node (lf 8929043885775664726162) (lf 1134986279256686608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398212635) (lf 9298086849239174463532) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185273) (lf 14965768228) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 878304193461829676) (lf 115454224498724) (lf 12550627467)) (node (lf 66524279119897) (lf 7600869289869380583448) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 1080987063388209198) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 122607492530226) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3522875) (lf 1044957723190165586) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 15033983072) (lf 108857020432444) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 138548935098396) (lf 15503909063) (lf 15503909063)) (node (lf 13355992209000575352874) (lf 138552827412566) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 3154239499) (lf 3482023) (lf 7453232280287582666764) (lf 3154239499)) (node (lf 4094009387) (lf 8264916043329066860560) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434513) (lf 8855446054063609479208) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905641320629) (lf 1004411577950584844) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1677910023) (lf 107212584632344) (lf 882786896194338836) (lf 1677910023)) (node (lf 31339638464533) (lf 9150566924451595370512) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057755) (lf 927840484519739438) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 134155384815652) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 107214597963822) (lf 91264834306086) (lf 85837127663781805736280076)) (node (lf 1116994424628641944) (lf 119856968712216) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990819) (lf 1116991671688069172) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 105015709139000) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 1044940129259290680) (lf 286725)) (node (lf 121506572230797) (lf 113260637044782) (lf 891803991053746214) (lf 121506572230797)) (node (lf 67624059232307) (lf 9150566928849641881624) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258149) (lf 9150512901047276126260) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740061028098481635332) (lf 3408193) (lf 1099005865245966440) (lf 9740061028098481635332)) (node (lf 30239724199943) (lf 981902379597906006) (lf 1044946171204288572) (lf 30239724199943)) (node (lf 1630405) (lf 774711497971826728) (lf 1630405) (lf 1630405)) (node (lf 16040943819) (lf 136354475212896) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3309941) (lf 801717703512834060) (lf 9731956871)) (node (lf 4094009381) (lf 819734300642885648) (lf 4094009381) (lf 4094009381)) (node (lf 12396716473473078771788) (lf 819749693805674540) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1135043461982863588) (lf 1004418175020449804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893331) (lf 1134996726496591896) (lf 1098959680724140052) (lf 10268893331)) (node (lf 64325524299797) (lf 9150666003643397701648) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057741) (lf 1080962874132037678) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 860288695038050342) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3375385) (lf 127556167467068) (lf 1204363)) (node (lf 10551960966120767406094) (lf 878304193998700596) (lf 1098971775351881770) (lf 10551960966120767406094)) (node (lf 4094124061) (lf 6715389547731715719196) (lf 4094124061) (lf 4094124061)) (node (lf 7986798663) (lf 113261912113206) (lf 7986798663) (lf 7986798663))) (node (node (lf 6198790635083801870468) (lf 3260747) (lf 74770817515528) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 6641512492847125954576) (lf 990899676335702084) (lf 22542605918217)) (node (lf 50032947060747) (lf 927833887449923624) (lf 50032947060747) (lf 50032947060747)) (node (lf 1957999) (lf 1004379691844468744) (lf 1957999) (lf 1957999))) (node (node (lf 720655664502898824) (lf 3383707) (lf 1044912086343712780) (lf 720655664502898824)) (node (lf 7583686673) (lf 8264952072126085890064) (lf 7583686673) (lf 7583686673)) (node (lf 8929206034056095482002) (lf 8264952087519248678956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1004403881905946644) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345598996) (lf 1080953531236483100) (lf 1044928579017981988) (lf 10330428900450345598996)) (node (lf 65424633258023) (lf 8043537104443686584344) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 963872580610506798) (lf 1826911) (lf 1826911)) (node (lf 16980549853) (lf 1044940128051331110) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 1098986074036666436) (lf 4630814725)) (node (lf 1318945) (lf 102265520750650) (lf 9003001997752602951730) (lf 1318945)) (node (lf 1441222253529727008) (lf 1008892084880785436) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 108807751488355205487820840) (lf 1117005965339246668) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3391835) (lf 891787497708158984) (lf 11476885643)) (node (lf 7046766601) (lf 6862891436130552741904) (lf 1099005860212703312) (lf 7046766601)) (node (lf 51132458688581) (lf 9297969753449839362088) (lf 51132458688581) (lf 51132458688581)) (node (lf 140753663541480) (lf 891817738707189768) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 8560280119092047478796) (lf 14161207443)) (node (lf 100617462112403) (lf 7896044212248988041232) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711868569) (lf 927836086473424940) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554745) (lf 1098983322371915796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 1008913530189774888) (lf 115454224334884) (lf 1269787)) (node (lf 3825655861) (lf 837753097467314200) (lf 3825655861) (lf 3825655861)) (node (lf 12987084341976450596896) (lf 14630469678) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023663) (lf 1099000916034355242) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 1044957722653294666) (lf 4765048839)) (node (lf 1008894837687255184) (lf 13825064995) (lf 909828285167910968) (lf 1008894837687255184)) (node (lf 1630279) (lf 8855274910680699322396) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 123159127523406) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743109) (lf 3195235) (lf 76969840771084) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 92368640737296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 1134999473396219944) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 860278797688422412) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657349) (lf 1080953530431176720) (lf 7305739396888977145876) (lf 86321931657349)) (node (lf 31339638579237) (lf 9150512881256066826256) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 136350985551916) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 111063492804644) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537051025429) (lf 11544059948) (lf 1098999263142838308) (lf 33537051025429)) (node (lf 136901614297269) (lf 7600878297068635340824) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 1135043453861691438) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 1044940128856637490) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 107764957872188) (lf 155659)) (node (lf 121506572181645) (lf 117660831105070) (lf 1044926379995037734) (lf 121506572181645)) (node (lf 67623924949035) (lf 756690502392545308) (lf 67623924949035) (lf 67623924949035)) (node (lf 1908965) (lf 138550545711156) (lf 1908965) (lf 1908965))) (node (node (lf 9731907719) (lf 3547567) (lf 6789032397843495747592) (lf 9731907719)) (node (lf 88859811120682653817520134) (lf 1080983770423492698) (lf 127550328799292) (lf 88859811120682653817520134)) (node (lf 1630345) (lf 774711499985092648) (lf 1630345) (lf 1630345)) (node (lf 16980517099) (lf 8265123247394833252438) (lf 16980517099) (lf 16980517099))) (node (node (lf 927820697673220230) (lf 3424633) (lf 828739301277106188) (lf 927820697673220230)) (node (lf 11611234445) (lf 9664053264) (lf 11611234445) (lf 11611234445)) (node (lf 50033618214931) (lf 11543101484) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135041812513980596) (lf 1044957718492545036) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642899) (lf 89620667023388) (lf 882796790993436708) (lf 14429642899)) (node (lf 134702591025331) (lf 702645107840745496) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839492374438441861196) (lf 100060658843694) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329235005) (lf 882810541465698342) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597587) (lf 3375389) (lf 891820491177246788) (lf 1597587)) (node (lf 1564833) (lf 981883685752750132) (lf 9002839868166017318962) (lf 1564833)) (node (lf 4094074925) (lf 94568469331996) (lf 4094074925) (lf 4094074925)) (node (lf 15638257863) (lf 119859250413626) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3457359) (lf 6789149491433807593480) (lf 5033271307)) (node (lf 7046766631) (lf 7600743184681767469072) (lf 909835981749305414) (lf 7046766631)) (node (lf 99739700883462732043010058) (lf 1116985074618056744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 122604673597448) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170760) (lf 3539327) (lf 7748515293456293724172) (lf 87970662170760)) (node (lf 368657) (lf 6863008529720864587792) (lf 368657) (lf 368657)) (node (lf 12618104422856248672326) (lf 819749695282135084) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 1004410478975811604) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1135014318951071772) (lf 990889780730806308) (lf 10268893333)) (node (lf 101717107957911) (lf 774702701878804504) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 1135009369000722478) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 860285396771553322) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 108864469598278) (lf 10000375941)) (node (lf 6509830173) (lf 1008908582051905594) (lf 909828284765143096) (lf 6509830173)) (node (lf 680003) (lf 6715425576528734748700) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 15033172044) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 42332338626571) (lf 3539291) (lf 990866690986868744) (lf 42332338626571)) (node (lf 128104447402121) (lf 7895909104260166680592) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 9150404808059149271080) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679219) (lf 105012487913480) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 837748700024881168) (lf 81369229459476) (lf 7748434236364146507923)) (node (lf 133602810945683) (lf 9297996761853464100880) (lf 133602810945683) (lf 133602810945683)) (node (lf 2039961) (lf 1116987273641558060) (lf 2039961) (lf 2039961)) (node (lf 141303956283625) (lf 105014769303588) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 94568939110444) (lf 909834881834975268) (lf 6107389979)) (node (lf 3825655833) (lf 963853888912736280) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 16912449582) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 122607492366386) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 120959097602128) (lf 13355786375)) (node (lf 417827) (lf 1080977173353726030) (lf 1098979471933440056) (lf 417827)) (node (lf 12027736550504854511682) (lf 981870486714155036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016041) (lf 8265105228598277226574) (lf 16712016041) (lf 16712016041))) (node (node (lf 774698310208405636) (lf 3211625) (lf 76971182948364) (lf 774698310208405636)) (node (lf 837764100167843978) (lf 774698303832293392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1071978770998018190) (lf 9150512894450206359592) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 1004400582834143244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6641530511650192507012) (lf 1134996725959720976) (lf 9002839851673342902292) (lf 6641530511650192507012)) (node (lf 64325524299827) (lf 123154966773776) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675210) (lf 9150593961442522431532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 115461539381284) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537050976269) (lf 1008900885470511148) (lf 9002812839971183280166) (lf 33537050976269)) (node (lf 101716973658265) (lf 927825091357147160) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990887) (lf 9150404814656219037748) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 105015708975160) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 122609103093820) (lf 1138821)) (node (lf 990879889489084556) (lf 131952334995502) (lf 828755793951522858) (lf 990879889489084556)) (node (lf 138001260109995) (lf 756690504405811228) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876165) (lf 8265123228703135580212) (lf 1876165) (lf 1876165))) (node (node (lf 92918464454789) (lf 3293509) (lf 9002641686692668473352) (lf 92918464454789)) (node (lf 819747502366670982) (lf 1080987068958376032) (lf 1098999263142838332) (lf 819747502366670982)) (node (lf 15637979273) (lf 8043555127638289121320) (lf 15637979273) (lf 15637979273)) (node (lf 16175112365) (lf 9298240000213807661152) (lf 16175112365) (lf 16175112365))) (node (node (lf 18143082815497) (lf 3187075) (lf 8117396131735627300876) (lf 18143082815497)) (node (lf 7449468971) (lf 1116971880478523408) (lf 7449468971) (lf 7449468971)) (node (lf 133605361377491) (lf 1116987273641312300) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 122605478903828) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 837759151358033948) (lf 1044926379994693668) (lf 7896026202252887867526)) (node (lf 134152768102578) (lf 8855139800492854706200) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053766813) (lf 981884780365135918) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227422780) (lf 909832139229970470) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 107764957970500) (lf 1409359877)) (node (lf 1564827) (lf 1135006073083625524) (lf 7453367409167124955186) (lf 1564827)) (node (lf 8389107757) (lf 9150359765465805717532) (lf 8389107757) (lf 8389107757)) (node (lf 16577781959) (lf 138550948364346) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3162451) (lf 765686707470549000) (lf 5033517067)) (node (lf 3825541157) (lf 8855121781696298680336) (lf 945866977925791818) (lf 3825541157)) (node (lf 1053962173398212802) (lf 810740297004122152) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 860285394489851912) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 878287698908119056) (lf 891789697402585100) (lf 5570207763)) (node (lf 925737) (lf 7896026197850478526480) (lf 925737) (lf 925737)) (node (lf 16577650899) (lf 8855256905078282829868) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 1004413777510744084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094446217) (lf 878300894658461736) (lf 101160438923300) (lf 101715094446217)) (node (lf 100617327796375) (lf 7600833261072361553944) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 131948912148526) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 1004411579963850794) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1044943978019749958) (lf 1105927)) (node (lf 270353) (lf 113262784528460) (lf 1044936275599523896) (lf 270353)) (node (lf 1728707) (lf 8264952078723155656732) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 1008926169741606988) (lf 16712016103) (lf 16712016103))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 6789068428839538032652) (lf 80999653353768227677749252)) (node (lf 127554691580040) (lf 9297861653864642740240) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535523139655) (lf 8855274917277769089064) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 1044940126038065160) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182728842672787832836) (lf 927831143100301328) (lf 747678907372978196) (lf 10182728842672787832836)) (node (lf 133603213598867) (lf 1008885487811264528) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978131) (lf 8265069181109560524844) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905641238713) (lf 105015708942372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 819749701120606252) (lf 990900775847247908) (lf 14698127515)) (node (lf 3825639449) (lf 1116976278525034520) (lf 3825639449) (lf 3825639449)) (node (lf 942183) (lf 1008926169741606958) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 1004411580500721714) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 134155384815696) (lf 13355901063)) (node (lf 29140078370853) (lf 14630469667) (lf 107757508788284) (lf 29140078370853)) (node (lf 14430101703) (lf 119857237147676) (lf 14430101703) (lf 14430101703)) (node (lf 7449960491) (lf 9150666037728258162766) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3539307) (lf 6789149493632830849036) (lf 1171471)) (node (lf 1053944578863022218) (lf 774698305845559312) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523155985) (lf 138549740404776) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724936101522781798452) (lf 882810539720867852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 810733704834072708) (lf 774708756306296856) (lf 81369229656084) (lf 810733704834072708)) (node (lf 33538930286629) (lf 8855401004873196158992) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956382669815962) (lf 819754091852234798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 127556167467044) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 1135001675037114412) (lf 8560118003799113007142) (lf 85835946946058649289785356)) (node (lf 1116994424628740264) (lf 1134990677303197720) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1925315) (lf 9150422829054728552500) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 891817741928415288) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 115461539381308) (lf 1138823)) (node (lf 270359) (lf 138549404860462) (lf 909820588183748650) (lf 270359)) (node (lf 1126004372998013082) (lf 9150341751067296202780) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7986815079) (lf 9150666023434607001652) (lf 7986815079) (lf 7986815079))) (node (node (lf 92919001391241) (lf 3293511) (lf 666607517010395144) (lf 92919001391241)) (node (lf 1035927981061849222) (lf 1135043456478969976) (lf 8117477227315245695044) (lf 1035927981061849222)) (node (lf 50033081294923) (lf 9297933724652820332584) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957100675244) (lf 115461539487826) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 5435957257) (lf 3416479) (lf 891789696731414540) (lf 5435957257)) (node (lf 3154485265) (lf 810727102864588816) (lf 3154485265) (lf 3154485265)) (node (lf 1089990970954113218) (lf 810742496027377708) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1004396185324437524) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619751945) (lf 13087506460) (lf 891806189405683748) (lf 18143619751945)) (node (lf 134152768102548) (lf 6641584554839210524696) (lf 134152768102548) (lf 134152768102548)) (node (lf 1135030266232520860) (lf 1135007169977434158) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599005) (lf 945860936248999974) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 990899682979577924) (lf 2483134469)) (node (lf 1826967) (lf 13087719478) (lf 909824986633027634) (lf 1826967)) (node (lf 1564859) (lf 837755296490569756) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 13825065036) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3359063) (lf 828737103596027912) (lf 11476770955)) (node (lf 57728185999397) (lf 6346382602065745772560) (lf 990907372917112912) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 8043591156435308150824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161873) (lf 105012487749640) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094675) (lf 878296495001272336) (lf 945832893065330700) (lf 10403094675)) (node (lf 32439284441139) (lf 9297978747454954586128) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 7600896322462261133356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 1004418175557320724) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805780617) (lf 927848736896958504) (lf 107756703416356) (lf 10805780617)) (node (lf 9076653869361651925142) (lf 9150359763266782461976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695248) (lf 963883575726948398) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056439) (lf 1004423674591936554) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 122609103142986) (lf 4764803079)) (node (lf 10805813393) (lf 119859854393420) (lf 8117450199120411656248) (lf 10805813393)) (node (lf 11953940561512599404548) (lf 9297978754052024352796) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145189) (lf 1135030259721961548) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321394720907) (lf 3490145) (lf 8559955859918876213260) (lf 86321394720907)) (node (lf 1400875) (lf 6715371526736136437776) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 981877083783921704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 860268902083624972) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931263069331460) (lf 963877532305375248) (lf 801722102901522452) (lf 10182836931263069331460)) (node (lf 8929061900174174208146) (lf 113259361976336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 50033349713947) (lf 117659287601196) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018041) (lf 107764957872164) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111115) (lf 94568939356204) (lf 120952453726244) (lf 14698111115)) (node (lf 3825541145) (lf 98966247473176) (lf 3825541145) (lf 3825541145)) (node (lf 876579) (lf 1117015860944044078) (lf 876579) (lf 876579)) (node (lf 1056889) (lf 945860937054306354) (lf 1056889) (lf 1056889)))) (node (node (node (lf 22541666230281) (lf 3178813) (lf 1098993770618060882) (lf 22541666230281)) (node (lf 88255274414891845003001860) (lf 16107462768) (lf 990900775847247932) (lf 88255274414891845003001860)) (node (lf 14430036103) (lf 9298140883638609985564) (lf 14430036103) (lf 14430036103)) (node (lf 1958123) (lf 123159932829786) (lf 1958123) (lf 1958123))) (node (node (lf 5301723147) (lf 3539313) (lf 747674509326467084) (lf 5301723147)) (node (lf 3020251149) (lf 8855211853688846254096) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192781) (lf 9150593959243499175976) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664576181) (lf 909832137485139980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691192343) (lf 837759151089598488) (lf 891794095449096212) (lf 3691192343)) (node (lf 64325255864357) (lf 9298140877041540218896) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555816989) (lf 12080021550) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 860280998456541222) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 102265520603182) (lf 1098969576328626214) (lf 85837127663780156267462668)) (node (lf 1116994424494424216) (lf 123155503644696) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8929278100447367282850) (lf 1135006070465986612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 122607895183416) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p36222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cd622a9334a643112c99052e98b2e4ba2278c5b709e10bbe13982ee85e709cc17942f184e60bc22b7c5b30add11962288464897f115425f44b988aa12e225bc455096d1c4613a871089d716dc27544e98b6e13a2277c5b709dd0ef622083bc878311041e043c388820f0a28fc4570a3d108621f8420883710fc20d4419887e106214ec27105390a661388298853f09c414f42f584e60bd21acc27506b10d7613a835c8a4f115c293452188ae148214bc271052d14fe2da853e877711041dd43bf88820efa1b0c27506c10d6e13a835a86bf09d41af42f784e60bda242c453090912ee22a84ba897b115425e452588ae14922bbc5b30aed15ce2d985728ae316cc2b845758b6615d22e6c5b10b994e6e229939e87db0fb49cd537388ae4dca993c275264d4c36220930ca777014c45453a5a74a04ba9dcc1a7276f236c415c911105515ae2b58244a76b05749a98460a76721cc461c8e1118521c64888870a76301c412253af84c604ba9d6c1d504214eae37a890788c2225c48353a9826a333a9d3c823120d4e96038829aa747185c23253a18d1e1a542ff539f80f218ec2424461889211829cec5f1004a0a6a9cdc4410e42062c1df53998b521f942e1533789fe4cda9cbc7770b2e1ea2291c4570a454e560ef9393820a091241bc88f106d4e46050938f84c607129c6c7790835171e2d485c6a7171acc35885fea71311040c583baa70f236c487c911121d4e161f083e307a22e829c1c3e107c625d29c0c6310ce1333e224804502b64d4c23045238dce148a5f5cccf17d54ca60e980e30421148e0a6852293971fa499493710bfd26164e583df1309107621f841c90bb220c42e4ccf87be0f3c667537f846208fc0e24beb97d60f345d5537d828614929bdc01d004a029a9bcc5b50b6215429bbc1dd083d4dd6036829ca6e716cc2da851ea6e318e431a87d0868309bc1a0536f84ba07129b6c4570286148a9b5c77908394ca63f49328a6d3115c29153678c42017c325808726cb23c4406c8d510194d8e13886310531107e21f841ea6c310fc3bc841ea6bf075410b535d8fa61bbc3ca535b84be03a409653598c0a192a22ec44908b94d5e3028460a53f134426784c5253d4b8608e811f211d37be9709357079e0f8c6f75357a5c22f8c1e88bdaa6ab09b405b82e8912f235444b482391aa208a9a9c899104b220c41252e58c764b929a8c7d9088d4d3e07480e3259e01c4018534d90b2210a9a5c0f50fce1f429a4c4530b6e16d4242474b8e961d743e84863816e0b9a098c91710c504ae098822d02554d1e0848128a68b17fc37d869ca6874a9c30492c4a6830534293445f8076117c041933f9012224a99ec03b08bd4cee01892eb06aa0efa99cc0c109714cde28284f916a1217e493885e906308bc120812883f316a42e281f90eeb23643b9c91f106103d63ba87730bfd03c6078801701e90a6e138829aa66b030425d52e584e24b92999c6110eae19c2998c0c109794cbe30786830d3d4cb644588df91c2237a995c771039e1042994c6b10fa14c9e373814d06b9086e36b85ff0e3a1c3210cc2190452086a992c375026a0572991c60704fd4c86314806708e94c7e153931d84fa4c6e0429319908a202648c8808a62f0b0413e53158fee2242989c2bb05f609f2988c1e502b94c3e134838506020a023fec7fd120a1bda986c72b032a0efa451c8a3122e2242985c6c50d861f42984c6e50f060d7a983c13702b94c16305838905014c0e12782270b8620e449388d6a603057497fc849104323e4410483b8aca089c463891f10751d3e3a1874f0fa14bf60c0871503561cfc97dc82d11c2244a3adc17f0e2e0eac39f886f124e24320bcc7770ae505ce0bc801902e51d263a4875b0fa14be63d4869ca5e7115434680cb09754b7e09f813d0489213e979884ea59f080c10480e3048a04f413880ed0062080c10492ce90af09d41c892de89db16dc2764805900a215a97bc855113f235444f489b922e228a3fbc7f71135001e00380010c460a3297ac89b25e7245c47648a988a222a242cc91710b14bc644e88a491771ff445d400980120004477c62108e51fee3fd88ee90d31ff4434489d8ff62272428c91910a122a630c8464900320044544867922e213a42dc8671216216a977c6230c954bb60a1817690372374352c8fd1035064e0c7819300611a8635285e50d414bae0c8818d0061061e0c4818700614ba63bb81d70ae54b9e30786c6a5cb01e414e4711871a05041ae470b8e22179c38552e387b20f1c1ea8ccea5c30f641e383d717d54b7e0a086dd06b94b7630187370de14b6e1168235042d4b561d683f884fb09a413e51a984e217bc1a9829e86d346a41b492d4a45b48b496d836506ee46b296dd23106ce47121b4c369239a0d9c91a51a9a3520dec1b2837723614b663de87b503aa10721b4c36906fe46aa4b4d2d314320c8c4b4529388ae1154228927b25124a4c94b84c70aaa297a96ad1a925a948be0a080310bf60d7a8d4d22f06de0e148d4522fa37a0dac91752d7864a0ce458452d5a36648ac1b99258a45b48b48db836b24a14b4e192833912814b4603892cf80ea0912966c32506722c5a86ac05108c942660278176a1174b34845803500724352845d2cd213200fc84552cd806e00f4021908ca59717f42fd8093013a00c2964c25b088d) (ReplayFast.packedGroup 6 0x1b1c446866d270a331270ad43d1656512470f87e5033a162c9f2822d04c62f8c6fe84f31c0e4e6435a84ef11b623642338477118223e470a81810a661ec43cb53e5a87a2cac12d87e5033a37f42798e0727320424471812f111a4f9422352db863a34aa96cc21925b6085c96c8128a8430984a1052d98096023ca234df784be28d45198437085234ac6fb80e926b610fc0ea812b0422090c08294650282107496c87c128d71264363546980a24e7aa33c78105da107aa18c43f2861519602580690061518e0dd8550a8c34d142e15459846a04ba9f2c0a327c950fe23d84ea833b50fc0ce8315a8b603a418a501b820a04b20cec315033a512434c8e1ea033078420e482f8bca17d4386419d833a0c56695831d1b11067662d8e21087250fca248e1f28b2386c132945b01ce03843488697061e06749c18cc4833b48847108c5b1bfa03342c6901b049a50fc6c48315062647f480c81c7046a07f4097882f013e0b2c4018be302e649440ce9176a03303343ec9019203a0934a1f8a35146651744438447078a517c091809f048a4bac6f7545f825e0b740838655053e17fc3928928a8bb1f643b988f9284e1e5c6fb8765083d516ea1f812b2706028c662545998b638846fe858d251a16e42d2544b85d6512aa2bc47b09dd515646388d8a8a707f4a28c8351115513ea088460a89b119c31f807d0935512e1a88030a8930c946c444138396104a9f2ccc507be4f92a23c1d103a600c2209c42d0825511636d936c915b231c456544383aa4d82a20c5c7276e06b2a1fcb2b287b0c8c6c4543b8e161ba2a1cc5870d323882a1bc7230fa150d624f94338d5e137aa18c77d083a1b8637087d0a85f09fca159358a85b192ca15c7fb108950a63c0841ea84f072c21381fca69f10b49a754258b161f5c2e254238396104e3b58412a8431fc42e6541f8d0a0bc2881c3092205507612d87e50b8d506e0b38161006123a647488c10a654f5e3f593d6a833171c9db81aaa82f01f414182d6a82b01f409745c1839607f43b988d90b81504e13f9411909a2262a07c81b0b8d503604f826327f2502e11d81c4a8131dc424f8564812f025c073812aa80f111c9ca81aaa80b4bac1e054038f0615daa00c0a327d94ffe34b85fea7fb039c0708030a7f716942ba534f8ed6162c3eb934ea7f3027c1318126a7ef062c1df53f5809e03b29f9c107025d4fc63cb8837906e248a917c66d245d4fbe051812aa7db042409753eb839e15929f4c18b07814f9e05093aea7cb02845f153e380da0a6a9f0c10909de1b1c9efc491025d4f769a785c4a7b718c414d53d9830206aa9ebc2610b3217329eac1d70ae94f4e11a8128a7a3123c09753cf910624829e6c88b11be171a40ec81d11154f2e3ba81fca79307340fe53c7a65a17129c2c7e527094f162c48dfca78701249e0c0c101e54efe0fe87750b894ef63bb857491ff223447f53a384ca17329cac82d11154e161ef92c8a7070c846c453818ed2158a9abc4c923a14d3e3cb934591f2236299ec8df27314cee42e883ea64b239c46b53239006235a034c06900d6091298fc60f0ce14c4e11388eaa61f1ad427753058c124eaa981c60f270148be35a86c697d7162c2e149cb829a1b9c1af498591f21e6a497c0cd025524b613889ca9257013c9a7492988824cea493c615268924962d4930283f3093c0fc445f8892117a48fc039263d1d6e1e9875a923b09d491749198b664e5248bc03b26ad24469c1898492174e145f5490588924cf2431c67b10c523be22588ee91fb010c98248e18c164c3a46ac269264523360229324911f181c989427984d209e2172c26d05c90ba613682e885cf09b417345c58b521712237c44b08dd11d62258474851f09ac147428b84d60a2a146c26b051912c622684b084ff09a413f427b84d209ea171c26d05c50a061348280868709bc1a1445b8892116a231c44908c5144e227851288e3112c2384473889611ca288c44f0a2115962d5856489bf16bc26f4839911e20e205cc88f01712236447888c90fb223c43e4875911e21d2113c8e1044d20d6470883491632384458488391c2233240ec8e1103920b6470882c8027220c009484d9106213240cc8831031203e441880e90d7220c43547ff91aa1ffa40bc8d5102d23ee47e88fa915f23f445748c19222230247cc91f1239231e48f88c690f3247c43c48e7924e239a401c9271005231649388c4917f249c45f48ab924e22aa43bc92710ed21be493886e91ef23e448248d391f2234a440c8f91101234648588d090c3242c43048139216204a45ac9191169210648b88408feb245c3fa48b7922e22da3d9c92f0f6523d649487b291d724b43d948e992561eca473c9250f6519f647b867c91cb23d433e45e191ce1782420c8e50bc120fe47585e0907b23a42f04227907e089a41cc841044d204641e8226900720e411340b9902202e2009c80300251ffe3ff80128ff31fe400947f58fea004a2b1c5ab0ac514be2d6852e8a6316b429845338b5a14ca271c5af09c513862d784e0895f113425744b3889a12ca28ac44f0a29170e2d485c28b7f16a42df45c18b5217029cfc45127454e6612d9398a71b10fc9c641798b6605e29bac27126e9435622890d4a6d710fc9b5537d88ae4df29aac67b26a94ce622a9338a6831b9c9a0533188aa4cc2984c2752611)) (q (ReplayFast.packedGroup 6 0x54047a58043197a0d8ca8995172a0b541442555179d623d2c65e83631efe0ae4a5a55139e96010c65e836329be3e3c306951310960a04a8ac32904fd544e7a59501008632f41b19505904654140ae55118c422102a87c61921a95436439950b905a069aa84c84911ee1bcaa83c1bb07f93dfe7a58f7f05f253caa82c1f31f15540e36d8706a9ef1b3ca7b8f82aa0304dc09a8f9f1f0653fe21f844129fb05343738360a9f71a0c34e54f988c23e3a309c61321a953de21f84410d921b341b0814d1f3d3dfe17d8f7e8007000c00282e910b60d0aa75c43f29d553d61e78d38a9e710fca0f54dd8646361aa69c6dd06b537e62138df8997b32f47a554cb9026211a65ed4cb1f0632f41b88f1906ce3e1c1b98fab29a311040dd8deb8eb20fe265ecdeb29ba534c65e8deb05a23ac401c82a10c1a09fc425882308821d841fc819903763c64a68815aa9b718443864deba9a632f41508fa70c0e53cc7c7804711aa212c422880d112e1fec6f54f93841e42626f5cf8f078a32f4150844108c63e4c1fc8199014a3ac4043808900b6017c6f54e118f4e1c2a6f5ccbd1f4e0a842208f9b0a0614042a585450c9237ac708861f29b54ece9d983aa9f273e9c65e82a10e5e539c7c9848f05ad53ce65e94f185ae53be30b94d8a9db31442148c5ca9d702fc17752ff82b64bfc46a54e98c42017c23a54e382b64bfc13f54d3a9a632f411e822f29c602940e254e78c424d62a71ccbd29a606e416954d39f0e11046f794d30eaa538aa72c14302e9538e16a8cbca9bf1864a6c54d39f0e11046f787bd0f961d8c3378cbca99732f4150843f08820d6c1ac8e390dba04cc78c8fab0712010c305827f1096212441188f702b6534c0cc872f07f237bc7c34cbd9e96532c2208cbd29bd5386a6783f6a9bf32cc1908d76a9bb124c7c754d9809a1192a69c43f08820d6c36486dd0dea3eaaa68c43f088204cc09a83591f0532f622094d907ea06641e28f4b29a21cbca6981bb0ec2070c2a38f191f4e3ac4021860705824d9c65e8719030a536e1d593b30a655366a698f8729ae153ca6854d7879a0f3c5cf54d58a9e0fd2a68d4d3088206741fb83d11f0d533e3de84410f96533c3b154cba9963e0c22094d0a9a7532c7c184411e9653461b383731f0e53347d554cf83760fd2a66c75907ed532e21f844106b638e436e8f191f560e247a554c98882531e0368296a98b10cc9a854c38ed6239aa60c86f110952fe023845b282209f2a5ec51b0a7d1b8637286e0a9771dac3cb54b9a2d649bc1c491b6a96f0f64377926ea96b010c13c41fd81a2092c0fe54b38fe24e8aa19c103286552c638a81810a654e1612c80fb270a171aa57c039057a182c1bf94ad810e4c6413f54ab80ba00ec043933f08b952a638a81810fba09540d38827105a22fc48985330e7e119c31f849aa94f07843c185728f2b1f5c3ca54a5820a041c01841d383a6074404ac095011600c2a51c1cb0ed61042a50c57b093e13cc95c43ab8e3206141d5549f8b1607f2a4ec1810e2a14c2a4dc58d1b1121e643c88f4a933213441f5497867a5256375839ca927162c6c454918c1a11829a2d3450f3536262168d88a91f523c16382b92375523e86082bb214952363b58e1ea917171ca42887511c552269758031068e0efaa43c34b08391ce638b83d30e714f2e9e585c282970f4c0a5548587a605fc38b83aaa907065429f4b998afa2e62a40c7691c3d51fe12a81aaa7b309549ec547d8e2a1cea0a5c17f28f1051e0a58147048931fe0c0947897ef161c2c4857b18fd2e465fb85870b162e425fbcbf70b122e62a3dc5870b1231f2a3cc7dd28330954a0c5477802a007c079547584a610cc3ec83d7088d39d673a8b8309e62d9a73ac50109ee39d2a39c43f03aa0912a2bc10d0d6a515aa38c1d5083d1e063da877d0f024b9c2ff4e6b9cd613ec5b94e9589fe13e47234e619cc23a52a37c48b09120b5a703c1851c0d51b61b18e3906d1519643c8886a8bf02fca2ec68505e539de17980c3017e04b2730ce6109e639daa2dc1d526d551261e38b3ca87b1b743865439830a1c64113887307514c8e2d481812646171a993d32703b60d629f8c6150e114f1602e828ea64f4c9c9e2835aa7cb07ec11181a2a7bb1da43cb53c58dca15ca9c2c4df270722bc46e52db867e4caa71cc14106b11e562e193450f29388607d80f91b85387e3eb93dc9c37115c22a85709c2b075410a4e078e320ea26fec1db048937de3b587691c7120de41b81fc9b13072c3b593f103f934ae4158810998b06ec0b94c5b8c0a118a5f1c877100610440bd833d077d21ee441887a9657036c40c8898946b1fec4494a3380fa0a0c31f82da833b512470f819d1c3628cc5f18e2127ae37dc62d4a33a892387ca1e8b2b28b64e0c6628d89063a34ac34c80e91c42316c126943d1656512470f87d9033a386c3f882650b9a15e4a2d80cd146a28cc6c4831d1a56038407386970d220c3c6fe8235024651744438447078a517c1694dfd833a386ca1e8b2b04ca0c56051812e833b0674a1e8b2b17c638846fe831518b537f6a248e1f033a37de21a86991a552f8ea1e8b2b2892387c21c8df718b50676a1e8b2b2892387c0ce8c5b04be4f946fe8d8928724b6a0ced43d1656512470f819d1c2a38843f493c527ca098c5f18dfd09e6381c9cc86b511c6) (q (ReplayFast.packedGroup 6 0x3ddc3de84410f961cbc3b18f31299e0fd4a9c8f149e633e1c7b195351d5a017c01d862108920a84a7388ed11e21fdc420880d112e11cc339808508c6135425081191ece4cd47714ecba09e3e1c3de87cb1d9641cc82b902f20b611240238f310ec654d4a668ec69e633e1ca928fd50882067439b8ff707f206ec0cc93a91e6141ce220952f29aa421c83994e10332551c150829729920fdc02b8ed7295e401aaa3c0472a4d53862208def07f2401a839d4d52a4a3f9c02387bd0f961d8ca9a8ed700be5384150827f10962034042811f20e5538622094e107ea3d0ca9cc1992751535622095392a8e1cbca9482a129a954a6023952904fd551e02384412a7e0fdaaa0c05f010d54e631080470f7a11043e58763033a54e4a9e805f058209fc421884b108a1fdc40688970ff611cc04384630c9213d40cc8def1ff954f676d87371d7554e602394c9054209fc42287fb0c9254e435f8ffcaa7311040528deeaa5f1ef43e59043208e54e476195351fe61d8c39b819c9d97413c7c38ecb2a79412e7f990138886403a765d0130086413c7c384491d96415c82594cd858209fc4258897122d412e7c395469d9754bc220904b2a823b2c15082bf2992533475d554180863b5ca64953f8542549a825c13500be412ca9f90072a82333aaa2c7591c21550622081991bd554fe02181a1057a52b2809d04f2a7e5504809904b1e865344aa1504b88920b048258916a0273e1c79894d11f0e404aaa0cf872a8a5504aa3cec72a6a404e7fb84432025551676b95352a87401c2219026aa8354fc76582a1057e532475d94d11d513b2ea8b80470892185413487c5046e110413f8843109621143fb88970ff6118ca73872f0e161c343d385ef0d9217d436d829f108215cc02b801f00da11cc25e84a11d9554fe7c3953da05e410c80795391d8654d4a9dc4431fe554e63108441058200e402f827f1096211440687fb010e192c0cc872f1bde0fe47f955378bde1c3aa96c5f50e11413e1b195252a5a3d7c8278fd0aa5b0d8ca92952d1ea654dc7bd836f1eb554dea9683632a4a3d4ca9b8f5729a23c541b68f5aaa6f0d947ad552d86c654b4a97836b06e20d9c8158fef29a23ca2a9ac2cb299154bea928fe72a5e0a8416094c91d6d54bea979533808e54c6a27827caa5f0be4a798faf06023f32a96c04706c65494375837307120dfc7e48fe71e425384150944f04fa223c17c94f31f5d538622094e0aa5709eca158646aa5321143fd94e6aa4f513c13f4f8f887e110414b829900423e3aa92c43f0882548e1ad83590bde5486010829ea9a710fc220904729a63f42a8fc0bf05ed54762f6861b266a135423940ad815a036aa8dc7fb0c9154667c38441052e0a64a648057003e17b47638ecb0976135447755179f0e110430d8621053e01b476354f79096225c23152ff8bda0a7a827c36b201d412e01c862100be2264449880f109a1fec042827d066619227ecc43f1f731a3406582f69df7230c475404d8c2e0132767c03906e62352752d42b0c9101362498efb009a125476b8ecf0f9e1ef4232805110623a9436386bf023a2d627d5c67b09613e8e00a84649f372fd41e78e249df701f40268cbd1f0e10fc3e782410882119400a8017003200cc029805109260a5c14f84ef10620a842f685ef09760bdc1b08f9b1df53e7e26b8b509f371f3c3de86c702323e5e585832516b13e3e2f78360809b013465e4f398c0e50b446a4effa632021a3ffc5af0206089a069c3d11551013677f8f87087e1f3c120844108ca005400b80190066014c0268051052e0a7c15085ed0bde186c32d82f701a613bc25d40d3887e11041b08efb0ffe11340578f391d9e034c8274f8b8daa2102069cf6b00be10fc220836104d2034c3fb87f508ea04dc09a852926d23f7a069c8071086021406994b504fa0dc43038fe69dff3e1c21f87cf048211042778465002a005c00c803300a601340288297053e0a842f685ef0cb60bdc25d83611df613143ffcf3520963ee47658f671fb2112c1368303015a017c1b881350ffe52d277dcf0d1dbe3bec7768eff1d4a3b8c775844b04de0dc409a805f016e23543ffc7ff10953e1e2208f838c7601e414f4f7f80860df40d092fe9e9717b478cc01f053d3ac63419330997b3ac478c8cbd1f1e014c2328cbd0c2e3e3a773c01f01d932f67738fa3197a13347cd4cbd9e96011c3068cbd06c6118c44c884d1efe0a02773cf4b197a0d8c7bf95171f1e183402382811096225c2318f7f1e9632f41b195171f1e18340238281108622dc7cd8eb11e32133c2608ee71f2e1a0c99885530ace3e2c7cf84431f0e0e4c1c68fab1f0653dc09d8514aa2f3ac478c939f80a64e7a0fdd45103f5544e425881701b95416a278280aa03159c99854f9816e19ec2594fa78f4e18543834eb1aa02544c42488f7197a0d8c7a580431096208c0ae8fa729f23ac47d554f9997a0d8ca7b86f708723e2a758d5051f4618543d395171d623e9c7a580432a26212c44b94d929f1545e7a580432a0232f41b195131096208c0ad815d108604c40d08f87071e1d647c58f830e0e109ca8ac6c906853e9e7a5860d0c0e3e3c2498fa6aa273dfc7a58043197a0d8c140860d0c0e3e3c7d384972a2d54167a5804304d232f41b195131f56182ca82951511f954167a59501008632f41b19504aa27) (ReplayFast.packedGroup 6 0x10fc220906906c60d641ad80270bea0bdc78e846111322134447505b9bda416c834c04700120aa4a2788d4a0b737b402380090c4653fc21f844106c60e241ac835b0266009c36485f50dba0bdc7888fc520fe223c224800904d6210c45b88410a2a19ec2a98eb120d137b619e843f088237b41b18e3929a60e247964ded9dee00241548ded04f60be4a75905a9bdb21143fd80090c460aa46f68648a5ff0c4c7da52f1887e1a14a8f5065864e192282bc5550965413e2f7829ea05f18847ea5013810a4d943244fd58d7e19227e4c6210c913ec697884b09e970c1c8154f0d8882402c42b8fc8997b10fc3ad404da9ee09fa004ccbd088201340049363059e10247868f4b008e00ec7564f4b9faa3d2c1b1837706ce54947e64f4b8c1a1104a9f93629e631d543834f0da0261022763c1371d8d3b5e1be95269d8f10fc22094ff06c21b7483f4eb5826a04dc7a994ff1edd2f8601d8461267e02123adc3110d0a0bda204c44126c60b347f9844126c60b341678ebb1eae011c1508631053e015c306840904fa1d6c425440985f20bec2048fb08eb72034042811f1ff9191e0cc8cce8c4f0b2401d88991126203c3fd808707a64d62312c4431e5111c6578844586463412205c5ed0d45102621f844105e23d2c1774009809a0024172c2e50c0e18147af42e5a08618347bb4009809a32f47c3904f17c2002413486472086415c02395432a6a3b5c02f8eb504fe210c425880d010e02143ad82f90fee216465e8f8720ae54d476b805f022a0464786830f1f82409c1288ea30646111443190650d064cd426a847308e21754312862703020b94205840926253afe43888108eb753cc7e082fb1d6e0fc422083231a2e341c3ef875a9d6f0c8c6434eb585723b5a3b7c7cf0f7a1b1a323ccbd009a00245f0904f0f7a1f2c3b7872f1d6a1d8c30a87031d6e3cc475b8441008e09fca9488450ff6191c03e8ebf0c360b7414c46479f0e1104a8b8ec70c8e01b435e829f1f1f17b434e4eb785420afc16094c91d753ad665e804d1d6a1cbc220953507e20a6430d8eb71d7e0b043ac8eda9d7f011ca174eb7997a11041f882990bc654d402690471d861c0c1608f309d6b1cbc3de84410f961bac3b1953507e20a647c7861b1d6a3b0c7e882c1285a3b3a75ac0471d6a50ba3b7ccbd009a1dbc5f086eb08823adc0369535053e17bc8174eb79f0e126a75ac047089209a421f844105420b0414b829929923e3ca8b801f0bda3adc17b86cf1d6a3afc42187f7108219eca8c4ebf887e0bdc75a88e11d7d40be1cf867d072d3cc665e8f87009a40bc310826908823cc4421884b108a216440687fb0c921af434e86a10bda1a0c34282f9053e40cc7da805700da218c7618039064e0212798c44104fe09ec01c82f91d861a8c03692fe8edf32f4026800917c2413c798876f11e6213413f827b008e0be4a79905b9f6a0c048074f3188820a8415f82c129923e3c75d8edb1d863adc1c983fd2a723aa23b7ccbd009a3e1c3b7902f0c423cc43244f6b8c2a1c1c2fa869c9e6301346f6c6bf206d1dbe65e804d0012413caa3467d887e1104256c14106c10b860c0947d01734bec0d3400997c23d7c82780b91eee00247c38f630c4237b478a80450ede2264412880f0cfa0b8415086491ee63c5421f84411e620a7c2f78f5b03e612b40ae4f3185423dcc78a822f046e015c0368ead010a3d6c10a81f3064e311233ecbe11ebe413c05c8f7700123e1c7b18621088219f47bd86150f4e1c1c2f785f505321a741508e298d7a192233ecbe11ebe413c05c8f7700123e1c7b18e291ed63d5a170c44105320b842f781990cf937b65f08f5f209e02e47bb80091f0e3d8c7988f7320b63d5c6f68f7b0e6e539c15082c929923ab282dcf871ed754d424d4f319f0e3d8c7988f6b1ef6118444a88f71c523d5c1c68f531eb61b3c3c786f69c53110439b94e7079a38a2798c03b1d5a54d47fb40099f0e3d8c7bb88ed11e21fdc44b8f311ee6118422d80410012131c77184d51ece3e2e34193349ed70e4c7fb4f319eee23c444b876f1e2a23b47988f7b1bdb18546f64f318fee3e1c7b1862108921f1411b8441122e118422d8ead00020104004806d2a6a11d4771829f1eae14a42f7951d0e6e4db47b38577093e3a0a765c1b9041e05c26f6c44107261e9c38385ef05320a7c03682dc8edf0114230467d887e110466784ad826604d41b08f5285c3110448583fd1ead02e67c38f631eee110405c953507e23ab414b82991f1e007c01085ed0bde3d4c21f82f71e9e09bc02f86210892033c44887f708e611d426a852909764da47b38f6f0cf63e2a067c449122d02e63978f871ec63ddc3e787bd08821f2c7ab87630c2a1c0c37e80b91d5a01b414f85ed0d8e1a7205cc621089200ec02f82c926ce539c0d088ed11e23c543fb8131101a225c1c8847308ea02142318f531eb603ec294826f26da3dbc36a813b10820d0c3fa86ad05c212b43b78405019e02e433e4be1a09e3b2c7af8f3120b6153c765904f1ebe3cc482d87591d96413c7bb87cf0f7a11047ab8f6b0d8e1afc5f083cf1bd941cea6b8cb2a0b7110482d8def07f23d5a82dd04f1ebe54947a9819927523c54a688ff79eae3f562218f5a9e633ddca928f5308823dec798819d0e6e3d5c1fc819903764ea478a4f31aa4a3d4c7bd86cf04de)))) (q (q (ReplayFast.packedGroup 6 0x100c0f985d08163011c306886b06c60e541ce80fd1096208c058887f1e42002421f87590c2a24243d387070db63f7c09b831302ba313e6d2842d1b9d24267908009045e08dc7f1821503e60c4c622487fa5e23eba058c6eb01610e9e007834283d71a0c35140fd9e1a0022058c3630c1a011c00480b11e1a04d41b184491086212c411815d03d6079c0f9842702620f141b1800904d610fc2208e231b4a0d0c1d283a7050e0a1421c86d50da61fd46698e3701fa0fc471a87df0e7624944898e311106089c2b18ea10b2638ba058c009087e4bc40588f1c90d710fc4358f2106d637c42018ed690d71834023843f070637c42129504903f1854387467d911a2452323c4030c8d0d6e059835b1dc5191e1898d7886b70d6c7a94625868621ac41f45d3887a0d0c098887e8ba30c4c61f4553855a3ab21adcf5b001210fc9788f4f0163100c1898da480c3241c37b401384d602c4030801285cf04c41a042e5887e11046f48427189d02ce05982e51ef63b2c7fb42e5816653fc7b786cd05ca3b8c1ad83631ebe0b9c33e8f15087e11041b081330ba21bdc02285d31d62154c28a88bd104a057421c8f5a8ba73dbc36685d10dee01143e282370aee174c44a84608ba71e1c02288211176057428a81e50b0a168c7b945d1808a241a173d4ff1ede1b341b185f525f23d3c2e885d30dee240445b85150aa64cc47b380b70cf60b9c17e8f5a8ba717d497c8f4f001210fc1898f5b085236922e8ceb51e2a0e347fb42e790b24be47a7800906260b9a1adc43f08820d6471c835b004e1b7421f85f505ee3d3c7bd8f1500123d6c1c383131afd129e0d08cce85cb02cc17286091ebd0b9605994ff087e11047af8f7b0dba0d841ad839102663dbc78a80450c0a18042e885d3001209ac21f84410dba0d6c1b18f5b1eee3b8c9788f4f05ca207c45b85150aa63ac47b380b70fea01740338ead09223d8a172c15d03e63cc47b940b3867a002405982e50c1a182c77b94d3208e0d8c1c7839125e23fcc8078f2d1f6a0a940218ea3060252d4425882302b6068424c8ec2816700246f689091d3a011c74d84a71dbe02cc7888ecb0c8e3bc2059ce9d121237b474d84a71dbe53fc78281371d32011c1c486cd1f6609fc7de80b2894f002425386251d3e0a8c1c495469d3f011c00490871d96401c323c64726b1189600486250e5e3a7c75f82a32a8d3afe1c186471d9640aa74fc047087e11041c48fb304fe212c424882311ee1bd4364836102664c443654625808e18947d9903b1d3d3aa600f80ee9d3f3ecc02386472a4d1b2e00c802701d9191e21f844106c60df41ad86dd2015189602384411d961894751864707fa0fdc0cc836302b620844248f4b0501191e7518ecb008e002415082d11db6017432386cb04fa0be417d94eb1f891b2e224800904d610fc220884310961fd441180a902b6055c1b181e506b200640764647808e11040cc905b07f118961e2804729fe0cf4004843f08820e2431285d70d921b3436583611d3e04cc80f864705420b4413f8ed11086212c02e886710460a3c146815b02ba05fc1d48319033e079c75f46478882191c1fe4625878a011ca7f8009088218941fe819905460e2413f90031096212480f882311ee057c21c86f68c4b0e24023953e894f011c22494ff001209ac21f84411e863cf43128f251d963d1c3668ec706c20d6c09983630ec23fbc15082d104fe3aa4421884b00ba22dc3fa88970a2a118c2a984a71d623cd27f7c047001211041fe819903863aa402e82a729593b1e2fa92f91e3a011c00482a305f654c274dc9091d363b1c3124ed7a5e23c72763ce9b1d3a002402382a51dad3a8e0998ec69d373a744848ded1f66044402390651d363a8c7f7903b8712549a801c38904fe210c45b813701661b342d685129fdf3b2c088800920763b6a751c00920763aea74dd065008e53fc21f84411d46401c74d9001026e02cc80586110dba0d6c1b1827f1fde212c411815d03e6400c798c7a71e613a8e02394ff1d964d9c751907b210e02ce1c480b304fd41967a18f2520ca3aa49b3c2d10882070c97ec76107f941960888009207701745f04fb385460022765c43f08821b741c7835a9d3b24246f694ff067a002474e903b1e5a010c7d98ecb20ca3c34059c6cd026e113c004826b1086212c42488b7104623dc2898515260e056c37a86f70e2a06043b48585039a09243e9873f25fa244c02e8883044e1fd40598564a0cb1b34021813700120a9413f8fbd9096212441188f702b60f8c37a4fb386c60e24a694ecb867a534c823838f209524266f6843f088238e41c6904b088210fc71c83630012011c7658909109a3c36151827e9d97011c220843f1c720e341b180091d964d647784ecb888210fc71c838d06c619f42fa86c902820cf4027906525f23c3437b93671f661e3c7658fbca6cf4d9c24c9026a6cf011ca2788e09e1b011c0048f0d26b30a94a9352f9887e547a832c441087e38e41c68363008e549c00482a5054e3aea82dc3632a4d37b6004843f08820aa43118ded008e416c42b867d028238e436485f50bce0d8c1c688d51086212c424884510ce203447b87fb26b24be49b3805d010a419414652f9809e002431187c50f7a192435e81b902e2083c97c53679db654f437a53599e223bc4834c7370de9416e6f6905b008e) (ReplayFast.packedGroup 6 0x3d0a009c1e921121824231889511ee22440988899102a16d42d385b320fa115c9a08fe900263d4c7a240138d9e2094304844906ea233409a86f70dea09240e68f1506860d042c28563085a05fc46488cf10e221f441c94850026508a0f4d0890c12118c44a88f7113220944488131089220542da85b30b1e41f422b93411fd209bc3678f7b21063d4c7a28375119a04d437a824903d20d04738858b0ded39c62d885b50b4e16cc2db8e8f1ce20614a4e81011f7b23044084f7ba112225447b8899104a18247bd87870b6a16cc22b93411fd216c47a9859f1e8a07944664f7ba11216d42d9845726823fa43678815033216c47de86f08b1f42243048463112a23dc44888b7102a066436685110a2a04dc2c78f7b20521bc497cc72f26f13dee40a81990f761f241e28f7aa05320542d885b31cfe060412a87d72772170a2c7c81521121824231889511ee1b3444888b70a2a04dc7a2813311a606642c7804b25f20d8c0b781e5205216422c7c60908c61b3444a88f70b1e4be681486f68b1f18242318891116e1b3428a8137102a144444a92f90b1e40a63c790288b1f234c47b860908b2163ca5486f0a85f01bc9a4542d89ae39029e9c2bd1ef14f163fe88948817178c20548158b6a16cc40a907d08ae4d047a9852126e63d9c7f48f45003204cc2f3908906ea11948228609199d4e9e1ba85b10b6651a42cd859d208a1e1c0f286090dee4e9c4664815902a3c3c2d885b327a6422436693c5210651a42cd859d208a1e1c0f2820f205218247a28387008a30240af53d397e2420c9e2cf3520ce155479a9067048616c411885b30b6e39fc732907509ae13ec82c93d116d9205679a90670b6620545f8908309963d9c768907ca6cf0e8c7f453118236135c5b041f1819a08c411c85b302a207c4109855518ed2fc63d39086902b2fc4844881521064bbc98892f926cd4c469cf90451e6a419c7bc860b007e4c449acc4c908c54c4601f860b113221341848280a5f30dec81452ef819a20862d88231047216cc7b14815a1123cd483380af09964d6497c93111e8a07c406e881510424bba9b3c1bb20114d6601e8f4526233cd47a9907d20ce3b5e3e18ed6a5f30c247bc52ef807a07c40af92db870e40a2849c463282237b2746ce8d064a373a843c5b10b66166a83dc5b30b6e4196065868d097d416e08d8acca0af046c26b8aaea07f16cc2db84b9096e005c2f28464820303fc08087f4a077243c39f4bf19e6a419c2d985b717fa2fc424f8bf8a00723e43c94ff7a672419a7f7c5b50b663d3a029c05302e93f8e26984629f5f05040ba4c0b8f861eec7d787a898134e9c37b4c05852617fa5c9cb93181630142c58c08981715fc2c28c0a9f5f16c42da87030aa13dbe1bb90289e9708c411c8214902712dc833480b9026202a7a1cf3520cd21e63b8887925b523fe47f86c09e53050c2934f079e1e181477a8f4b1ede3d0c770804508c2224c3fd8f290e5e01142308899101e20949bc81991e0e3c4c1c38cbb199e029400680871d4d3c1e30a870b0e1a1e9c36d86dd1e163c1c77781f3026e0db40ae4f439e1e3d2c30285b10b6a3ebc23088991126203c3fd8f431e523ef639785509ea716d42d98f529edf3dbc7d7c0471dc93dee3b193789edf0d8c7878f4b0c0a11847b788989eef04d46678f7383324de27b7cee5109a09fa7b3c6db26e53d8e108859c9ea7050c2904f4f88ae4d027a5c2bb1dc93d1e44987fb1132203c310805f0c920ccc0424f3d9e7a3bf27a1c5b50b6e06640dc8ea72a82021c77e805d1e7b4e6c7744f358b6616dc798c683096d3ca630285b50b6e539c77e939b25de3ba2792c7d70f353c8663e857d18ed3c763c181e1083d3c56369876b06853c462c3873b270e170a5ccc27105a92e4e5c98b9917293c361f483c0946b28d43244f0984524f4a782c06705193bb605784cb20ad3b1e1868ec69dd7144c00684749dc70eb420e4ed78a1615e476b4edf8c160e14186951305013b6e3bb856e9daf15bc2aa84cb1c993b462aa8e4c9d971a1434f4ec7870607bc98082809d7f1a0c25d4eb58d1a12f2751d42b04f93a860cc8550838307040d982449d3f166c0eb85a49d3b075c2bb4e9b870a1bda74cc62100be11ca71ac3ad053938c631193c49c5f0eb41ae4e238e56520a6f6c047050137ae01f8039212537a617581dd083110f609d836b068610f41404cd3872250f2429c28d067621844294909809e05dc440c02701e521fe151827c90d70e4ca6846478cfa1cea2e8c60b0d9e09fc1a0843d8262210a143c803110903f609d86d50a2902c61ad80b3016203f4807426b8626218a0aac7ff11d503f679480470c1a3f341b8944f01f902c61ad80b3045e08dc0588ef71dda3b7c10880470c1a0dac09a85d10502210c42588490262208c4408155072a0e7413583430d921d6430a8fa70e0e3c243c381f3087909ae09a842702b9055609a800905ca0e8c778864702aa109c224800904d610fc6bc82870fea02a465e4155826a11040aa88cd033237ac7884647887e34742138c248ba30be418094f31dd502c61ad80b3016217440598fd106d6002421f92f10c8e3ed22e8cf2d1fa20e541ce85d106d64bc430a8fb50602100c09a8009087e0a8c18994b51946210c1f881312a2a1c1a2e8cf2d001210fc117823725e21e9c7da903f042a)) (q (ReplayFast.packedGroup 6 0x169c0c1876d0ab2123c826838b0d5a0f6c287852b0a5a0404322857d0de21cd447582270b7a417a322c5b11c9d0f6e2ee85d51dd50b8626980410afe0b821c5c48f209a06e403e85b10b4e16dc23784730a5a018c82f8e4317de16f469581a48307134c020860508c6225447b88991032224445b85b30b6e03f428a8fdb001e04cc72081b9009616c42d981830e6e3fec1c6905f02de395c0f282e189f603620c1c6f10f1e405a03fc46b0b1e00442698041002618142318891116e226c2ee85d5015e155425785110a2a003403f8f7d03063b74247905d09ae41da0c1c8930ff62264426880f09a6010430282c10c8a235432488b3010e1f6c1ee82e080ff17742c7846b0022134c02080130c0a118c44888b70aaa145428881830266003444d80af095e224c3fd889511ee226440c85d500fe0e2c1ed86f10f1e3b04322c6050582192a1edc60508c62264407873707b606640dd8ebd0582021a1edc7370b6216cc72b94a917e50e2e05785b10b6601f402581b907161cc439b8e5717e651e40d484d7104e22fc299438b8dea0d8c0b781e50612037203fc58f08d6004426980410026181423188910aaa226c05784af00fe123c7b284d71ed901fe2c7846b002217742698041002618142318891116e155428885150306226c05784af0b76224c3fd889511ee226440c85d50f7616c43e485b30cf24eac37886450c961e3c3c6880100fe1d8c1e28bfd1cfe0e2c12a950b10d901fe2d885b31d22301c2c584f907b6506403f80d89003153c741467980261cd439885dd0cf100467a98013206a412481e84cb0c061b342aa883b1192233c00888bd1ec100462aa844d1dda229c40088bb107a004428a48cf8b6a16dc31186211f224e6c81848c9a06a16cc2db848f206250b481c48bd80261cc439a803f0d9a180c76282c10cf222f4426830904f919e633a85a70cf223ac46185550a2214540c1853308ce126a459c1ed022e02d406c483ba0923d4c81e86cd0026180c2d38f6104d222cc2ea883b12061fec15d864a916715543668603089a3bb4453880111ee22ec41e86f10a22145430e861f0c421e243c6818311d120ee378878f202120562ae855b2625204e2da85b71f5a4e6c82e480b8b6a16cc794446b8b1e11ac01f8f7488d742147a990790d9a004c3019063015e202c9cf9041099216d42d985b71c96393471f84630a1e12a42358890901709a47ba47af8b6a16dc31186210cef3e949cd90548b1f19dc9dd880b0f5e163c820446b9136113423584b08b1f132402080130c0a3d9c83c80af089a16d42d985b71c96393471f8a5908c6143428784a9112211ae3fa884100ae11ac2c747af9016132c06687ae90170334831903509a61ebe2d88231047216cc7268e4f0afe085c63646779e6e3d047b38ed71e7d16ee2aa80fc8b1f186c9a4905487231b740a0839106bd157e1d6885689b318346f644ab8b6616dc99c44a38b6616dc720446d84aa20e423644698b6216cc3d385a0816b202c04240abaa1e16c411882390b664eec7b140138156411400980b527763d1205ac0ab208a004c40a81990b6216d4a6f85511db21d640d09008815702d42c780aa816b18347bc40ab80263d9c83e8815033216c42da8461113221342a88759201202ac099813702763d147f4839102ea012c76c8f7927a63dbc13f40ab88c2224425588c920b2004c2da88b71ece41f422785b30b6e11a47328a771cf21454080846b0da21fd405a80ab00263d9c83e85b30b6a39e42958815030216dc73282550b4e20e4459846d26461ebc26f84a31c9911b626c85bb0f6502d640a85b30b6a39e40c082550b4e02ac41c88e3273102ae2d985b7015602d47fb8f0e88d3118444884ab119241640098f6720fa11b4234855f1e8511a640a84ab0b6216d40cc855108d2135c83a4469902a095445b87f700263d9c83e844f0b4e419c83d8fc304da040423485130bae1b2436a84751fd219dc3688065107519de00985b50af215f42bf8e7d18ea1c0ca21835f02823d2a234c44f0a1a11a2236c461112212ac464905900263d9c83e844f0b6616dc533907508da1fd405486770972419a33bc0131ece41f42aa8bf1210511b60098f6720fa16dc2da8e630a56143440a818114ce095422785a700c611b44208673102620e411388e3119e19dc2aa90830b861f5c3d38e6c8cef1db42d390670aca41ec2dd8fc30cee23aa409c5b30b6e157c40948cd80ce18a423948c9802616c42da8815033215443ac9009047e1f242db939b091e3ea41e08ed920ea0ac40d0805d17c23d1427d885726ce389a255c0130b6216d440a81990aa21d648048f6720fa113c2d985b71cfe39ec7338a7b0a1e143423490592736123c7d48ed905620b6467844698b6616dc23584690fea210405484ab0ce612fc83340138b6216d42d99089002623248228f350c12419c26384c921063c3c2ce859b03ca083c3c38f45008a4b6c466907d08ae4d049b98fe90d924e9a466c6cd18124c1a464d075002651a478784c51e85004e009904528d2004c822849500264114464903f20cd23264648013208a41d426b848720b1232676c8f0f048608c42db90750252046c5a840138026163e0238f788ac7066497c41e9a70e1cfa009c81503324be484480130d9a07a43048463112a23dc37885630f0e421c84145638aaa) (q (ReplayFast.packedGroup 6 0x8e420f86798d0a0c3c33ac0bf05e519163ac80fc8aaf14bc2ad850f001e155c02783630c8a1d642a781750282189e313836706ee3f3a322c50f0c2a08fc2da87c90b6e334c9bc80fd077e06e424d939b05b24b8c313cff106d63f2a2c7c80f1141156e28780130ab6163c39786072776233c15d864b11e6213413d85df860e40422c7c55b0e5e003c00985b31e0e3ac415d858e8b7b131c768458f808e181c13f884b108a225c3fd84630c9603645f884c70f5d156e00986070a5a551c2ad455da0c61304838455b8ab614b428780132776181c7a9823f0f92233c81e8f9101fa0f047fa88571fa61b5409d83a306822194434885110920a3c000827e8ab716dc2da939b0a1e4eec9bc81b90935155e7838ef88a5f4eec287452d8576004a287c00f00263b8478b850f0c0e51a479780470a5a224c3fd8899109a18542ab888f1e3d14b62d98eb11e6e118c2638bf11e81143e7a4850f0b66003c7708eb11e6e11340098f170c0e09a403f8f3b0a5a3cbc30b852f0bc21fec2acc60705763f522abc60700fe1a1418782bb1c521a7a297c5b3001e3b847588f370f9a1eec339867b1e3e0c3c363869e8a5b16cc7588f370c0e011c26084631132213415d827f070a3caa288c5b30b6e030425f450f8b6a16cc36686cf1e7e3d3c79144e3841e16c42d9859c89bb090c118812e89b7003c2518ee0894b06e49bc44a39e0e4e7c77c4449834e0e2e9ca8446806b017448f400f9e6a003c01a8449273e00fc009860708d6212c44b84a308c20e2a251c01308d6212447b884b112e4e7c01f86071ea616c42d98bf10b3a166c0f287870d32128c9ac906120d6405c3668e9a894711ac4218309007e181c13485b30b6e40d481e88cf2092404422680af0d9a210476f84a509423552236c14102dd11ae01f860706120aec13e4449806a112402084a2871703341218231207204b435f838a889311b401a939f08d63d8422484cf0992417a224c0130c063da4057846308923db2259c4d71199128e9cf8f6088d7003c01a846d08d62fc4835446d86163d72235c46d099211aa236d39f17e24122235c0af002618145f8907708c6112608e8b2a87b70334121823120be04b41c5c11d16e10b863c3859e8307188c02e82b5051904e63039316822f19ec42041138c461884041cf4d27363d9201ad2ef001d0046108859e801f004c2c7800f1e823cdc0088f491e823cbc06682310472084c01a8f41099616cc726403580fe180c0208fe3112a23dc44887f7089a16d42d385b30aaa156c79f845726823c8c13786cf006a1cc439a88410cea12a447588c3010614bc298806508e5020e2d885b50b6e39bc2bf8c7280ff16d42db86230c423c6c9cd8f32806b1b3c378878f1e55004600980111e7e155479d80cd048608c42d985b7090e12547998eab02524c42008c451015e11342da85b326823c8c9b9852104de17bc2f38133004253649a48eab1e663cec01a84d700be1fe444e8e98801f163c0668243046216dc235800f1ea600442438495025201fc83690531da6135c08d8b5e80ff163c235800f1dae0046009906b0022020c03f87371ff603f60dd937881073d4c83080cd04861eec2d885b50462169c3e485b30b6e1d8c0dd905f090e12548268ecd0252046c5af8ab116de2db45b584db03021db42ac852b08d901fe06682430b6216d411885b70aa23a1c82f81b9025239aa008cf5320c241ac36680130c06113c06c905f09a2296441e889f101a185c82f80cd048616c42da82310b4e16cca6c84871d9a04a4826803502362dac02f8e990a5a14ac26d808316de2db42ac855708d9003e235858f00263d4c00884490c0a0104269800f00fe418483586cd08c6224406c884104d23da206cc5b50b6e188c3108f992736413203fc4d30082004c30284491ea616d42d385b7015e044c84080d9122e01fc448889911261fdc433889b101e20643fd84b30962045c2ad82c701fa414c9cd8fa10c460174718828d2956192c32487170d5605fc39a881481fb188402f84dd01fa11d2089c4d300823bb4451846281b3004c3028f531da6123c23190531122226c08984b0801f11ac2c7801109a6010400986051ea616c42d385b30b6e17740079061210202bc2318891112a23dc06c8ed30372123c829813900c6019483684d71c82390c5f7855d0afa16f440192dd104e06aa09ccf53091e414c3fb906111de044e26b906c81b33d4c08c80d881fb192c04387310e6a3beca4e40d989a6010430284631132206406c81f5204101fe302805902262f841608f70801f17742ea846b0b1e00442698041002618142da85a70b6e118c44888b700fe41ac0c18ecd05c203f42888515001e003409c84a307163e640f6d39b0935045e269804103da045c06c438b9122219c2698041056a38c414688b30c4e040ca1c42e189a60104302846311261fec44888670fee17542da85a70b6e1db42ac82e11d3241349cd8f9900ba0ad4718828d2956192c5f086490e2e1aac0bf87350226045c98942e189a6169c32286ad0ab21db426980410c0a118c44a88f71132206444888b70fee17742be86f10e621cd447388eb11ae22c417084e3071614b41ed42e1844203fc17085c6871722c411385bd09bd060e2c7807f20d611ac00884d30082004c3028463112a23dc44888b70fee177c2ee85d50892) (ReplayFast.packedGroup 6 0x156c07f861b1f2a044c1b8837d00b2178406c407f81fe0d9c089400381fe188431180031026044c1c2805b84d6405202cc5b50b6e128a001c6210c460404322807f0eb2000c467803b0c3e173c2eb85b10b6a169c7b385510f5e066409b84611122226445b8825101e144c28a8157039a190404480870496016c02c8fbd0a650406310862301fe08fc2da87c90b6e18fc06c829d10260404287811306ce1cd49cd83c10bb3215c7c241018c42188c06c807d02a24dfc0d086210c460a7440982c90006233c01d85cf0bb2176c2d885b30b6e3d9c9bc87af0e5e04dc2308bff17f22ff4448889911260404412880f0ff6055c043864f039a15fc02d87e11249000e3108623090e000c3b6c0d90e6b03fc31081130c3b0ddc80a429d81fe0dfc08940038006121c07f83630c42188c14e88130eb2186438686dd1fae0db480a429d81fe18841c3901482b716c42da87590aa1000e31f800281ff1884311863f01fe233c24a855b02b6003ca34811682b71884311876d1026186c07f88cf090e3e5414e861f0c3a173c2eb85b50b4e16cc01b81130fea210c4258849026222dc41188f71076056c3d795210a41056e09b851302b6145437a86f703021cd43b488e88feb0b0413f476d8c4203fc4678623053a1d64243905126f20664a6f855b0ff21906160811281ff202402286210c460a7430f85cf0bae17642ed861b0b6a169c2db880110261d642308891113222dc412864127364d2424780570ab63ddc7c28fef071e1ebc09b85150a26333c0ae87f5039a0604299819f0eda03fc7de4641901201142e7829d0c42188c40088130eb2118444c884d1eee3f5c1c7819d0c8209fc089483b87420eb47eb81350681200640480451002044a40ac11f17c120062e785d7100120263108623053a173c2eb863f0a1e044c3228047102620069d584610c82504a3c7cf950bc30b2c0368e34894f083c2ce44a39fae4e6c7c2429d8c46188406c85cf053a3fbc251855b059217843c781a10f5e129c467848720a21fe624386230c42156c01b85cf0226543c13f8efd1096046c4068088894f04dc25347af8b6a16dc7d0939b20a51e3e2f0878d8c7e155a2f0c6230c420364251855b0592173c4098113007209fc42488f70bc117562d885b502a24dfc2a844a38c42128c03f85d50c4603642e78495119e513c2ea85cf02260afc13f476d8b6e38022f0c5cf0bae41a2251c1b9094517560228495119d0a7614e807f0baa010c08945d582260a7403f86230c4203642e7861b0b6a16dc15f827f109620342f0939b091e3acc0d085d48bc3188c31080d9057e173c13f88450ff6212c406829d0bc201fc11f87c9077e1db42ad81a126f21cbc327833901111db631186211f2a186c036829e8bc308fc3e483bf0c42188c30d937f091e3e540529374853b08fc3e483bf0c46188406c85cf0c3618fc08982bf094606640dc855b007209fc425880d0baa3e54043805705ba0a722ead34900ae021a2adc5b50b6e3b249cd8eb2894718fc0a881130ab618fc3dd85b10b6a1f24174c7630aa109ae2da85b727363e3206cc5b50b6e3fe49cd8f8880a716cc758800300a6155c3e1823905d2004c40986030b6a16dc06c939b1eca41347eb8fb704d21134367867b0bc21fec2ac905081b3004c40986031e9a3e647ca8f851f0209a422686cf0cf620fc42680d9091e3aca06cc2c11d9d000e02985570a1e003c00985b30c36176c2ec86230c42044c40981171d6203640018f951f0a4d2402b801f00de0a2c75980391d9e210c1358f81016e1fd409d8f531f4109ae3e182390d0a0c3c135400380261f0c2da82390b6e4e6c00182e98d0a0c3c05f826b883a0bd2001c6211fae0dcc2d98eb101b2175c2ea8fb7016e4054201830105d2000c42c884311c1045e2da85b71e79014e00780130b6a16dc02986230c423cf400980530c46155c31088130c3609ac287804f0cf2181c1c681410f8608e420f8e39075a3e547c08f8d26920c041c2805700de0a2c759827b0072212c4068087033205d2029c01304d6143c1c681410aae003c0298f13009e128c7d68175055216cc758906b1fde4204227860704d206640db8edd0072017404388071012219c4228e3104fa0e8417c871128be1b2408b8fc689470e343e18239075a19e420f8e3880a7014c287838d075a38e400787c30472107c33c84a280a7143c0dd8052851f219c403428b85520b047594053802609ac303850f071a05042ab87c30f7608e4029804f02de083c3d4828b05f20c3c07182bb083e247471c835f00ae0e842fa85e70d3a1af432488ed11e6219c426828f04f61cc61c28f8c8517143c0a080530aae0a2c39840538a1e003c78380531df11cc60a087c30f7608e4027816f041e107c3d4835f0de317d42f386a28517143c007945f094509ae2878fef0aae003c0098ee51efa3dc430186cd0516044ca2f826a822716d42db811284d716cc7588f691ea219ec13686031fde3dc4366844f107e21747a885b31d623da41c687c304723d7420f8e39075a3d3413682fd04d50a2e2d98eb11ed23fbc7b8844f071a1f0c11c830f083e3d4471c826d0cf60e841d68f4d0c460abc189883f100a0a2a2abc50f001e004c2d98f530aae3dc47728eb127762fc47b48f611eea1814263845b112222dc2dd8f550a1e0e440078ee50f86))))) (q (q (q (ReplayFast.packedGroup 6 0x186423280511d4e02ac81f8ed503e23b32080cf2118f1036601e80d9020218fc2878645022d040601e81010576543c7b041018202181c16080431ece044ca6f903d20223be409b8ec682273b4c09b8332820308c411c81510422090c7b08f5d1dca537c0f78eaf0252416c7b640d9857e0b247b094df1d5d00f631f860503e60a7406c8101057e3d74772800f007a07bc09b83792769040606c829d03e618fc2ab8605008a04dc2308899104a21341748f5d1dca0de41fd40d9853a18fc0cf86450a1e04dc3ac80d9054207cc089815b071e04020adc0450c0a118444c88250576056a199cec11d8e3a9a0adcee51eba056c1fd419f9eb20aec06cc1f30c0a067c02380d91de6118444c884d08d503660cf804703e61814089863f0eb2191428784611132213413f836306e20ccc2358eef01b23a9a199c19f008e181402984611132213400188930ff6192413e805f06662f820cfc1f31dca067c7ac43fb83de05720cfc0530006181431f800f007a118444987fb0c9619243ed8899101e224445b87f7053a04dc37585a700b63abc02f8e992a8211d45f086a90336067c295947d01f6243448a883911ce1584368851485eb22fc48642e986fa09fa0f9c1f3053b1e34022860508c2224c3fd8f6700063dc42ac906c83e718fc2ab81f3053a2fc47ba429d8b663ac4145c5bd1ed107ce14582bb008a014c302846111261fec44a88d3113221344128113000616cc325872f1d62185414e815b0dba1c243c387a703e609f41be83831e8e3fc406c8ec083e73da47ba81f30aaa131c2c8429d826e057413f81e508d207ca145c63f0aae0d8c3028045026e118444c8825109a05740f28469051609fc0f9428b857607ce7ba81f31eb9056e0ad8f5507063f3a0adc37106da3d7208bc2bb1eb1044e31f81170a1e003c7748f4d02b63d4c7d08607053a3eb414586cd033251a47c8811325f24eaa14ec63f022e143c7a6815b0c0e19147c482bf053a3e440899526853b18fc08b800f28d23ba2145c63f022e143c7a6815b0c0e09a4029844b00061eec3e48fad05161d8c7c482bf0e6e54a47c8849505b233d2145cf531f423eb436687c30b6a08e42d985b7078a06ec5fd937917fa2fe45ef872f071a0f9c37a8f8d1f0a10745f4890117da0eac4208771080621c425486ad11c9056e0ad87311f59056e11f87c90c8a3e241e083670bb1045e0298117053a3e44302811308c22264407815b1f5a0ba46678f4d06fa3e2402d8eb305165502174c15b1f5a014c14e8f910226181423088930ff606649bc872f0eb2539c7c482bf1e99056e14e8f9102261814230889511ee056c7d081170d9a0ba466785630de90ba61c38f8c853b056c7d0815100a616cc2db8f9d207e3e6426b8e650aaa3e94a34882082b70544029823f0b6a1f242d985b70c7e115c28593410786056c7c884951f3a3d9c9b9852100b217d401383c5097e3e6426b8e631c4e1c640c293b30a61056e2da85b308ae4d047c281170b6218140898f6726e63eb436483752756333c3978ea0822f16d42d98137026a3e847a78f848227011c7a640ff84d223f49a6886281b30b2c080408987120e0c816837106fa0d8ca6f8f911fea3f4c16583ad0eb2070c1fd408389ea33aa02dc5b10b6a1d640e1855080b31eec2d885b50f924dfc174405380a616d42db808280a703fc2ad87bb0f9218fc30382c100b21ebc02d88130112003c08b805301b21d8c16e873719e90226366803902260e2413f94e31092066447b92f90de9016e31f80890a1e191406c844300b5022607f855b0582044c7bf80d902b603fc2ad82c1022600e430394e30706016a02cc0591ece204a02cc5b50b66115c9a0805901fe156c01c800306e614849b980210bde4d24044426b828205da089c137026a044c3d786e700b1056e0cc815a82030eb41fb40ff891e41442478f6501fe0d8c24790150d7e000c30382bb060e3a9413d40ff891e405435f87bb0c7e1f343638f9501fe04042f680031eca181c13582bb060e045c288904d053a143c021838304dd0a7622682690b6a16cc2db8f530f5e0a747028e131c3209ec254850d29310a761b5837700b2157c06c426f800601fa135c1010bde18fc303800f0226055e0218ec6822716d42d98133026e149c3d740ff820217c44098113091e03fa089c5b50b661b3436787af2682016207fcf6504d23e5403688130c0604042f985f10bde17b4001863f04d603fc007850f0576045c025880b022614443d7904d089e210433d8fb7017e00c40a0815700b103fe7b288130712010c07f426b8c0622441358043092a1184818426b90863e5430181010bde18fc28782bb022609fc023826e82270dcc1bf805901b20eb43884101a85e3d94089805902020364a17861d285e09ac137c495206109ae08980590202036415f8607285e011c13f884b112e09ac08b93591e6a4132135c047285e16cc2db8c5b267241342609050822750bc7ca806d047e1f2419e8113077e0a7a0abc33d04de02fc83d904d089a1f0c11c9015083a0c1c13d8843108219cc18782f4822750bc7ca82cb27c503fe0018089a0a201fe30382bb0ab250ac13f40038c7e186c311862101fe000c2ad942f0112143c089815700b201fc1b980d90c8a204a0abc61b0c461884001855b285e1db4080d42f0f1d022631186210006) (ReplayFast.packedGroup 6 0x3ade19a832f1d6d3cce1a2930c9e5306541e14e638876398a30fc5b90a02187a792d3e31aaa126a790d4611e493a960508ea49e3f162c40e843b26893c6e63d81531c193c5661781531a453be6a0b814a8ee709542e388d90ee6054c5f788a3044604640fb47758eea170a2c7c05f29d2163c042492b8f261ec439d485590aa39ba470c21d1df2238248ec6a50241238648e892b01462382787c58b087229da786c3e5073d247648e821c9e0f0f444814f0587ca0b5248ec91d1df33be464d4efb8af215d248ec91d1df3028c4954eef868a4daa776c3451dd74dac11983c29dd305fc2dd4ee18af21ea276fc49b0a824e6a76cc42f17c13b3e2c48ece9daf1f94767d3c710153ace3ee8d3b84aa522a68ac7e10b8d344668d8431184d33ae2188be0977b10e469d492b843a39c42f285e30d762c0c08486170c1e185416e82d7078a3b3c5de8ec7093604bc23d847704be0a7c1f583e506623454675831d1bc631244958dd2977b0f14084812f04be34445de8d6d186a126c23d8477053e35ac1f583e51ae624ac6944d11878a3a0c24d847b08ee0a7c1f583e5119e34441928eb29a230c946118d0512563442767c1090f9e1f043dc83e904c63b3c9fc4ed1975e0c945de4ecf853e1a8400a801f00ea03cc28682070f513b1e198831d17a91b063f086c10b8d3ace1f48bae9d4b04249d74e9b88ee1aea74cc7d91c090e2e129815308620e2c0d44e9182920912747c985110d3a1e2188a769d070c946894e7d807204e402f931a9cf717942f186ba9cf306541e04e7199362474470481b90360482737c6291e0939ae126843926a123964638886906f532c13e421f839a20dc9ee421d995a23920ffc1ff043a08020d6c54b07f906a60d6821f03513996125858b103a398c46d88d9023220ac3b993e49cc7162c40e87750401392e050890a9c831f7c0bf8e049c730b1415591969c6321bc1d54e298fbe381264dc331193537ae6768deb19f9389e70c90c1055e42ba70cc2c7055a47da709c2c305564282702c253280d37f618e8db69bdb03040774cad866232b26f5c4f319c532b6194831d1959355603c829a9a8b428415790ac9a730144079484f8c46060c427864897f71f7c1298bfa9a572d945c084f316b134761298bf89a2b0c746ee4ceb863a361a64dc32f063a2c52643c7d30dde1cea63ac48f09d501ae036806b078531ce8778119215130263ee82550b8d301e2798bf297ff0f641e38d38913f05fca0c485590aa227c9904bfd8a9615241fc4bfba90a53042234bb387a22eca581c2650bca178c5814bf9888e40ec4444bf384a6299a5f7d3b90b8d2fb60d38be9844607da5f0c25b14cd2dae0a0835c965708ec0934b03825e042435d4a7b9116054c41a820094ef4e64996880a94cf1f949e6880a94b34d940424a558b861dc4992492b82a652a2494cd231ad21bbc6b3491f82fe12a248ec32506722bba48bc0a505b9240e38b873e92030e3410848fd8076021499f890491f7075420e48e9960610a457a48e591ca326c1908d1491cb0cdc1928c868d83237447d86c091c32bfc469c3231a2922fe45f88d18866108c6a248cf864a345a464c3ad2a420d72461c20f121122e638b886f117122fe69684291a390a3e01d805d03060a3c04248bd84be0842003c6230c9223b44788867112e001c23148bb946a118a45cc90d0e7522de20d841d018e0bca459c02106c1229e138892a887b1b5421e48a384aa51023c0c7c10f0122762fd89288ba30dcc2e8488f8afa5202436c4fb27092196302952890c7093ca4f455f8c56157a23ac24f08e90a76306829c8feb181c3fa485d80824d62428c103286921060e794088ff318343fc452f832214ba09cc039027120fe0c58f0c907b011c6f5483b8e4652f2412c42d294520761279424902709b4431480b8fca4b22404c109261d20062d992e88ff3011c23147af93c6277c27989ee8f1f08a411a812c8f1b188431192068edb1db452a842713591db62148439132d1cd618382fb24411cc627b80fb04ae4d4440e81208da30c7419089b08d5b006c00e938a8ce701449e04641a91e0adc16290ac8c3f336c27d8ce082ef4b7c0bb461d84be4b622f0c04b037205d22edc62b0c5a1f422ecc6dd071e1c322ddc7170751169e2ca94208b2317149c184e08ac7075c2b945618f8e1f04374938a8abf19fc30785fe8ab701cc122452f85220f02295c2c3291d149e12f810704891456311828c8a27144c1b883892489144e8c3837322bd14461c682148a1b16dc08482448953094c0d344a384e2114c31d80f488eb15fc2e1444f849a095c1298aa08897131c2aa85bb0b22234445c43fb8846109c62b43db8d8e0b5c359829e86671adc2ff42e98dba1c1a14ec047212507ce1318919012a16cc6fe41f184ca04b20cfc25d281a027c07280df030e07120adc24d284d045e3ee947c82270e241ba8f5481b30e3c1ae403d8c7e00f42ab40ab8dba1c22044c043260209fa01ec03d01563d840218053000640e4a268ec5011201fa055c113015600dc30c94df01b23d9c08b906d1eda04dc30394691e063b1c80e411780a6090c11890d50252045c26b903f0f9a1eec2d8863f1e02046c5b784f90d8e0f6a08bc0030b6216dc74c8e6716be1fdc08d850511da3b943038648822718fc29740ab8c7e14bc7b394df1da6)) (q (ReplayFast.packedGroup 6 0x95479e82a1258e144c35388d30d6a3e0407d84fb1e8a235c45584e10732419c42a439995460f8c3e392ef15463adc12a92c711a61ad47c084fb1e8a236c43887dd0a261f043b9832313a234147ca8d1927163dfc1a486ff02f60e640a88bee95472ebc5514445888a2bea0f3c7dd04aa16a47a28be117de235c0f3880295eb108c9968af4888b3adc12a83c51e7a0a8496385130d4e234c35a8f8101f613ec7a288d7115613842228855864609547a288db0fba27444e78d07271634ec8408854888b0f1479e83e5088a1dce75b877326824b1c46986b51f0213ec289932d17e60c8c9a2c4231a114cb635887c103aa51c420e827305e60d4c9964773a58e234c35a8772a6830c8c61147738fba10c43b941a380fa068a0a5c7dd02954cfe35887c1083a107c13a834d05e64cb6015938a8ee73d0c3b948f58fa6093c47a53238bee1aea990d3b70b854c5e1198420a6230c946835307809e05ba980c63309354bee0ea834508394be605182daa5df09c413a83bc9f7b4e1c39e48f58876162c3778fbd0b85231e46388f4a5d318ac33852dd8f9e1f34102816d294a091296dc0a305b94b661928c22a59300e498d8138a58f1af4960c51322bd483e1928d0ea40f0c94682515f8cfe1a7a199c6b906653b8677085c2a1a3171c84088daa1270d3420e507d832a41f471150898f9e1f3496f8170a10f0f5c2245083a5f612a2224c2530891420648785310dd651f24eac9d513a617fa83ec6e7078533ae1e38cea8893054c21884489c6338c44865075809e05c2835c349077941a63dc87c707e21bf43b1506787c653d2519c27508ae1b9c2ff414b9a76052c519890292f325dc4bc85fe93eb27cc4fa85fe93cb278c4f285fea077279c4f485fe9eff0d241df45318e3206143e087c7118221c42984f378a9e3272703c34927ed1eb61a9841c8e833c545dc45318a62381c285833d0dd11cf63a087ad0e79190638a873e8a5714ac3204d17863a40ea580cb010646345a75bcf7f15f9238600a829e8cc30fbc48b45138a26238435a866105423adc56d8f36a0c30fa416e505d821e091282dc42317c13d0e2dc8f42a0b3161c21993c726a1198628988e10d6a198456dc5e30cbe02842a28617275e126c08384848cc3238456d8513014a198416e80a507d219843dc861705ae0f6c03c849a9d9f096c2188ecea0a7028409550458dde33da7dec8db11b2243c47c873b0f624d727a1cf431ec5144e8228fbd0a26238434a831d17b141167de851311c21a545e04fbd8a263ea447086b50f72197c30b86951962028c16e8fe3078a0f947de8d69063a37146f08dbb1b1610bc6034cb1a08a0c741948cb0a08b34641908c9e915b210445688509a4b34844288d249fef1bbc5ef451391c2197c289831d11c23ea47fb86170a261ad47de903b865232a27fdc6ef1afd3fde28988e10d6a3fdc6578ffb20530c745e584f317913fee47085131fee2e743308caf1f52028c16e83c5086e2f827fbc5131f52238435a8ffb0cba185c80e8ff69fc704ac1ed8fe32043005400f825f01e540760518543202b07b416b4ff78cba1f1c3dc86150ec60f148048255063a1f5c7fb85870b86238c4468437088d3fee2898ffb063a3722804c31d065232aa7fdc5131f522384804831d0cc2185c3dc8db30b0e09543eb80a305ba0b5c24d80790b860f6c47183e5111a51d47fd819ca013189418e82550fae3fdc2c385c311c622347fdc43707c64d427fbc32919493fa6a3094ba9fc704bc08383da9fb7243c47c892a9faf1bbc7eb4caf863a2f4a5f9c3e317e52e76194831d17391896194831d195d144e7d488e10d6a189428986610c2e3ef60518ede8a2718942898549193a0c8468b476785760a8c85a46258a263ea447086b50bc6197c30b86250146126c16e82d700f24e6c14f854307ca356c5df8d6f033a353c2798f908c4b238430b865f0d6a178c7928d0b0c02324a144c767051218927cec7d328ea10cc689c6ef1d1d30ce1f183d91761230e21c8c328c033ef47ed45139f52238435a87b90cbe185c7e382a1014604ac24d8edf05ba0b5c03c939b07b614d41d083e5075a3f8c2898601176e2ed42798bba8c03358c7f187d31a92344c27984331a41144e2f286b5266a185430092c71f3a478c86892bd25824914a5f81390daa04ec2638843258a04c4461851306813f8e3778d229f8f324c686c3211a1d342e7e383211a1a342a7e3cfc7191d1e563e9858704aa1e543d88f109fb74784151920e9faf1f4c6894fc7993213cc6484fc3a7c64e92689c58704aa3c82686cd0d09e6344a7dec2bb055e464a7dbc2c7055a0ae48cb4fa99f5a3ea418e8b0e9f5b3ea457d4edf9dbe0b5a495c6ef12553ea619783231a1d3e8606884390e613e7630a861725553e6618e8aa49f231f941298f909f2b34141f18bf3085210e46848c2303aa107419e83451dd2341a7c8c5870b8a238c7c6c88d28e93e262cb93d49f0b0c8c6854f81864634325d7c323175d3dfe1918d129ef72d242798b429ef32c842798b269eef39d45ad4f6f95a213cc5654f6395f22bdc2798afc817302e439d4f518e2e530a7a7cdb909ee370a7a5cd7d09ee35ea7a3cf471b6a13dc6e04f4789f614046d84f458fba171a7a1c4fb0a02351a79fc76b0f293cf675b8adb1e6f0ca41908aee95b73adc56c831d15b5) (q (ReplayFast.packedGroup 6 0x3e624f0c0b9065e2c3c4eec31d0171276618e832f162d27567b78ac8939f1dac99285c683931bb40e449258afe073449248638b124efa3bac58b0eea218a496c4ff161524a611582290f821f1c3748393029d11161a688fa83d33d1438a81e8817302e42228fc71f5a1ad433580a3025651a480e48d380fa0692463cf8515ed22de1268431088d067e3d386a28173067c2a580b8833f067c6b3485582c6071241cc27105a5067e05c819f2581204628b86e88ee719b416e46d384b213ec2e344719e3a16720cfc5131ac63f1c7d686b30d6240ec4f489e70d6a1f0435387c708e2348c1f78e071a660f440cf86b30d6240ec35a8d53185e101c6a0842717c213cc6a4447184b6343c6a981030fba1b4c3518d4909e6171c46b88ab09be12747c484708da730bc3b981fa833f05a40cf41fb87b23a1a05ccbb91ace02e40fd92c11f5a144c35894b30b321a8a18ac49902550a1e2f785f50d7507ee1f181fb050e02e496086b50a261a9c7d694b30af2164c18a86d3185a26344c58c2b1862309c3ef938b0e2e1ebc2038c288f5f16bc4208771118d1b4ea59859304921acc35a86b11a1e354c81d8d331ac21f7c08185af02fe073440890810a82357a18ad2c103f63eb435886b30172099428987c720763f1c1f283148ba74d0455f4399864627420fdcc2f1e2a05cc619828701724b0435a86b103f60fe41cc94b30b2612dc8b484719aa6352424f8d60873307ec1fc8f1502e630cc238843122c507ee619828701724b0428981fb1f590a2611585cc83f7092478a94b30af2164c6b087df11a607340fd8446850f0f8c61785d30f82144c96086b10d660a2414386b30d6202e428987c71f5a09943698cb107320c567bf823b06291b4e35986b10f8e40ec21c8f7f02f608eca0a8e288ba730bc3e0851325821ac435982890ba60a1e35986b50d6240ec6b4840715ea09246878d531a6635049a881030b5e05fc0e582868ba70f947e344078d621f041a68af2851330cc0b98f150e1624a48bd916f117e0fe445b89d508660e620e4c71702fe1f4c124886f1006239ca4285bb03920a2205ccbb90172359a0f3c3d7033902e605c8d6282fb0f947bf40b995e202e40be92c10d661ad435883630fba095428983e303ce101c37586ff13b2279438b873b1226237c7a287af09e624b2203c3e303ca1f7412a85a90f0e1f043dc86a70f524e5c2bc8a770b86236c46b882b10e222ac5d7817f0e2e069c2dd88e70da604d420385d283cf079c28986b30d621f743e389cf10721bfc81d483995f61acc12f87c10f721f1c3d493970af2170c46b88c5107217ec1a4856110aa3f0c1f28f7f261a277242ac25f0f8e21541e189dd831a148241cc6b30d6a1ac49c589e513c2277442089ec8897334c1df417d81722bc40f38c33258205f435a87dd04aa144c688883917c23d1446d88d7121e22ac22586eb0db61cec4008717175d112e35a86b104be1ee49cb844b1cee510a41cc6b50f72342c33680a31fc51cf63e087b90f5105f60f38af1017230cc96086b50d62144c6888d070db61b7440084b702fa4cb422587a70e7a108c474473d9a7a350ca508d3e889709547a288d7115620e46828d251a3d05f6375825f03ca09543c3811117e6202c53b8d0b111215e415080a31056243c095812f0e7a51a411a821502a2069c0d4817d2592470c8d591c7089646fa683caf101724b0435a87dd04aa144c3e087b91a0e4cb49cb87a90af2170c46b88ab107234146908d1f09e6349241cd345084634f46a188391a7d341e0f380b92582144c68885fd0bf61ad412f87c10f8e2fcc685866d014604ac09780e528d2529424d83550aa214d437444058a2e200205ccaf10a2602e468c9067080a11125d7cd071a6234bc69a883989e62142202c6b50fba09542d487c10f72344437f8baf0f5215e42e1859d11b6238c4388eb71dc230a46138c23185a05fc2dd8103080a20e2770c4271a813ade1a690189a33144c22287dd04aa1f043dc87c71a221bfc1a487a90dd215e428585c30b3a236c28b88c1293a357a688c6b30d6240ea5d7c6b507c6354c6038d48888b4b1c6b240b995e2079c61984450fba09543e087b91e2a2ebc688817f0e2e069c05c882b0dd6236c77048d397de1acc35887c1116e27544698431131924b64f0938a91a71f3c3e087cd0f8e4e2c496827304ea234a222d2c71866144c22286b30d62079c3e08baf17de22dc81d4bef9a4610c42118c28975f3c5412a880b1112222c4158835034e06a4111807d025603340fb8c2e888b30d46948431088a29da580c70906d1273e4e792ef07ca1b4257fc3bf077a064414d48b786a622da57dc1d5267d2bd62148d4095e74cfc20d81dd05e52bc69638d6515df144c35886a2954708ec09749d993b2275c9c549f9847604b2474cd2109e6347a469d3170785215635986b10f8e06541e182751466388c22993d1271611fc247810506aa00c4072812a8ee716246a444458b1235321ccc9f713f217fa0f3d2c70a263cf475b8b01154611141cc8aff0d6a0f8c0f38af31ec6052a323c3e328ea1bbc323414b84aa3d149c3814a83cf1ad47a18aef0d6a2be408183e3127a24fc9c587b90f8e2f840f38abf15ea4cb457888e91efe0d2437f9397032a0634290856083cf0f8c5f0843103ce2bc40bd8f7e87332c0455184451d6e) (ReplayFast.packedGroup 6 0x6726cdcb871b361f747188b10a72705a49b74e31960e0f447188f069b370ce419182571b3637949c98c48a75705a41cf53a784a20ce419183e31bca31246db8dab087216349d2c15b28a227829cac7c10f8e2ebe1a28baf08394e4e21c93878e2e0f445fc4bc586463d1c5f94b3b832a1542583cb0716752cf61918bc481a72cf41f180d2967b2ae41e78b3ca70b19b49a645918fae16429c1d383086610e4561538395ae10c459653758646095c4f08b8f08722f6250ec32314394d9e565843916d1365638b8d9494370c8c50d536592c625949c5535da10229dc5c15359864625f29a6c3db26472e2499153498452168c2e64967864a259a594c3231b352c1e1928b06960b2ca4582534586725372594c32516512fb6124815317d92e2619c83231b952c562808505064636da496c92d16292c6658c832517112f3e38a8bce81ff0c4c07f5341878a0f9434c8b3d171605fc21c9351111620d43ff815b039a2d3499fceb716f94c8e5b88325161d2b0658a8ac1160a1f8c6f1c1530892088c68f4b779ba62c465bb8b109703378c5c04dd38646374a6f1c3391bc5374e19c8dd297034c8c5c04b77864a2dda966c32317a5377e1918dde97af0c8c5eb4de3864637725c3cb87259a0c8c6f14b87a59a2e1a55bcab706720c94552532d965222dc5694bd584b6171a55bcab706462f52992d325064634446c25325964e10c45685323864a2c4a98ec6cb1dce03b40cb8ae4a62f006c01480eca5933b9c6a152c78872101a767c7c71a7a0efc767938aa1ab09c43e3804f02de009c01780212716227457a4ee7802a3b9a840cb831716162c56a43db81460f6a81dc165042140a621c821ea03b1e34303952aa0331e2c4734c6b9e1e31aa7f4c06710a53f8e2c58fe89f5b0d146f4490183aa240420e4f998c2a1a727cac6ff06920e5a748c7cf0f9a05147484f858f9e1f346b08c6127253d461328f43821204b2716c2cb07f24bac1e14d19877e0b2c1e14c61818e3582615cbe3110929fe2f985f90d7527863ef84468d83114c68c43db93c203543e787c10f9a1f1c36086b50d2e4c2c0958097154630a407480e105ba0b5c1ed939b18550f6e13887c10f9e1f343e3930b28d2126c229847f0a6a0f6c018817325aa053a52dca5b18e210a46304a5b9e1e109c71646c18cfe349435d940104ca5004123810918521f04095867901aa107c0748aa30d4e1f1c7a884770a7e34642758eb128d2145c24d855f0c7e09c416983c50d82296c53f46c18d822a544d38a51084e299a360c6c11e853e069488f6fa48a0dac8f14f63a38a48c41b992909ea327842a84a5b9e8613fc52d4f43864a284a78ac7c10aee15d429187a7073a3b860a181709db30c946e44ecf805e0d7a581cc29154604ac3e7826516061504097850d21aa041c24d8ec78c66121272bce57075a0b5a743c3251bc1346622a8d191cef042427548fd898223f2731d0cf23be00d49064bf98fbe2fe203dc10700f51dd60e587749caf1f0420e8d609beb017c6e3c039263934763ef8d1c92530d3c4944d6980724c6c13c4d6780ea2bd26b1c52f2911358634482f69abf097c07481269aa7009c1af4b2b84562caa0c8c107032201ea6a1c2d705ba0f9457a4d3f864a373269ec52f113934d613a85ff06aa4ff2634c423086210cc6344aa384562a8a699c3ef05b934c621888b71a5f514410049e193c23a9433f86bb1a4b18ac31a82d6990332041928c469a4316342c28e569a3f093421888b728a207da0fccf0f03f216246ff4c599a3e31642138df49a3f10c42118c669a3317c49914d11886210cc6264d0b8f9e1f043e687b91a152bd63e787c10f9a1ee457a4d0f8d0e12ea685c2dd05ae0fa457a4caf8fbe1c5c3d74ae58f9e1f343b9c0bd0176091230fc61f15ca13cc57140d58ee63cf43b9821d195e0352683c58919b932be829826301421f043e787cd0f8e3a94359812f020e4c2ca348c31893615142424af5a6e20a7a3b9c0b906620c743b98dca90ab061c42a803093bb093c731477381aa152c06a8af513ba0fbc3b94c2f80f230ae232849a93bb1ad405c89dd18561dcc1e2832f160a2c3476c84f316152bd657a80d4837f06fc1224773814a1dca616cf51110930ae1978b1295eb027c4f0c9e10cda41824f0c6b313c12bbe10180f293c3027c9d78107053e19b416b40d58172035476380d501722e7457789e10f72028c3368af487b719b43dc847f05ba0f941ed4aef8172035461586b10d6a27845778caf205230b412f8e770e6930b605c86b520521f7418e8bc3171e2f241ec8ece95df1ad44f085130f9e1f043e687c72616028c5774c2b863a2f5a614c22928b12ee61a2936b175f08cc1df4afb87f20b2c711819514660f0a06ac0b9063a035257ac2dd07ca3f8a579c04f01e62bc601381708e6b1cd48e282fd23452bbe09590d51dbd2afe3e985870b85101e1f1858914ed035606a92c71b9503566e68aef13c203542038c450b323722203c0b901aa1ad42898db315e210bc2128407157e27fca218afb04e627ec9c549ff940227fc9c54407880e35fc57d8da4880f30ec2038c3e95e30f8c6038dbc8b331664a5940d581722bc43ef83e3049210d4223888b106a3724a5985790b2636cc6e380d527912bc61f180b9086a29dc2c48db2957f263c4c8938a93f308ac4fc49e5865e)))) (q (q (ReplayFast.packedGroup 6 0x24ac7bc8b1e925724ac5f68ad697273b9c1e285b90f82350c03e804901da02f457293fb083e05ec7888a771c0a2e4a788ca5b09e64d9a202c4050d5b4e1405286ad1a15345634c891d84b624724a9ca67298a108c5a744059a2a035420280e301d6052c35986b107b61f1c77c80930d321a5c4a98e2d128a24cc4aa8f9112e1254e498894312a63e444b74e2d87f238b401883550bfd31fe63f895e9df30fe406a80e302961ad435986b10b724e141ed82d725aa0ecc148810f0d2e358c72bc45308a2126a6b1c27101c603ac3e787cd00624b3c2ff81d1029e146e28d85509a2b035420280e301d60f140a586b30d62206c3ee938507b60f9412d85c711b6243ca0380930d2e2954496893113ba251a52ac94913ba24ca496c0310bfe0d3c0b281d1073a1bac36d873b28fa053c38b818f166d1ab69fc82d6880b16e41ed826704b60f1440d87dd0b8e238c44684050d5a01f402480ed15ca05eca3c8aa1116e2a9a48ed38314cd1ab620283db01aa4e140a583f90b72099c35a87c10f8e0b5c96a83b315ca03b402886990d2e126c356939b0a6a50ea3cac2df0635101612d881b0fba171c46b88ab0b720f6c13383c502961ad435880d50f82089403e804901da4cd405e8ae50d3205ec9fd9479155e2a945598851155908969c283db2591052e9c2840507b6052c4b480d5044a02940758b9901c6061c3e787cd276d10165c483db080a24b41928b70880b052c40d938507b608945b887dd080a244c46f825b1a29101612e87b907d22c1c38b83ef160a0f143e08c870e761bac0528b190f520b5c6928207276108961ed814b270a02947738d0a834b1f742e3947911ba089448e414b90364e141ed80d50f8e2adc4b48255080a2e643ca81a5268a0f7452a80eb01c62c540a58b290a5e4bac01883bf06a22b4e19c832314ce108c6d54a5587ba1f740668de2834b2e6455b825512d216e43e787cd0f8e0b7416a8a1700fa01246b180e3017a02ec58a82671e8a091446d817b076e20ac0d2815107291e569c2840517320f6c4b48ab7103603543e38a5501d6038c55f8b051c621e545698d3d25d60f041498d3b8cfe2fa634d85fe9697299c2118b11a5ae2d2a569d385142d2afe5cc87c71ac6285a52ac40507b62adc12a881b0fba16e49c280cd04ce29545828e3115a529563e38a170a5e2e644b48d430d9601f4024803115ca05ec3ee83e31a7651e250bc2dd05aa01b457a440587b62adc12a881b12d24e1406a8be9080a2c5452a83e5268a038c07583c50f820ce41918a67142e108c6d581d528e2107472b8093289529564ee8b28880b03545f483db156e206c52a87c1078a0f94582879504aa25a43ee87b9157e108c4f08bf314ee22244968579121e259c19287a916b21a6c37584f30af651f45b28b7b162210141994abf8f822afc9e88b4a957f1f049e892d68f2b2c6437784330f2a2d4a52ac0d517d20f141ed8ab704aa206c4b487dd0b524e143e087b90d4e0fe4583871713ba24b44b38325157e2d642798b650d6e1ae4187869b28e217fc5a586ff0f524e5c2bc8a5516f52afe12a87dd0b522c641928b59157e161c78888d7203229da5f4c3c510360f6c55b87dd019a2fa477c83e5268a378e19c83231bc6312277ccbe907b64e1440d8ab716522c544ee4b2986722ca25f4c3db019a206c1e28ab704aa1f7477c83e5160a2b4e5608449864a4cb4569888b02a61124218883517d13be61ed938510360f1455b87dd07f22c1c0bf89dd1a770954773892d1a860c9403e8ad316b251fc2c4932093bb1f7477c8d3a90374e141ed80d50f9e1f347a7896d103603ac07189dd1732061c05293b7a76e4dbc16d8021114d50263e3852f27ee043c9e4ce910061277606a83db170e1a647a783c507b62e1c35a93850cc2067482c82592826379c4ee940ca0b316e45c58b5b1eee388612d89dd8fca416240dc0d507b62e1c34c83db270a3d3c5c386610d6a03349e483c513ba096471094131896379c3eb858b10363c7e03e82dc93bb067435a85b915aa2e2c3f28f7713ba0e0478f53c987b64e147a78b870cc2067435a8a1d04b2504c6258de7103a238c44694c4943b16e45c5908104b61f94a62888b11be3ddc2e2496d943a25b27a7c3db27923d3c0ce83db01aa5024a068b870a023e4434c8de6a7631f3c3e68d6727620a7aa09c50109f6391aa06c3231b71312e1918c4aa8133d3c0ce85b907b603545ad8b870d6a3ddc7c8869917153d3e1ed8f4f27932f5c55c4f4fa7920f6c5c386b51e9e03541ed8b870d32379c3eb86b51c4209549c280cd0b8e2374352812100fa501e16b8d4327f301e49f2d46909354f4e2148dac9e9f0c8c7a7481b903617126f3c3231bcd4f2612a83db01aa2e1c35a86b30b724e1406687c712da25ac34c8b8b27920b7416a804900da0a7c9ca8d63169a3ddc5ad80e30852161c2e08ad4a793035434c8b8b0d6a1f9412a85b90f820f149e48f7716b6161c2e288e3111a111c2148b4d27a30c3ca3853c9878a2b547878b8aa78f0c4c8fa47758fba2b0c58e877516594efe2a58b809ba715146e941e98fba07a29dcc6cb260d4ede071941b26dd4ed624c82d2a7670f8c19183d9178514960a685249c6338c41eb83d9157138c60ce83e3154d35de19183d907a235da6cec323078e367258dce3107b20f4458d4e31a892) (ReplayFast.packedGroup 6 0x3e846e04acf81aa06941ed93171dce4e146a1804901da00ac34c807d0d96080435a86b1189650346f386971036285c1e283231f42370a100c0d504021a640d24ac185ba0ecc16b486d8f9e1f34572905c84030f6c4368e31034a1ad43588115270a033406a87c10f721a9c99a8b3717122ac412982010fa630bc2a085cd061e51a4114841f1dbe01f45bf8ac1168e2b3a617c7c1019a1ac435a9335156208043e982530d4e15e4187854128d2168c76f8f1d00fa2b045bfc7d30b5a1c540c081ab104e20aca61888928ea2c72100c25315ae2cb43ef938302a622dc68f888b038e073441a8b7f1df608025c4cad516b62ae45c5819d04922da60a9843b0b1a34bca3a4b37a64a2ad45688b27170a2d5c227892ba8ea054c2c68d2e90db21b406a81a50d6a1ac49c280cd07b61f0498b8ee70d9611246a1807d009203b401586972716206c0698a171256150498e824716ea1f4c59b8aa1155a526c5554b3796ba38a40bf8181166d2d762148439158d2d1e2c68b5295832d1c6c48ace94cf2d745bf8b69169e32bc59f492b95aa2d6c55c8b67162e2e2c124858d268121b608a938507b62e0c55a8ad1170a113c1f1843913c2222c41a8ad1019a11245ab8b490b1a056a0d2c11507b64efc5c481a50f720f6c08a80d5170209842e6857927ae2adc5c39385163221b47ce8b0490db21b455b491789ee39ca224cee70f82350c02480ed017e112246ec6ef0fa6095c1ec94c50cfa51f2439c383230d21b64b480e301d62afc1e283e50296178c30a8b0702fe09843dc85cd040e083c9d8839d05ae0cf403e8ee910e61e2e4168253035510161fc8a16834b03541ed9385170e06943c58405268a2adc06683dd0fbe378a202c0d507b64e145c381a5080a1e2e4b48ab7262e3b9c3658d4300fa0124436867f0d36206c59483d304a21f7c3c5486d956e094c3ef8969262e3b9c3658d4300fa012433f869b10360f8c3c58b0690370f9478282930bfe0d2448b478b82fe06ac38b8827105a21bc4898ee90e760cf4375877582e20e722e3c90d190d06961ed8b87034a4e142e39345019a2adc19c86a50fa60f746f146a5864637922e3cab7019a1f047738d43009203b405f80bd083e4e9a2e0c0490a824c720d2c3db270a2e1c0d28405819a38c42024449817a107a202cb05156e1f7c560844f08910ede23d849a834b3b9c6a1804901da030405d814b18ea39ea0a5c67f0d3904865b484f316b904560a586b510361f749c280cd07b603541db8259036204540d2840501d6038c12e940f17320b7450b807d2812048407d80f9141110160d2938502961ad41db81b1022a096440d87dd019a171c46e88e30d4a22342028f1f0241101635a80fb01f2310c3308d7d07b222da0d2d38502961ad41db81b1022a096440d87dd019a171c46e86a51e3e06920ded3b30449069612c8121034a03ec07c83e3179506c628084fb064636c208ac3b70296206c9c283db01aa045434c82590fba171c471888d037a0fa41f783c5080902461f486b50d661f3c3e693b105ae02440d8905c880b097435981f903aa4ec405282d6844b09641918a671a2230ec7878d8a837b3b9c6858049037a06c420241f984b20c8c533819b298a108c6d7419b9af210a46c54115819a206c0a586b5076e0f1412c87dd0b8e237435281a500fa035408a93851df2033435a83c504b21f742e388dd0d4a069403e82d70d624cd41f28d4300e21a6406682590fba171c46e86a5034a01f416b8d6711b6243c46b85a90d4e0c8c533819b0e2e2774473873b0f162f620cdc7c10f9a1a9c6c78d9f1b2210a44368d8d093e0754a398d97041a15d208ac0cd1036052c35a83b7078a09643ee85c711ba1a940d2807d0b720f6c133938501aa1f3c3e682d7044a0fe414883b315ca043c12281c70d32045412c87dd0b8e238c44688d70b520c8c9ba8a67100634440cd81f91875101657280ec844b033440d814b0d6a0edc1e282590fba171c46e86a5034a01f411241a584b204840d280fb01f22f2a1dbc14b0d6a206c9c283db01aa1f043e384051732170434b830f0d320b7416a8a17014a01241db80e328e234f45c9938b126625644aa83e3180d0ede35a825b0b7203343e082670d9603b457280bd076e107c5c989171c6243543ba916324560dc48d9491782e20e522e0d385080a245c1ed80d5270a206c20285c101d6038c4958e3101aa052c40d87dd07b61a643e093d112a7096c9e6825b14ce254c5968afb88522c72495cabf05ba285c22b8453126601f471183e318fd17069c284050296206c1ed80d50b8238c468a45c19dce16e4133825b019a350c50b807d00924e540768ae50d3205ec49583e308862a845c885c1155524aea3c8abb1e1e2a82202c14b270a035434b8405014a342c16b8015185d1e262798aac880b0f6c0a586b5080a4e1406a86b1266a1a6418786970d66206c3e087c7125603ac071947117261e2477c809315f624cc4988e2c95f70b2c03e83f9078a38a40bd8181078609d4716845315f6257a3c4c25b078a0c3c3e0947117262784444890f110a29dc3ee85a90d4e0f945998717280e239c39d807d0f12390455d4b33966613cc5984b9397262d042148b5c972716e42798f7b08522da2495c25b078a1f742dc80cd04ce2e4c9c189e114ee22244458887172220ac487883511f2)) (q (ReplayFast.packedGroup 6 0x2d8240ed34d07b61ad43c4881d125a21b4224492d89ee5032436c0690872448c068940c903b0f6c5b9478b8d7a0be435383110d860b7c94791c506360a0c80e478996ce0c8c6e144499bce2e2a21dc1730e1645ea0dec9cb1c45034e1ed934d0d6a034c3c481bd064637220dec3db269a1ad40698789087606c40de443b84b606745eb8c4b1bce162c3eb843b02a60f5c224811d1cc91e265b78e3104b61e2c5508aa715762abca62888b11be1e2440e478ba7061f94223888b11be21b45f981210f162752436ca1d0339034e0698a67259a034c5338a1b269a1ad443680d507b601a449687c704a229ec1f18323188e36a46e0843903961dac2d7935111162214113817f1b320f945f14a6781aa0f6c034934d10da034c49686b50fba096c533892906462e3c5e38bcb0b164d3c27d85c494cf21b406a83db00d24d34069892d0d6a0f8c1918abf1e1e30fc621842914cd2afe6268daf1b8a109c533c4fb17e524b635a86b30d621f044ff83110d861a5c1398a17078a24b43ef8b7f0bfe3adc9668a1b04a20c8c59b8c471b6a375c08c84390b1a087a50dc3231bc124b63ee825b036224b45c885c511c622349ba492d93ba06941918f0f187906961918d9e81a721b49a686b507b61a9c3e380d3034a2ad45898b8515a22d245b1844f07c62d745c181cb0ed616bc081935107ca30aa0d2c0d310da4d3435a83db0f8e1f7412d81a515422a945558abb155e2d74081876b0396162c2d4892d1e1d06960d28b5d07c62fcc78789d4834b2d3c56b842702422fca069c86d01aa4d3435a86b30d6201a41ed87c106221b0c34b827313fe034c50d8b39156a2e1456884390349286e50d8aa112662aec5578aad172210e42ff84f3251a3adc2d04a1b94263c3c4ea89dd1589284e09089dd167d27fe1f2939490db4d3435a83db125621b46258de713fe284ca09881c94270c8c9a78dac93ff0f6c4958c4b1bce162c50d896d01aa1ad435986b100d21f0434b81b1281a17fc0688eb70b424502436c3db1256096c4b680d5269a1ad435986b10f821f1c56a8b1717162d9c21c810310da2d345c5876b15aa072c3f284392102096c2d4935d125b170c1e280d317c6235a436c96b0d2e3ddc2ff888f267d1e2e3e98bea840308041ed8b708d5b1c5c1e98bf90c7e0692100c32507b62c3a0d2c17f07a638a4a0b8bfa833711dc29f41158dfe0e72037cb29160d01a635681a50d6a4e1406683db01aa1f0410080eb01c601bc1308699022a066c187942128e2081c107806910da0634560807d25963e9c786892d17ae4ecc3c5492d926624c4975492986462f620cdc1150f8208040d286b501aa01bc34c82610d664e140668a17078a066c187942128e2081c9d882d700fa1e2e1918bc917b22f2c5e384290e61066e06a8201022a1f040d286b10d6a4cd403789290d320f6c3538aa915722aec5578aad15661f7c38b8581061e1ebca388aaa822b1f0410081a50d6a0354037869904c2038c075938507b61e2c1878697284251c42bc8207041e01a4436817b031a2b0403e92cb1f4e3c3408a892d064627fc3ef83e31c0a108c0cd492d92da286c975411582f638c408a892d1c523e7457d492d92de25c497540698f9e1f34148806905ad24a62ca93d48f170804037826101aa038c07581a50d6a1acc358938507b61f3c3e087cd0d4e0c3c34b94210b4e51c42028a170af2081c10783c527620b5c03e8069021e21b42a0817b032e00bc0168e91073a1bac3c58251035620a441688f9122624a419187df28fa365439d49299bce37dc3ec87908f17045453387d3125a1e2c4894115969a2e2c2148e9880df04541ed806f259a2ad2037c0d5034a1a641ed811501aa08045bf892901c603ac4b192eb270a2afc49581a50d621acc3e087c714262d1c187869728e24e2c7678b891c5a0b2c037907d16d12e2606a9385040203ac07183db022a2dfc55f8963034a1a5c97587c1061e51c476786b50d661ac416b8291075a043c6b14a13822a0f6c5b749639426258a5b4c3231bc223746e84abf87ca2afa494c3db022a03541008b7f1256069435886b5266a038c07593850f821a9c5b4830f0d321a5ca388405142e0f145c1809314264e2c018816503a20d3c1ce86db0aee24a42cd821494270c8c5094b838fbe2d8c5c28b391692094c2d787170852530c44289e096ff25941918a1496d34e1416b93f915e92d1e1918d84959f5274a3e850b0dd6158253dc0fb01f237024c2c3231b3124ae6ef8b828b8301240764201834a035434c82008893054c6984201822a0694100844907b617049c280cd04ae0c8c3ef93b3125629ec9ba8b8f17862f645e488871a221634377898494f71ac435a9335188a03343e087df0f7229ec2bc85cd045251a42ba8edf16fe01f41c58d7a94f71f7c12b8d7f1a2229ec45b492b9b0a4c945e98c471bc224ac6da45c1819a312ca068bd71bce06741258b6888930f6c3658ee7262e08040d286b1022a4e1406a8d43009203b40158acf08920f1450b8697103511267738d430d3201f435a844906462e3c5ec8bc91f422f2a224d3171dce350c02480ed00561a6405e807d0d62112435a93350d962cdc34b881b0b8203343e083230b9615d462287df1b7a2d1c6d98b7f8b1a160c6ed4b4784a22d1c7d08dce968f36ec6c48da0966f0c8c6238de11b6a) (q (ReplayFast.packedGroup 6 0x1bac39d947d0f621e445bc425180464d340be80d50d321ad435986b107b61f044b684490f1225ac5ad86972842169c2ff857916fa06945a681f9888a10120d2c7d9085221049e794ba82fb0354011934d0d6a1acc35886990d2e09a40be8929089e03ec5eb87d326b21f04353832304ae25ec5e98f47179217fc2c385c511ae22ac26f849d093e16445e8417d84d2094406a934d0d2e1a6401186b50d661ac403483db0f820c8c7a3817d12562dfc4b18a1b0fbe0f8c2ff81a5168e101441241a59b6a11141888da925e610a4941912313c2132c44388f9297505f613480d5269a1ad41918f470d3205f439881f9178a1014510843313f505f613480d5269a1ad41918f4704a21a5c34c86c300461acc358806907b61f043e383110942191c1f18bc51e8a277446d882b0f16358400f802b1a8617fc03e947f02f60694214817d1b191e2e3e0844525f627f49c5464792da1124a0685ff0b0e11146d693d3291909a606a934d0d2e1a6401186b50d661ac41ed87c104d22ab455d8ab512662a9455c8aaf1262161c3e9825b09e617fc2e288d7115650cc428849d1566164674e85170aa109a61ed8b6f0f160f6c9a686b501aa09a434c8e310e661f7c12981210b2210143ff8b93298a1bbc32388870f62400a202c0d5269a1a5c36180230d661ac403487c103aa107425085ff06a610123c5c3db269a1ad406a802304d21a64718873304a61a5c36180690f8220740ea841d094210145b783531e8a4e2c47189711f1a2512134c0d5269a1a5c34c80230d6a1acc358806907b61f04353831109424bcc1348f7707c61e2c5c28b5726ca11145a48b8308520f9492784c5221d1e2e1f192f30f8204842c885ff088a31845c98a770af215f42c3857516a916464ac84f312a909a606a8069004612841888253269a1a5c34c83db0542164413483e30f1509a612986b50f822e145b1936504d210a42228b488f17094c34b86990d861ad435986b10f8e3d145f989dd11b620ac3c58d61003e00ac6a185ff00fa51fc0bd817d142610a4597478b8f82111497d8a552715164606a84a106c61ad435986b10f821a9c4b6892b08921e2458b8b5b0bfe1f5c0818587088a16442e28b4d08ce235c214885f0f152096377832328ea10cc6d488870ed6400a0fcc2511e8a238c44683e303f11cc69a686b507b61cc240ece3116de206e3ef89528fff2c9c5968b21163a2c7c2148c068e6724ac82c819c8e6324aca098449033a3e44a06402381aa008c34c934c8d5b0344431467da9d2437a235c32313210cee19189fa81a70c8c5e1402380460cec0698bd7064624a43e9873117862f2421c846b0dde13862c68e8e88d74ecc9ba424b8cfa321a069c33b0046034c9a686b50d661ac403480d50d4e1f1c34b892917ae1f4c22785af01f61cc4125866d26b211ac21d84390ed6072c35683e525de2f8c2ff891b09c23dfc3c9873302f64c4a356c9290fa61a9c356446b894211aa398c323171d1ab650b83c509c2530c38b8b3c89c322149ba444f86462f2a21dc323178d0cee01183db15722aec3e9934d0d6a2abc4988aa512662a8406980d5089e10e434b8aad0b1a0cec555846b154e38c468994c4867710e42d787d30d4e1f1c0e594bb1242246c49187ff10ee530c446817b104a1c5c223833d15520f141df402387b6008c19d843b0646311221dcad515ae2b0c718938328ea1f7c209c8891fb6221a19dc02301a64d3403480d50676312c36182510d2e0f8c19186b5188616bc4c78991189a1f7c35886a7062211ac6b08c3f002e009c214881b13c230b461e433b81aa0f6c034934d01a6008c1298ad507c61b0c35a8acb0b5e2b5c3ec8935126e1a5c35886a7062211ac5638b5d1ac2278400b8027110a206ca618717158907269709115023242fa011c02303924d3435a8069064610e46de843b1b65008e01181c9103a0f8c19187df1b16344445b8889111620ac41a838b02322fb2011c1c9103a034c9a6806901aa008c19d424992361e5a011c2490d6a0f8c191843926a2221435684130046281c3618d4309c2280a356c6b51412009421c86c31a862814270c07d01a21cc2209c8770d2e1ad418882df08d6104c6d1843b1b410cee34b8323067613820d2c17b02fe05f40d244e18d6a37146dd843b81a213dc891433b9442287c213846b1b5d072640e83db03920cec9c1843a894309cc188443b96461bbc0a9843a86770f6c5ba41c981aa0f6c034934d103a1a5c250843910da16bc12483e326a2221c47c888510ee1f4c1b186b30d621a9c18886c304e60b7c20984e106760bdc5a0894b129e2c244a88017004e16342ff881b0f361b240e48b2e89c30354034831104e64d341ed881d0d2e128421c824901a627fc23586ad129111ae35986b10f821ee423585fe894303549a68697103a092406986b30d620f6c4b789710bfe0f8c3ef84a113c22224460890f09c20f941a4930d159e2de2270c6ad167d12863e087b9084e2d3c235ceb7069a4d2420e433b82062c3a134c6b50d7a0be435383110d861a5c139928f22464714979860704d200fc23592831086212c423844d015e205c43080db06761284264810307c64d4493b888b08a222c49c584e10d925442436c7d304920f8c9a88885110e21dc47c86b512b2255c3e083110d2e0b7c5a8938b082616345a193dd1d6e) (ReplayFast.packedGroup 6 0x3072399ccfd064a32aa398c731066e0c8450c473193920c944da46b7872e0f0c1fe46ad805a09d43ba41e38f9e1f34844839d073e3a441fe8345075e078a330c6ad0d6e198485446b785620af48c946ada3ea46dc15390be8d4b49b48fa82b5217d1a2635b93311ced198615290b08c8f00e498d827e8c5309d49e445bb808a4c121edc6e70a490d3e1a783da8b4f15fc72645918422059496e456ba0ce2ecc5df452f8f9e1f340ca856b1c4513863e787cd028e1482254c01b005203ca24ec60d297d113e1e883e317c90d3e337834e889305141ce443b828205c21a7c7b90f8e0fc4128433b84e20b6212cc7b90f8e09463818762844b126c222855084030f9497781951cf23dfc60241e383c609120eec1dd099a130c93a41dda50a130493c41b184b6094c1268b94835306a4214843918c906a671d84271905034e05182d281571f043e380311a761bfc1a7839d02861ba204dc1db27f502463148fe880d33a5473040238046152c011806907b603543e3809b0d321a5c069809107d24fdc97781dd01562dfc50d938b1c0e1b745a386ef296e047408f80a5212d02ae06a8023013602441f481dd0f8e1ad434b867f0d664fdc2a292ef01a61a6403481b1035202ac1008225014a1642112c353093a17fa100c2590d4e0cec9c583530646113a0eec5a701a50246069809b00460f6c06a81dd0d8616ec6bb86c30b761a6410087df14362d1c4c286ef0e2e1b0c2dd8b470d32286c35a86a70646095ca628dc11b6a22142d781212986311c0488da884031b0c2dd84a906461b0c35a81b10b761a645f082250866108c0488dae83bb0354011809b0d8616ec06986990d6a0f6c495819d281a1124a0982590b0e1f5c2e288e3111a3674a6240d381361b0c01180a520c207740d480d501361a6435a802307b61a9c58d820101a61f7c5c28b6316ae2ce437784330b5e0484568809108762d22090c43309c222da069c7dd0b521a6435a86a704b6034c048881b02422ccca628717110a530c7bd8b4081a71f7435a93831016221c47c891d02421bbc069879a84030f6c0d48b2283bb06a406a809b0d2e1a6435a802307b61f1c4b6892b12d606747bb8b5b08921ccc9c5825b0b0e10cc1e28b1b1c3e4fdc3b583531699024612e86c30f820754a3882eb0122285a0d4c09b0d861984011409b87b62e1c5c0809b040206a49a28b1507b207720d4c3db004606a43e383e925de25a4703855f0cc106fe26492668353026c1ed8b81170e01bc0df81a9268a2c5412844458c663a6a128c3cb03bb096456941bf87b6026c5c380690d4e06a458d8f97160a2c44037871717021f7419f85a9084606fc43c8a7709fe15e42688b7b264e441a0dfc25b169506a6011806901aa0fbc05282d315ea007c6b0831081370f6c01189690cfe1f3c3e687c703520fa441f818b27ee14bc1a992ef05260d442af86bb05ba026c01881dd021606fa0d4c0230cfe191c06a806900460f6c4b48b81088a06a40378b8704024d141e582590cfe1ae4128869b09422c542ff8dd30fba43420d4c7c1035209cca38425184a207e2222c3db004625a403480d50f821f1c1f785bb094218fc2af80a5088a0d34169839705062bd46b386ff0db601e429f8d9a8c8f1aec0528d248b770fbc50b45918d4e0964191844f07b2164437790c30232446a2c8c3d90b21113e3ee85a91b02362c2278d788b4f0c8c6e64591a0b636ba254c3231afd12761918a2111ba283a125c24b2989113e38a89ce88771dac20244118f9e1f3434482f718c2030c12244058e2e0f2c19f87b310ea21f418dc5bb04d3088c20841a98f821f343e3825d03aa51c4108841d05d6059c0b0941b030e06a4a39425186460ce41ec88f5189107e619c86a4835301c4086883f050e0d720bec2590d59034e2c585871591008e03480d5269a008c0be869903f206a44948bd726b21f4c36186972842169c2bc825101a610147fb843b08561e6c491888d04ae4ecca6242518d6a113c07d85af0d3224a43e9935904c21acc35887cf0f821f34353831109420b7c2ff844508760bdc630876b0a82007c01380c30a4209140cb8f0506920a0c2b086eb0f22246c42f88e706362f3a0d4c1f900464d340be80d50d321ad435883232842169c2bc84b703521c2c1288dcf1ff63e746bd8d7d1e96360c24f92bc84a3008c9a6817d284215e42d381f90646035434c86b507b625b42248789281a376420281a51b5906a6011817d269a50842bc85a701aa1a5c36181f906461a6435a86b30d6201a41ed87c10942094450683e30fbe1284188869904c21acc35887cf0f821f342ff84451ac2318400f802701864ca42a08d43048a0544290807d02f6065c0d48e29069220b42b089130dd651f46d384291ba90946191896d08921e24a068dd90bfe06942228dac83f3008c9a6817d01aa1a6435a86b30d620f6c3e08251155a2aec4998aaf12621a5ca1085a70bfe15e455981a503f22aaa128c023269a05f406a869904c21ad403483db04a250842d3857904d212740ea8405042200740178174893b2dd47ce8b21163e2c940d28b1c84d3008c0be934d284215e406a869704a201a41ed84a104d225749c5426986220f8c3ef869904c21ac43e787c10f9a111417b8c61003e009c06193290a8209140a8817b032e12a41f28349105220b41cb88f91226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6636c86db0ac52b4e0f0878308392b461158210959f17ac2fe8706959718443834aab88aa18545554ac983b600c2563c23b0a7d2b163bb857695870784a01477f846a13aa3bdc77b0efe17fa55fc6b509d92aee08484ee897b1a0c25e4ab9819212f2559c023263d2abe00b8af08e4718b439185fe95571a0c2ff4aa98a821212553c5ed0d3d229645a88a4954b00840b84aa1818200c253fc0bb018213b243fc84d02710d0636a83408a5f183443f426d84da14ba53dc25b1dad299e22087210fa1295634893fe8cbb032c75a46518cba19442ff471f8e3e1d8a50fc51325cd2876968829e94372a1454186ef14591b7e37186df0fa1285e72a8dfb0dde394a509c6d90dae1f42369c8891116230446f94b10da63f2497a88ee940f1c7438d85fe94071a4c5f449ff8cde0fc416e49dd8fda4e8438d86fb0ec527563f886c6939f033410849c98d6a1fa412f93e093233ff477884cf1fe5263e08493df1011261628e857687170f5c1c546378c6e1f424bdd04519e925b615182b723ed25ae0c581c4910b1b6c28f486390c6348c2118d4090c710bc2128df0875308b411a80e9117a40ec0b694a484d32224442887110ee09a41d4415f8ca6197c07a403d807a004a0acc66b0fda1b1a040c1190612218c040400582be00140ac49639c1a0ce4591474b8c1e17b4340874b0ce1255e2148c1484b3114c12c495381963ee4a438030902710a4642473390261cca4a8c26302d2074c108494f85d64dda3d8c20f0f61252e1e98ee892571cac83e47f580721fd248ec7771f1121e63958e78907718ec6aa418f831e20ea430c91d079a0f8471246c18f4e0e7a1a7c337064a329212cc6330bfd04f643083e1125502ae05580a1129e04f412c87b90f4e4e8c2a8848f0dfe0d3c34d87c10f8e1b0418884a10f1e27e429f845712960ccc97985748d830d3c34c80ab0132023c050813d0246049407080e910f20e543608628929f04f41a7839f072e050413a869901560264050817126b61b04a52425989320962496c4d3099a4452495c3df17e904f609e8699069f0d3c68b80b8920f351c6a584f91a991a1e60b842719a112de34384b691c7183c34f48dd864236da43cc04b2111211e03688468a4b131c89c41e38b06162473f404d8c1a011c026413d8156070c09e8099091e149413287b90a924f5c2e685930f4e0d3c04788470f8e0ff477687cf10f20424275908903c603241ce83af0a1921e673d887922bd21f66d28427188921e64fc8f8506211dd687784c121d9164643e90e68a4b02ac0e1834f0f8e14942c88703129d1646055813d13f21e3c04c81c30f821ee443c85430d82238c25085910d361ea42ce877506223c5446e8fb9069a0cca3bac13d11c612843c789f90d8216441a7936b0f821ee43d48579078a1dd237cc609008a241c37c48dd86224bcc78a859c90f31494055813d13f21e3c0e183c5069e1f043dc87c707fa3bb41e1838d117a1ea42bc877590f21dd2292c0ab011e0d3c42340839bd6237427f808288930c8419b8dca827b02ac1a78125024601240e187b9027a15242e693d70b260ff43d3908903c60e741d78ae4827b02ac04781c30a4a1c0c2a183e71256065c09e8448925702ac0928ae50f9e048c3e682450a4a1c0c047804903861b04314892a8a4b0d3c0558123024a023c247884703860ff459d87c707fa253c3e087b907860d2429287a892570e74101908890f3204c190833714ee31242138daa907f21e441f82c1054e484a31ac6350531204e19083371bb9164612f8591042d14be33d933b102514961fe87c7125624b42a8852f0a49253e1c7892a92974df42928394926b1d8498f492d87fa388c2a8492b87fa3ca42a849298c0e017c323491d99ca0f4466448f597360f8c64e48e3869e087246ecce109f2336a45bcccd07a233fa458c0b71f552206a0884d88d5b006c356487da37e13248e14879a16642ac15490d2815702ac09548758c2e457a41fd1e5056a46523b3ce511c9e13e471f40ab8ece1a64055476781562a8c61486b501aa19a4a348543093620fc763428f86260a3a35bc187271d08967db87671a8902ae1a792c10d3602ac381946925d20892055d2c101560e7c1cb814101d2039c33f81711d4a153c35b86350d7521b6654832519e5218e98c827890a313643068047289d1ffe30491e8815751a405546b9857235a2055d2c10d360d3c42886c10ffe02ac35c870326660892055c0ab2581214631a88510ec219c2430cba307c6339241fc7cf0f9a149ca3b481b826e333a112c67f1606206c131822481571adc07480e70a9e02ac1dbc39f08760e5a055c0e701d2153c35694690d8203843b080ab0d721ffa055c6c10cfe1aec1db80aa8d6f1b04a3480e901ce1adc1cf8397028209d4a5293af02e11ade35b826310351ade07480e101ce0d3c3e386ad07fa4bac35b8349068e34ec9fe863303210b261cf83ad07390afe16482bf215a428415990a4857f20fc15f82a5216920fe41f90c08593386416482b1057a465a428c6351e49211e31a829a907f0aa485748298c4620961548f38903b00ec982481b8f9e30a4551850d0d821ffe33f82870d7629fc2af93008f671b34982428f856a0a3a3d8c04f1dc11e4600c88808f171b3437b4789863a329a3bac73314ee1dd41928c0f084e328a3baccd7084e) (ReplayFast.packedGroup 6 0x41425d4b138d9e0d0a003c605000d2c4693684cf22312c2687284cf236d2c1e02086050c4622ea582c96d23160abc8dd4adf81aa1a8c3f486c692db0aec4b64acf82ca03b2557c0e3155d2ad61e88ade91031edc3e386c6865b01343fc832d1101273e15b88ef8c1a551a46ec6b51d8d23360848abe91971cac79448c188ee2aea457c373070a0e248ae488f911e0dc41c19234911f45ec1b59160843f161410f41bd837a4c3243bc5e50bea1c3a434c2c11cf9217663494ec83070c4c0c147ef807a284a3eac5b5286d15962f3869c89bf185434f4221893e1dc40e788410aca232c11088af09bd1b4e12f82148cef13fc44745538aa6002231ac57b093e1592310c72507820f0c1a483fe8acb1714a2a85648bc31df4849417d8a0205f22e8c7d52975044e78b81131ef915a631a93630d8d147e2f19536863710ac18d43418ad2147a0f7c0a303de4e8c3f787b70cee09841a041ef83de19dc13085c90a92028c24c83410f8e1b1c1a74341809604b44fc810506820efc1e183ff04e24e740b280308683012c13a8141294a17849ce838d078107be9eb81ef040a080ca1086d283df028c0f7942115f608720f7c0a30a92150433b820f03de0ffc0b2838d0726148424a848f09323d441b183a11e620d043ff803f0c42217426492bd257648fc2e892b690bb4aa495592a50ba248e2310c03f098a133c9519237253a4a842e8c2bb0ba10d0642e8621223a44cc874912f22120c1c15d813b068221a4424860704f518863ba84c1008e44d489e862100fd21768a2912d21de450c89f910b0576011c2e8c13b0ba11ffe3ff935723b11ffe26284cf239d07be05185490cee07bc488820f0b921264051804b27ae09844fc812d020a216436387fe90b31f1c42383c08fff0b8c35080310eb6050420e87bf077d07be107849504c207bc0df467784c219dc2e6820f0ffe1524051849507fa242c42c84bd037d21660518cdd064236ca40cc819098a132493b92a5247221648e848199032473c93a9237253a216601f843c9033010426791d9256e4a0c21e923e902f17e42f586a2837f06fc88891150982444a0dfc1bf24ba131492d41bf899e06fa3ffc2610cee1734107901a8cef15042e487f10f7a4f5c13085b1011e19dc96f8197048a080c369c2df05c6187233bc2350246085a1a7c34f11ba338a320cacf072d157630287fe8a5b183c34e84b98bda179433843a78be617ac33842e38bf217ac34e42df8bee17a434e41ef9ea2406c25c41358e420efa093c7df0302420c32040dda88e0842040c43f045e08dc807808129e63ed409a82fd088634247f984230806109c6828fd118460e3406bc9cf01650206807843f1ebe049c09a8685061e0bdc77b904b01020d8c1c2836b29a502067af803f00120a8c17c82791096205c06b80dd03ca2abc0cc81b71d86017404040dd9ebe00fc21f81351f7240cc05780dd098a40da06bc43f026a3ee481980af05f23cb40f7832301ad049e7af82f9201e10fc16f8fb51f721a14187903305ee3bdc05782e3024e54ea171c03f00120a8c17c843f045e3cb4994838303de09e461f842905c6313419c86991891049e0138157024e3f420abc43f08820e341ac41279dee00fc00482a3087e0dac13c884310ce04c40ab8d79024e0e4c367904682af0024151803f06d609e40ab82e39096205c21380d6824f3bdc004843f048208bc6518343001a145482182d11d86049c08c8b0885bf00247af82a305f210fc22082df0622033405980b11fa2100c1b58d8d1af20e8c7f98393208e182c367827b1086216409883a705c5055e08e9036826b4bfc004411784a6095c55a40b59112243c460882b07c60ce43ee94b10302190408b833528fe180c02f86d2814f31b472a858b1c9d00067ba80a70026181c29680010d7e41c2056c4ff1aad029e05384932081000605680a7208212ac83188770006192447688f30fee213413e813900023b54245905511de135c83840a7815a029c05a9070814f029c76a860d10ee0ae4a5f40b58b6616dc26080b4814f183402380ad10ee16cc2db80a70a5a09f4425889708c64ce42ae40a789224154306804710ee41c4053811102ae418c26084d708c652fc44c889305420adc151884d116a40147d284d90a1201b431886bd1c6a4ccc09a4157895602b2053c5b7015a16cc05380b5a672418a053d0710922415405680490c1a011c43b84c109ae118ca5f889111320a843fb884d119a13647d2806d0c62029c15b9005036e38d45828f40815b3c2c01f887720e202d482084cf0c1a118444c8819023a02b209ad08506e63f92056c0db015a02bc7df907b20c502d605a8ed5026a125c2964135816a3b5433b9041026a182ca6f9084826b3c2c05a8ed50cee410409a8497001d04d609a8157204919de785803f10ee183413e884b112e217479a9062816b3c2c01f88770572046479a9063015e02d458380da816b19dc05a4b07898a41c233bc5b50b6e017402f8676960b0dc47f24877860e409209ac137026a3f947f7907888271f641ec841326a1171e3eb8f208797076c0a7431b87960cfc38b876b0b8e21bc43b831a9607075c130859504292bee12f80e9042d2bc69c586c695cb093c9e543a987524d6a564c1df15912a860248aa095571dec555857495ab1fb43f48706958f154423b8ac709dd)) (q (ReplayFast.packedGroup 6 0x21063c78a989003088422b8801133d1ebe0518c288ee308d49f34327864e115c1108801126e1dc419c89a88ee30cbc34c898c8d57114c22a84fb09d6295a2dfc93b12ca13cc4ac432784422a640e388af150629f452e895d0fba109c0be422194f208843f5802b003a114c22a93d7064e17349d1822d01da13ac52e899f0b06257453480d109ee4502193c3270af229e43b885ab15062a0452e83dd079229a44208883141a1abc3ef88ea864f15e453c8a8308a611543ed83dd064e1a9c35484e914d10f76541845308ae0f72193ca5d08a611543d78a691cee4b4a110c327044216fc34c89ec8b7f0c745084221864e08845c5939911ae231452e8841079229a2110c32714c22a0c3ef83c914da08843578a1487bb1c5438b83dc8af711442298a92864f2a3c52e8a81178a2e243b885ab145a2a0c2bd84ff0b7e237c19388eb0d562832193c7150e2e2e14193895e978b28441938960978713cc4564a8f953a29a452e8a8f0d521abc50c4a8f945a088454783251421088653e857b09e608825d9c45508ae15dc74f856e9223114c22a891088eb1f7423a4b95864a25f2522c45308ae1c545224b93868a0e52500c45508ae239ca61876914022b0c5084b8f87c23c3a5c4ca15064e2592543c5ad0b562a1a4afc45308ae257a522c71714892e16229845713fa388c50741558d5e0552499d3591265297e2be858714bd2a365468a6096fb1f943ec8a9a8dab09343f1902882771b5409d4911821213c242dc4c925110ef61e2938912220d0e39083bc827704ec201834310b64d525bcc1d508312a3654d8581151928ae51589fa90bb21745bc4b7b8fae2492515c0f90206251454e8a2a958b1554a7c4a45948a388c54548ad8af622b254ec45308aa39da54cc45508ae2b124d7c78705bd0f2622984550791268e2bc8d888b2b16544d189ae9527028c24d48af8b2624fa447c8af111d29d624f8a6892bf2524711895e945b28b454c87e1153928b63ed87dd152d26d622a8a7315262a6ca508a6493472a6c2bf8a92927f115422b8eda9277140427b8a6c8b2b16542c2858b151916564d2857d1345075e2ca81d6917310b4a5d422b846608ac10a480b96f624ec19189b48c6b19a424d446b88a6115435a84f087931ad4274439988d624da0ebc1d71c3509a6134893f063a2502134c32f073102d64cf80b514fa09a4a59895d065e0f2434c89e884d302d453e93d705bd073e3e084f0816b073c05a81d714f20754526863513d209a4542869907db2a041928a0c84d310a41f641cf816a075c53c81d5149a08d40e381cf14fa09a44ae80e90f2f27a431ac31d141909a63f2825b0ee209a453484fb0c6a2972134c45308aa13c435a8268839f1e5ca5980e915020cc44f440b5816a29f40e78b7d12ba508413443c9a8420b7a0e7c0b514fa202c2f485f7039e2a0434f80e925a5073e015801d0b321a6407740b5816a28b45c1898110162e140e78a4d1dde4dac51f8a7507921f9445c43c9a8861de42f485f7079122e63758703150622e45c441cf9c3629e40e78b8b8af629720e7c7e51c3629e43b881cf016a28b45c18981170a09540c085ab0b86235c462880327d62e2c055895d01f228320c0c45308ae05fc0c083dc9717114c22a80f709e229a424f8a5c97130cf41a2894b147d2e165be8796970709740b4821496fb17a42fb8afb0d4529d640580b5145a0f3c51f83450cf21062405c21704be1e5e2a3895c8a9b0d1409a4547864628321f6c45108aa15f48929279250a132452e43dd947e388c53a426995020c9c50640b5816a2a1421985fb06c617a405a870f1c3600bc00e826914fa098410a81750a9a286c94942698bf60d8c2f480b50e1e2a1470d8a790afa4a5c3eb857d0ed21e5c8e4892306fe223440540b586c617ec2f485f704d21c3405a877928e22df41e4c7a9061e1fa434f40b586c617a42fd82690e1a00bc1af80b504ba08540dd8368816b0d8c2f485fb04d21c34541802f003a114c22b898102ea0f7410a824704be09845b4836912ba29f41fc89e11c4602d453a426986c6386c53c85fb005e00741f68a3f06ba516c5268771067e09a44c08175079208541308a7d0846202ca32932a84d30cfc2a3854d14ea0f1c2118a7d0e3209a440543ed86c617ec01783ed06be1de4a38867916fb00bc00e935f043209740ba43ed805e00741f68175042a08ac5be813507d627025bec25f16f70cd44ae41d183a2059410a4b5596aa338242ec43910b92de642e8c691bf12dc693791e306ee4a425b4cb69070a223a5b4cb6922a20dbc8a44b6986da0e1c8d84b678f4a1e7c3e849b393662b8a5b0cae9064632aa5aacc171e1e339a5a8c7e908152d3621494ba960b15ec2c48c7692db25b471c8b049697161c67b4b4999860c946504b478cfe1a043e849b38646329249cc939064626ca5a1c36916832b741918ca0967f178c7c74b3d8c1a54ca59dc6150db61c3a56ac6db15a92ce6a23825f048a04b406f92ea966f32646068f0f193d204e4098c67087238f2409c427102517962f2952c8df71bec38085fe96672dc419a8cf2965f133c02084629653012c0db8174964b1fb45784b0f86420cd458740db81361682057c0af01b52c86590918f055e474a590c2bb0546481258dcb1b05760a8c9054b1ba3b60abc8c84b17866a0c845854b158212) (q (ReplayFast.packedGroup 6 0xbc228801d08a6153c0ba80f901ee126c03e802b130103de07b80890eaa1d84a5c40f9804a114c22a84f90a0a257473b8a68805700943f080f703025062012c0f9026a07f40448549005603dc2fd802f004a17c414f8b7f04d204dc1f8835d02b20f243e086991766166c4da8f0f14be0e6453b88fb085210cc5134137811219bc16a413592d202240ad80f9805603dc04481a5138203e45208137026a15245448983152e061412a81ab104e21bc1d58285143103e604481370cd203e409a80890fda1b1c35380f706420ca40eb89fd142a283c4e8817f28fe16a43f287190d32209c5008a20834b01f40d28a808057022401583eb13820c84506402b950202240158669273a25b44e0402b8112056c4b480890e4203dc012802b08a207bc0fe81cf0a920f2492e8b7f021e16fc355895483fb028c0fe41cf8112073c33582a10bf617a42a483c902b21a643e0870f17660d8c2cd89b50442297c546422181ee0224397845324ca46e4432927083fb02243358e5683df022433582dd014609a207bc0f703de07f40518135034a2e544c141fd8112153c07b893283df03dc09a81d792ea0c844be41358a9e022207bc13501ee0f5c4fd8325034a28c20e7c7ed0cd61d8a09ac135079e28fa09ac089026a19bc1ef89c0826b03dc0d28089078a1c8409a82de834b022422884530c6903de07b83df0146270209bc543011104d63f3825081ef04dc07b8089079e0f7c1eb89b913fe288a07bc13701ee0f141ef83d7011204d44ff880a826b02242fd802f06be26dc09a866f158104de044826903320f149bd8499088604dc39080890a92094c4b48b7f0fda0f240ac87630f821a643758bb30b3626d452f85c6826f12640cc83c526f600942f88103853e0b5207dc89b116103de1e780f701f6252419189fc81f70f3c07b83c507be26e404480250be20a7c4fe8325148219ac97c40f787ae0f7c2a380f7136e25140ad808881ef151c044872101ee115c22a8ac3078a114c2a68345177205ec119823b01f603e45be939509e2256409b8a6b14da24944ce40fb81120f141ef80f70a8e03ec2a4808908ae1154561810312c2056e337857a820702241a283430506153411987211772040c4b8894112ca15f4357939911ae217c3ca8418820702243908bb916fa0d142a6823302f6115c22a8ac308a6388c543825302062a6c3b48137134a16540e684391006092209bc45708aa2b0c01585f708320bcc2cd8afa820702243908bb916fa094c0818bd50b8613cc2be8a64820702241a2854d02f6094c46d882b17260e5c3aa815111a60b7207dc401026d03e62a4808881ef0f5c1ef8253079e0f14044815b0e4203dc0818bb9145503de07b845308aa03e407d89fb03fa2822081c08902b603dc1e281cf034a11ac0eb8a0d020626fc335857a83af25040818958834b056c07b83c508a611540d281ef128225140eb81fda72a13c20f7c089153a075c2a48a1483af040c1928a6e839f288451c89710206075c53941a582b60f140e781a5146228640818a6f03af4e5448841cf81121c8407b845308aa25044a2810312b2073c5d741a588ae1154561832514222814221867682b711544fe80f90206252451e88cd064a290209bd39d137a0d141de40898112297205ac7bf0f5102261f68089150a1a643cb408988ae11540ad8a4d158629e40d283dd15061f4c2fd85e90f0e1c1c0eb80b5135e0f24534849f133e07bc4ae84f7257a4adc37786ed03fa083c8c091d9026e0cd404441fd9506115422b815b149a2b0c53c81a507ba1f4c2fd85e90f0e1c1c0eb89af079229a424f899f03de257427b832f257a1bb450d826108a24eb489c816913020f8c933838d103107be1e48a6904c2115c22a8ac314f216043b485ab004a283435788e712364f7421b89e901d2152c9d681ef0255075e0d2815b149a1e1c22b8455158629e42c0802b003a07942d185ad0b5e03b4a5986d5150106960ad8a4d15061f4c3c3845708aa2b0c53c858114fa166c05a847511b223e421c93dc82b72974193815b03fa08844cf81d714f216042f485f70d3a0f240d28a6883fb0c9c54187d314ba29f42c38a7d02fb2d3499e892082b72974193842d044207940be85a303fa00ac00e8a790ada16b42d780ed02b652cc41a8a81124217422d7c45505be44ec1e48a748b5b034416f94b312b915b6193842d15061f4c53e824f1fc505f60be876b064f088454241fd94ba1634542417d82fa0884541845508ae15b419387bf0f8e15dc2b7857903fa16b43c7456d88aa115c3da85c90add0c9e22a8457064e386c2bb87c103fa15e41108a830ada16b606689110fbe09340ad8d89106a29145398a210b5e1abc475456d85be51ac09541fd94ba25742bc81cb04422a0c21381fd106a248454287d311710c9e0be82290b9a0c9c11b85b30ada1f44011880a864f114c22b82330a7e08dc11a817d0b66088454185e90bee1a74a5981f10af215b406687d10d4e29743ef824d02b6526c41a8a45151616b4475417d83ca08842d28bb31c361efc0be84530466115c29f87710aa105f621382211506297453e81cb0fba093c0be8fe312e108865418221127e15e440087af110621041934883819a093421383e127491ebe4008327044224fc2bc8a99038e22bc5418883019a1f7c2138ae50f5e271a441c3270442) (ReplayFast.packedGroup 6 0x89c0b7401b834604d4090801b0fd609d4139938d27461e9c09b817b04a20e5a09bc1210346006c3f593a30f4e0fb417c878708aa055409b860b038e1b3c13d87fd1091094613a839d03761ab210fc5f30a924c7a0d1c1a313cd07de2f585f90d3d068e09084a904ea09cc9c683ab06bd05ee21384311449006e505817b02de09d41398121271a006c0bd8a0b084e07da0bdc2270345006e0d18a0b0036089c0bd401b84a2068c00d821f081a1152128c1a302421a6412881a305be1f9425080cd15c90b7e0b78a0a84a3068c0908699141605bc5058589064a298a113c6990241068e00d81a305fa0bec0aa41a39416006c18b827504e604849c6827113b6262c4f780b90b52034c49e86d107560c943f2845513e2103c0d1809f05a60fa41f783f313ae274c20289f2834717f42f585f90be625dc0d1815913e9068e20389de81a70c8c505401b8036282c36881210d321284066801b04a2068c06984270801068e399801b83460484505801b13de1a640bdc3251529006e12881210036128434c80cd1416034c213816f864a269a069c7e514160c944d38a6303961624572401b8346094416f85a904ea09cc090938d141609c44c583ab04b61f940e591eb242a466c18c801b044e222c22383c501a5006e13a802d04e2006c0bd83c9074a274c4eb8371077610841f4816e85bf282c09a8257864624f2128c1a304ea09cc090938d13b6087e13a827302424e34505869903ef0c94528412182420be440b41a3863a282a090c27504e604844fb81a3077a10e420c81d51315068e0fb812113ee0f742fe85eb0bf217cc10f81a307de25e20d1c3e513ae068c4f983c50fb2094c1289350843f0f7409089f703ee068c2fe85eb13a61c240e3813683470f1413883eb07e20fcc4eb89d312ee05fc21981c728ea094c22a8155026e22241b887571056068c16b41f782420f745058b9903ee19ac19289f083ef048413a821f0c82274a090c3dd024207dc5cc421f8bfa09d42f58363160107de33682e282ab282c138827308d504862fe802d0bd6006c0aa8121146e11444d68431038e04dc38483f302de261c0a98420826f282c138827308ad04860aa812105be04dc21983a8826f128409080e903ca1f640aa83c51416115409b81c703ee1dac19f8793124622349a8832304ae0fa44a341f78a8e12820e3c455141609c41398474826f282c191894282431f640aa83c5094203340e381f7049a087c0908a2f026e2894a4d8a28824311541398a0b04e2048423ac37308d7466c189918c824339ac44388f90fb2048423a87928843282c138827322b20c4c8aa41f782aa071c22a87d9078a12844c981f707d60fcc4ca8257067e4d444cb8887026e23e44d093dd0b0213c20fbc993141617f42f5827104e61c2423589aa838f10cc21c899282ab0f1413984a1141609d41f283ef07e207dc21087d90872095c2a6876d12e626ac4ca8137083610640bf87171d6226843b281c70b560554282899a8a9b128421084290a8f282c16f80e906462532210ca0b1486261c54f825302fe1f7c38b8421141609d4139876d026e106c20c8eb115221d940e385ab02aa29c4282d317119a0b8a0fbc1f71486261c54f82530fbe2784128c1cf111107de25087d903ee095c9a88889110e141447c82510f25141613a82730eca1dac20d897f1476073c52944f185be2662128c4a103ee094412bc25704a624c4074897284a307dc2788251132913c69a88889105609d4375839d02a2094448f897284a3128450580e90646256a0fbc7d904e612840668275049a39ac4458887106a23e4128858d08ea1e4c375839d02a207dc0e381cb0832291a23ac27504e61d943b5841b148d094613a81ff04a20544a4a446b8dde115e8ff8313244d1156505827504e209cc90a831323d90f7650583dd0da111462508a0b084303a4191896e87bb0f74200ca0b064224e425080e913110f76200842108a20f7450587d9049a0c8425089bb138a0334a494451941611443684453891a2aea228c42108020b8c5058451064226ea228ca0b0fb209341908939094252cc06689a288431084505440194161004210c3211399100613a8273083207545058401064210e44c4440187ba0fb413a82730832075409b89c313121f64126821e87db0c8450543dd8da2282a1e4c27504e205ec1d289d707ca0eea1dec42913b50eae1d5898b084e276a1d5c425086a265a1d4ca37085228921ccc76b0b02127c9f5435f84e60cbc19ad0e705fe466a197c2fb0612440210fc2730622033410f4327a52e47241b9923285bf09d41398b78850b03a4250426986ea46aa09bc1e1026d025600e826302ce506ca5280df0251022e00e826304d2022c04a93fd203509a600e812b275e041c9fe42518f361eac3cc424986a21082110c01d1e120394a2341fd8fba240a0f7c01d013e1ada0ebc01d0751073e38b817f105621c448781a712961cec0a894968357107420c868b0ce9069606093f48303188c30382a90c95056e2198c70826f09d41398783084104d698b84a081f315dc2b887770b4903de07b8433086231f207bce0f08723152044ccf118323c3c67b402f96660ce419b8ae6804b183c34e401d803a0094017832513f500be01286bd12d2009404486bd0e6219bc1f892da80571824230401d8112152453e83630112)))) (q (q (ReplayFast.packedGroup 6 0x16c42da8f55094e00dc3ac85510bb2066430c80871ec2033e4078899019d0d96109844b08ba1d5c30883650bb23d521b2c2130c22112c3ab845d06c6189c2ec83830c8a3c8a109c2131efa40b41c1845d1fda3d240a0844b06c6044c00081bb1f264de47898761001d084e22585b10b6a084c7ae83891e560d943b094628d1700e402e82a7010d0d967ae83891e56112c1b181130002003c77a820f1989084e0898001070a0e1c78b8213001e3b9410786b684270e141c3844b06ca16c42da82130ec21542225c365089640347f883851eb1112e1b2845d1f9608fc3e4844b007a0a0c1e088570d15112e1c8861106ca11742258fca88bb0d8c22e836d06d60d941b78f7d1eb2044c00084a70eae3842253c113000216c42d9850f001e129c772445d86ca0d8c22e83751fe240b408995450001117619e845c8d6f0d941b1821302e5117635b845d1eb91ade79583650c8a3fc2271c11309c600021e3c3c71741189e38686dd1f9d112e3aa8cd286cb189c35b83c5047e1f2401e86110eaa0e4422583648d6f1adc1e2868a8d6f0f143e4823f05060f041b286278c4e3df41bd8f5c8c4f0dfc1bb902c86cb0f1442b86271eaa0d947ae46af86ea4ea2353c6a7008a00ec75546a79e5e00dc762468b8d161a9c79383771e551a9e1be83831fe11a2e7ac8f1706f23d72339c2ad10291176339902d06d63fb20aec04502ba4d4c22e46898ec2541a339c373070a3f3a31bc6cd0d9e3dc47f78f548c53010c4124391847e08c43aa937909320712145c6c90d9a1b3c9b98fe08497096c38a824a84ef1d841ff41138c5215e41188239042a1f0c3dd868b0f52044c10b830f26c20e449dd85b5288a09dc2d985b71e6218dc3228dfb0c4e0a2a13bc57904721a2c3148b830ce5084e3538f16822718a434581130af21f0c3dd823104721ea410a855726f1044e0cc86890d7a18dc2bc82390c522e0c6fd82770542029433680130426000c79a81130c0e1924478880d112e1fe476280392a82021c02e80528227044c14542778c6e37ec13b86af02263cd414541138b6a16cc7a98fef110a044a357c6290af2084a13bcd4904ee3372356c151001d084e118823928d24e7c10946ab99ce15f466f46a783763d62345c6370b6216cc328c6511c9d1a2631b86779a920cc61988e50851716cc7b8828b1ec1155e0a887550aad19ce2bc8c0a8ca339542be8e4c8c9f15fc638857d18dd15fe2bf858b1cb118a631b85b30c52169e2d38c6c8c9b17d42f3869e8c6f3cd431b84c3098e40e479a86370996130ca348f028c6f18dc82f84d128d23c02325c6170d3d190602e805f00a518de81a84cd20bd18d600a8ea88307219c0c146338d9a1b3c81e8fef1fa518a62d88c790b6216cc0f18e4e8c3b1c7438d84568bff164c9d140698b7201a214dcfc320420a6a2fdc7050dfa0c622fcc1590cd641a41d240618c1a011c030458584ea09c41f49388839b16140e645f78eae536a2adc0770ab517ce0f08783294e148c20e42f381961a34179426984d247322f8c10d006117ae07288bc8bd30f5c53b45d184ba08cc10885bf81be03940c345af81d6038c0c941cd839a4e044728e6a8b5b0aec30380390b57017c08f8a59205d16a6060805101de19cc30b86830d46272434f4599817a2bba2cac7c70f721d8a04ac1610129160632785cf0c9915ee31986368ae34bdc737424b87b2092a2b6c0a513fd007600e8b248ac300744a9455f803a2ce22aec01d0df5154e00e8aaa8a9b00745504547803a280a297c01d0ef5141600e872289e3007456440dd803a0372276c01d15e112a600e9446894300744ee449f803a281a23ac01d2809057e00e815e88d700743284457803a295222ac01d12a1114600e86b6884300743144201803a0802207c01d2895103600e8854880b007469a4333803a0cca0f9c01d03e5100600e856087db007430e43dd803a157a0e9c01d03a50f2600e94a4877b0074a0d43ab803a1e021d4c01d27f90e9600e938a86e30074453435f803a4d2a1a0c01d124d086e00e821a81eb007407a433f803a4baa0c3c01d030d064e00e8192806300740184319803a17fa18bc31705f6440a18bd1a305fe43ba16fc8cb07f9093e3e086c682fb1f640be41c7849e071a142c0090fdd095e023852e82ab17f40aa41358bfa04d2124c1d9049109463718340844f3ecc2a941f78c1a157208bc25b022d076e0ed898482af05040ab41c78fae3f8a0d1c689157505be1f18d1c82ab1c9469e41358e4a2272090c2c11251034e7528ada80531f7c783401b94160c7409a801b0242282c01489c904ae048434c8134805304d409086990242006c2fc8029097624740698a0b04e209cc4ef89e313d6127c90f831323f504d609a801b050a07da069c01b04ea09cc090938d01a605bc9eb81a3084a05544e48a4f149213cc52341a38346277c00d812102de4f5c0d189ef01a613fc27989f11392278a0b7c16f064a282a0b7c16f024209d4139938d084a292a0b7c1a301a6006c13a827302424e3450580290bf2276c4f88599139227bc4f184bb13be2474456816e8347034c142801a82f70424276415594a2291c27f8a4e81a7034c0aa416f844e27aa0aac155024204d421286991279055613a827302424e34069894c826f30241e981cf11b504d6505832312cd006e0d18a0b0036) (ReplayFast.packedGroup 6 0x6000855a84df00042bd424580022d1a121c00116cd08fe000855e847300043a441c180020702118c0010ee5068600086de82ef0004509415d800228720a3c0010e95044e0008a6681fb00040bb40c18002149a043c0010bb5019600086e080c700040a3405b800250c202cc00126e1014e0008370807b00041af403780021d3a009c0012615004600087d0801f0004122400b818216a475f400397ee193a000c00300020164007400180ca01640098001010e016c01b804704dd000600180870016182478b81130002083c089800108d23df2005c4ab0006016c0438011006e0574009850f03423da422d8891112a1fdc44d88f700c6014c01e84d71efa002c07e86f480c7021c02d81a108b622443fb84ab1ed20044259806282bb00440cc801109223d347b284ab00b6021c0d08f6908b64c54259406580ca3b9207ec72f09490196001805b010e004401b85b30b6e183479884db1e021244260832b1df9002e2ee85d70962002c239400380b23cd40014063891e3d92001c23f0472004c07e82af00b6021c02280130462316c44988b5112a23dc448889b0fee181400180fd006e014c01e84d71efa11cc31b800b001a019403185bb0dee12bc0ae864316f6141a11fcf690473004c02d8087008a08c462d88930ff6000c2ac4231810e004c3028003008a016c23088930ff615640d040fd810e011407e80590026181423041a180b6021c26085b30b6e3cc47b440fd80b2224c3fd805b010e004c00186051fa9016e043803703421cbc02d906d1ece3d4c7f7907701fa3cea02dc1a10e5e004424c8013091e41440438037046241dc02d803d1ffe0acc4328f6c846306843978087006e1b3498280471ed9068604380110932004c30285b10b6a129479d8ea108c5066603682cf27b5033e73a8e4716b613ec72e4087810e12540084087810e0044247903120723cd481a84d70b6216dc0cc80cf1ce5066681c8011091e40c479a903509ae021c0cc85b70a0213fc5b280a3093233b400982bb1ec106662db80111c8a033e35f84990025021e00887cd0f7651aa02cc4990023033c00882b700b2021c76280cf006e23ba043c08700b200441e2946926f23a9c24986ad26fd021e04385570341021e397805900220f1401b87bb0f923b743b184931d8a021c7a98fef1d5603f614585ba810f016476e8ed30d9a021a02cc0fd00220f140cc8493273e01620ccc199006e004406782bd11dd06662d985b1022600042cd878701fa004406782bd007200dc2da90490c66182c13f884b1092203447b86f30e5e1cdc2a8801303321234aa0903080c31b3403041a1846208fc00883c5038a033c01b839126f2004c01e850f0e5e000c31440fd82262fc400040cf9d5e00441e28243047e08c42db82e101fa05440d081c5019e121ca34903f1eca3b940948f6920ae3db2067c72f006e3d8406780130eaa3df431b85ba81fb0b843978eaf006e3c5c11c80130eaa124c7be80fd1ec10b867578011078a044c000823f0b6216cc1968013091a3d9402f83651e2e17dc9bc849303323d847b682e11efa1e9c70893930b3d0b8601d8037022600042d885b30c1200ac22f88951dca23dc10782e10f150d9600883c50ba90cb600883c5047e16c42da8231089608e631f8151001e138c772401188ba00447b08493065a3b941b2800e8023117475784a7006e004439787591efa03f631b881c80230cb422e8ee51d5e129c08980010b6208c411c85b301fa1364009848d1eca017c26e86091efa1e9c00844d981fa3c5c22c80cf0332186222ec32d094e044c00084d908ba03f441044dda6f2066422f84631e75117e08d84cf08bd117601c80370e5e1d8422e436582a20d9226cc32d0226000426c8151104113661968ea7094e3aac00781bb0ec24de2196c32d28d23b1475780371d821374425830709b11376023889729210cb6253832d09ba004c0019469006e16c42da85df09c61a9c2878619058215443978f388c333d8401b8113000216c42da85b30aa2166c39787590f0e1be47be45df802619042538037033206ec353850f019e0b0477f87f4819f00dc7b0860510363dc47b38fef1efa033c7aa44dd9eda51a481c860d0ec203f479d8f7308c700dc40d906d1ece3fbc83b80cf1fb90cb62559469006e0cb476690351ed2183423180130006190416087f5009a191c42285032a35118e19684ab1d9a3da401b848d209a017c08f86b9060e405a196d4690f9a1eec2d885b50b6e0cb4363849b2736089416b8082865b51a4246832d1d8a3d84818805f006e047c2ef86b8865b123401b84c109ba3abc764860d0657011c26b8463009a2264449884d116a1364196832b0a11137626e811f098212342db86191f3e3d9230cc4c1006e0ae402640879d5e3b1402380868bcf179c33845f79ee23d4c78b44a79d7a3d642538ff5006e0ae447744a7806e124c243946900263fe47ff8ef30236048222ec01300060b0479c444b838a15421b2c11310420002109c2950061033e30486ae810f00dc76293051db900de225821300b6084c225845d06c6044c00080371d823abc75c83830dba3aac0a08f931d4e17dc007403786ca084c01e8013089600dc04386450a1d021e109844b08ba0d8c2d885b507061d642a886270332186434580cf202100de0098213007a0ad4320844b08ba)) (q (ReplayFast.packedGroup 6 0x3e0c10683b304610c1e00691c505f203ec8e5823f0cf2466c79e8e710d7a0bec85382d708b2126c7c183eb07d2035436387f1060e470c197cf8b061311dc2a84307823e130417742fb854201241658ded231a470c18982fb237e122c8e0857109650bee2608006847f326c17c800d21ce0bfc8cd868505e2517406380c3047d0bbe18e8b0a847f0be479e86bd001a0bfc8cd82f3239603ec00d91c5023a0b4411f82d70c763e0c1d58ee2847f0a84165848b231a46fc311823e85a300348e291c3238213ac26b831d161908fe3028a35165d016e4278649063e2962006c0fb001a016c24c823f05420b343368c9b022219e417d830705f21cd485b91eb007201740428807101e1fdc44c82d124364cbc244921f09664872168c7f909824cbc90f423f81f6003402d849905f23cf465686790ca6044417d830705f21cd485b803905720a6c8f5805d010a201c3fb823f24361224404921d1f1612cc90f423f80ba1834339405b860e0be4197945d0d0a031c178823f02563cf402d8e70847f0c1c18482f9065e08fc87c82a305a20bbc79e400d88e611a425284af02220032173c3ad1f05003616b828300120a8417d830701f60be433c8735244a42dc30380390b5a48747c183a107d60f941da83ad01aa485425588d500fe191c42185d7001a0b9a255c3730956489c3ce87a1002112be2348473094a0b5c15082fb060e03ec17c8e710cf21cd491290b70b5a48747c183eb07ca0eb406a92150d8e1fa42578487243512be47784ab86e61c2c91344a585f60c1c17c8f3d195a044435e86790e6a489485b82bb0c0e00e42d6921d107647ac02e8623202511a623982fb060e03ec17c8049094a0a8405182cb1ce21af433c8ded0e6a48948f5921f0c0e188c32488ed11e21fdc44b84b3243a122c234921a894b0bec18382f91e7a32b424788090cf23e2c39a9225243a487c15d84a488e70c2418380fb05f20cbc891912728ba1a1400f80c705e211cc09590911e7a39c42d682d70922447c3638f830f6a3b8a239c30706120be419782f32242181c15d86bf05de3cf416590f90c46192447688f10fee225c259911f09164474234c4c10ff10e0614383dc80b71b0c02d423f8c62006ca2e86850c1e007c06382f1063246a43be841c83330be476540fb833203ec1c0823e83330be407d82f308e611a48e1823f0332028c656848f119a47048e284a589ae1e22234c473033203ec11f82ef070319e409542ef86120be417980a3195a123c46687890cf2448488f84d722450b161c091cc847f0b1426c82f901f60bbc162868505e251740638473239608fc73884a513b21cdc8e6861515bd0bbe16282ef09b20b72177c2c509b20b14049809d01f60be416a84ab0cea02fc2f6846905dd12ae16280a513ca0be407d830905e611cc0cc823f22420f5c24a9123055644720e9d1c1101212bc7c591c281f70be40e984b101460b7433780d5095611cc853811123360bfc8738199238a12348e08abb00be3e2c8e184d701f6136e24991be81f700ec0428807098203ea258c1d3096213663368c9a896312ac239919b05fe439c0e9819905f2472c16e80491bda470c24a848f237e47048e284af8982181481784d701f623b2255c47305f6074c0cc84ab0cda19bc64d80a3216e0be406a832f0e6a1234249921b0c1a044455d921d1f16017c47e921e8957074c16e80a3014a27942398199047e1cd417d82f9065e01246f6921f07ae0aac24a921a8557130402641d3855611cc8cd82c5195a074c17f90e7033212ac11f42cf8756107a0e9c47323960bfc8738cad0d7a066400d82f903a61cbc3f685490b02287c36384ed201223b435a86b30b2a1b6c44d854f1f16128437591c728d22e748e18cb1237e095416785c6855711cc0cc823f065e0aac1628cad0957006c334862509322a8c18e83e307b22e7465093e72722058c02783c885570bec2399225195a006c17c81d30fda287c36386b30d62128435141d3858a32b42398199047e0be406a862503a61b1c39b82ab0fd21fc465890090b16096c2e344a780b20a7a252c01f0cd60b540ac849180361f0428983a50f5a2bd2239c443047d016e00d86550c1e1b1402d831888d3006c018829f03b20d440d542c585f23cf211fc469060e0bf418591990cf243920e9c1d3058a006c312844104be11cc07280df067e0eec248812f011e08fa248c123079205044b583e3173911ce12f801b13f204ac3c7812d0776023c04c8211020a11560a08030858b097c17c8cad1f86178c2f6863115bd074e12f801b0516242c16281690ba24dbc0e994df08aa033409180b1001d0b1614593ab12150aae18e8c0e833311a415b82ab05860b148c690a70332472a234d1b305f60c2490b8679221d118e5588b2302a62b32230d2071a51117e21f834b046200c213fcbff04fe346a22ec49f007b02ac01e445b845e0904096444b8a5e15ba0a2c145032d0e46a898278815f0c2408e803f106e00fc0574371871245da1aec06506b90d96297857486bf0304a3b418d831a053a094c3c902510cb6116940a83bf009c0ef93090aed0cae78e83da84d3223c134914c80eb01d4038800e815b13d405642e1804e05d207ec0fd0406003a167c4c715890af681583731f990ace1c4885083c3078420f841d25e628cc561428ba5c632cc13fc3d10339) (q (ReplayFast.packedGroup 6 0xd2c9638cc08ba3161c2e845ff8e8e17fa320d24d217646cc0909256884b109421a8c508c6f107c0ec835d08350c0e911912506064722319c441067e00c400781490785189e0188ebf03b518962788ab88b6b1ffc2da90e88c331fb4440801d0c2a1d8a2ffc2450bf512ae7848831268e12aa261c4d10986133489545f7a8d202c22efce4f0b4f2c142d345dd8bba175c67045dd9a0e30622edc49b04de30c22ebccf90b06306a2eac01f090917462c68c1a8b9f32dc65a8cb9198232845e18cbe8b8f042424245ab87aa16aa2dbccef294233ea2dac7ff0ee91476496926b099e445a210c51d02f1018e210803100c61002145d2e30515142660f83d1182512fe2f185ef0e0d032606484f1097d135e26b8509114a22c2259c4c1016f19ec05b84d71f6212ca2d9c01b006116c62208319063a019457f45ad973e0f645d5428b851616ae1f0819c8b534e4c257459f832a1cac1a283c28b3318b4396458b84c605ac9c74581a802233412f93c08af705dc032839c8ae31a3c34a80f5077115be1af84a6889f113c7cd455f80ca11aa2adc31d077d155e18e93f68a7705fca8694848a4f0c741e1423d845e08f40e24515881a0b4a289c2b9055a4652287c0872665141e04793f2873701941cd44e38fb61cfa26ec61102ee1c22206c63102b905ae0b5840c89b7091434f44d9809e1662258c4c1227512be11880f2804f007c01344ab80021212252c1a126d10eaea3483aa89231fa405586c6849f1ed4127448b9e363002244c5e302b911ce0018c471b6a16346f0446980ea0a5a203c05902b90ee618e80108757126c2a18ec687431e449834371a1de23bc896434b98422eb46818d01080e339a19ac6810efa0c62198c7d50e4e0c62197cacd16de3c3c5ba4329800629da18fc52f10210c76394872506310c2e29784f10ae90c1e29c939a85ff4cdc2808d2a85fb1a1418c4027804e065a17dc74d0ebe0042179c22f048204ba12ec0c3021d084612e821085e3127c3b141af835e06d400742d182ca0f22167d24b249e130492842c790f21542147c53b09350a363968242847f3c2445e420d893614d42a841d3a246047408c90ca83570a0c00480650772091418c405d83ba017493b419f85060024007833f02b906663df87b50ec503ee1a5803081df18540cf40d9a4b20e248b1405d83ba0172042c3712521017694684c72505016e3d08176801b006c16740078356016c02e8aa30256001c32f86530cd219b400680fb003619e439a80850332233407781d305fa428c8c491a1055a135c8cf848901b2130418e8ca483a706ac02e80070cda006c07d86690ca6197c02d812b154602140cc88cd01de19e439a800d214e466c8c682ad062632948e184c1237e122417841999f161a0c75283190c420ff2042c1ab00ba016c09586790e6a001c33693db107601c4179405d801a32b40038667033219e402e82fd0e6a0214249919c810b19e417c932f23421304198405d801a06ac0038667033219e417c80fb059a0a84088805b214e46348cd8313238a136c02e803b010a201c407886711320a342e7890509824cbc8e1419983320b420d5c00705f2035679e866d1ce1016e24c8007847e51a417d805b05ae03540038c29047e03ec17c849b1f060f941d681ab10c5016e0e9823f0cf2003406a82fd234e0bec85187350d7e001c00d82f9051e0a6c8c4805b04190a3e2f185ed0bde007456f41d3847e19e439a800d01aa0bf48d386bf000e0bec07d82f9195a0b5c3508dfd041a19e422c84c1099a126c8d082ff2349035611f86790e6a0bec003800d01f60be4183828f06160b5c8e590a7058e19e48cd81d31f060fac1f283e901aa1b1c3f487f1065e470c2608a170e164732147c307001a472c17d90a7047e19e439a800706160b1c33c919b02220a3c0e9883b23190c1e11f86790e6a00348e586bf05f6001c07d82f9195a0b5c3508dfd060e0c2ea3491be860f116426084cd0936470c8e482ff9f063e2c3418eb12a021e941f583e9076a13942ff8ac685f708fc33c80070146048c247873505e719e40068cad261e3e2c07782f105fa467c26b91a085e3470c26b91c085df181445d423f800e08fc09542d1866a0bf418590e2847f028c247800d05f232b440480ef047e0bf418590e321de43ac17984d721d908fe00682f9238a439c8e082ff09ae466c17991c281df0ca43c440d9a37e0bf48ce405b80ba188c163803b0c0a016a063c5e3053d001e17c8f3d054239c4077830b05fa003407d800705ae031c33c80d9041b51a48ce40d985fa19e48d190a3023e0be479e82d71ce2116424d8f8307d60fa41da80d50d8e1fc417784c1099a46848d28f8b0d06540456340c7a1e6438c877908d28ba1a1400f8027018e0bc424886c70f6a10748d483ad0e2203647c1908b21ea43ac30185aa800f0be479e80ef05fa003407d809d0596083433c8ded234e468c8c491a1000e12548ce400785f239c435e8f3d05421304003831f05dd083617c8f3d01f60b2c73886bd054203bc18582fd001a43cc87190ef21c20bcc876820d21d2122c875806709662284402831d0a290836876862321de181432488ed0fee12cc24790ea81df0be473886bd1e7a003411f86792336472c7ad80fb238a0bec85382d7023e0c1c8df80511bda03c407782ef238602ec26182d12392) (ReplayFast.packedGroup 6 0x9c114825f024a019c00d801c80cf16e42d280b900ce044c53b85e114b5044e2dc80a680cf1f94279941d11ae22ac0338b910b0e162444f8c5e80cf4b0c9589141241a4a9c3c6806709920abca198852817302e40898c6b1c9102e63f2825b0171044e2c38e6c804f1fb436386b50f9e00a434b824f06c61f9439785b9004e057c00d81d709da044c0bf85a50d9200b45fb920d254e12dc96192c50b76528415788a3174d057e36380290d2e009c0af84f3003605fe36386b50f9e00a434b824f03ae13b4016832914b617840ec83a90f1d057e00d81138d8e00a434b80270d6a1f3c12787e504b6075c276802d000602e62e188db017233a41908dbe817320ac29893d917cd00b648c8626804f1f3c11d8197004e00b40314029817200a4089826302fe027c4b5818b088220e49d7812b020a041c02781e88173044c0bf8029013e20e40af8263000e4ebc0828107065a05ac13f87ed0cd602e416d417f800e1bb40af817f0dc632741ec8c890052062c22089b10052098c08990530142141c9c8823102d505fe00386ed02be00a464583d11e6d057e0bf866d034e1bb43718007193a05fc0af8028834f00a437680070a96069a0bfc029022605fc04f82dc83d30ef4257417f805207a4376800702fe1fc40d3cc990dda001c64f86e3193a044c4d8802904c602842a293e70a0e2a8c64a8105065a092c2c583bd054d05fe36386b10052034c35140b98d8e0eac57a40298dda001c20584a1005219b447a4029894219b437680070052322c4d884a10536194c05c4029800e1bb45cd840b193a044c12984a10c7e05fc014938712262434416886f034e252c0a8833d06da0e5464441e79866079c5df44a18536124600387e90d6d102e334811305361fa436386b30036128214dc29b06631bb4003866d1925024618980908537044c96d8331092204ac205829a89230cc420593e280b30a0c00482710fda15a412788810c3201643b186dd15fd0cc608986ed000e4be4649427786620042089c1130506002413b82630756124416582cd07d230a412784a716a20572248c11304ee1c2408982770dfa07a420543ab850600240368c2900e909de089842d000e09dc3f483ab059a1ada1d5c113085a09dc138850509220eac97e442d84ca1fc42a08507085a0b2c1669401025651a40f6442d850600247e193db049e016213bc113078a09dc28282cb059a04ac127856f25aa19e420d85710b02001c2164581800e160402786f10e2a4fc446882688ae3001c12f9401085b1abc2168d2704a61c72216c42d04aa22fc5f98a770dea1a9c2098d50885b35d4366842c8adf044c166824f05962a8c614812b050600243f683eb0add141608983ff0fda19a436386b3108e0a6c095427784ee044c16682cb02560f94215cf8327c909de1e286ed000e2cdc12f811308163f0a124c7ed07ce0fc42b441138492044c0f4866d022609240f4865304ee15c4376800713620fdc05cc0b9085507a605082f304c6141c82981e90fd2093ca3485da83d323347a193ed13924f0a0afc6ed000e323c31f868f0c1e26c4050854b1d4a057c1798c991922004c12d84f30a0a07a464a442d833a38846a74249849219b40898277085a1bb40038c9f193a001c3768c890a9632641258545192909260898249013e0b5a124c57104ee044c376800719120fdc3768007193e093c82980a10a96033433c82491852326412d841f0e4d15c6089842d87de1c4213bc54f0227044c3368276885711043f4857087331b446964277873209dc08943ab888202ac3f486530ae10e6637680070732044c33692fc848f1c8c5dd41138e320b5c12383ab07fe093c00382470fda02e408943ab8dda001c1ccc3e519250926376800704be4fb464889b102562a8c1278881025e039433c8f8b07860f24647833d049205346468e9d0856325c1cc887b2655091e38c824705ae12441fa42478e321bb4003812b1852093c06686790756091c132825f083e0b5c39341c7885a071a393cc9f1932303464687d929250eae38c82d7025e041c9f6812b07fa1fb41d5471d9ade1c746b8472397823c3c5c6471d8866104a357cbb117822eec21986ae8e33028c3884715854e349a388c0071f8d0ab615190a5055a462a384c6310df91c1600d83190062058c2bd46fd84c63f0a151c2a305720adc857464587fe2162096c9f9025a0f0c0828275068e00c2164ce2302e22b5416444d789ae0ae432246fb81be039401845138a2642cc15190aa8def09540f440ffa4424a0c8fe91c5252203fc8bb46f591d2349a323c6470576135a379c00701711bb60038d0c8dc71fb400386690d6f02e436343ab87561b1a357c6af0d6e29ea370c17729b51b7e41d849a8dab30dc21c8d748da310e461246cd9ab613cc6a746b7976a13cc5db46af9782161c5da46ad918635c2353c4f30b0e3572158c433086230e2153cd2d1e1e3092152c009054e0ac41528eac854f002475d82a71ead0f861f083df177d1a2e0e285bf165519eea63848f0c7917ee35886b30bf6165233ac00900b119ce953929f2261193e1a6835307e9135e8cd91c52382135c8e14647a502489494784d7250d191686390cb2192135c85b430da39243341609294860b43c418291a486030c341809104844310bc21b8c5c842b006c11082148c87304465b8b9f033a))))) (q (q (q (ReplayFast.packedGroup 6 0x120431e40898052004c02b80e104ea039c19f86970d220c7404683ff0782022436186c50c6216c2044c02900ae110400980e104ea039c19f86970d220c7404683ff078201b4614830f01d21a647c5824f04b614ac4e58577011101b613a8125024601b40a4800e8027004c04f88088027414c014869700ae09d4348831d002606c40d381830dba00720d8c0290d2e09d4348831d08821b0c362806513f2115c31883c0834f09d40148057034e0d2422b834700261a5c348831d13f2075c27683c10c7604ac04c80290d2e015c1648550834f004c014869700ae09d4348831d011a27e409583c100da0c4404c840f27c60bdc2f78d528113168415380890696190c09e81a70b5a3f5c2db41a799fe0f8c5d44197961246d2048d1b7167a4972044c1b106962d540488642802700a434b805704ea1a4418e84410452022423586e50025022602b822907ce0eb41d783c500521a5c13a8699011a11043c7801d0256093c3738353011e0264188875b29b2065c97981df01120a6c2ef81a71c9d08a602b802904ea110411486c30d8a0194124422980ae0eb41d780290d2e09d4348831d011a188422b83a50c7a027e247812a811b015c01493ef01ce038400d833f01d208a41f283eb013e19b40518c29110202341e182930522115c1d483578a3605cc0c6408d80521a5c348831d01c2039c1f283eb08824b5404682d70caa1b0c362806508ad02360928123011a18ca18dc75b020a357a13fd36d0aed08a602b80290d221a5c9f780e701c2055400d8457063a0a4c23a41c5a5de11d20a4c1490751058e1ec83d71805027e02b80290316098c04f83e90b0a071434886970aae034e0a0808a80af015c33680d2827314741b684d12221034e02b802725b5015e0698229005204e407380e1019a015c013801b04fe242c14582630116061c01081630b160e54091849701660524007427f8636015c0148139061e08a4074802706ae3e2c249833d04fe3c742d2800324d2497c260926a86af1234404431b827200a400d822901ce0384013831b12160a2c045818702c64e4218dc02700ae4d8c24c82ac855f296c0d4427f859e076e0ed82a6827304e409542298cd2015a09cc49900af015c09c822900520c3c12d40038006175a12dc24f04fd08a6014830f049e006c20d841f0292023c1d44139827204aa0d6c01b0791060e3f687628273015c014831105d6006c127878f083a22040148697011e0264018835708ae0e9433d40918ba229dc2098cfe80af009c0148007022206b411480e90122015c145885d2366495c85d860710d24934972803523e1015e1b18091005208a407380e101d206b4013800702220c3c00d852b054e04e448588b7030e162c2d280b900ae472435c90cc827346cc92b92170c8242ec09c8f831086060c8f84091805208a407481ad004e001c35e8111061e531c4b682a71c96485c8f88091091e4932114c12b035a096c1458029004e08a40d68495091e0f42114c25b035a00a43488027092a4d6c58a94c7037e25b465b8ce71992334418d8ce483b708a40ed425b84b604aa153c2af054d096e12d8029035a009c24a848f1c960f4640483d1298e25b21e8c33d037e0eae979831086db147492f433d90c22d5212dc0290036075a0d6c7ed004e00a43488697035a03a4070801b05e20cf4375801b0fda15a436384ed12da1acc35a8d0f0db621742d2946900ba112c6708ce719a2177c12d8f3e867b009c194c7ed003617ec36341ad80521a5c3f6802720a615a4440824f0d8e04ac3c784950ec61ad40478099035a1c3c59d896d0dba0db42d285731e62173c67883290d0e0cf21b6c0290d2e1c3c3c7845b13f2065a19ec3290d5617a45d14329969606fc2da806706ce490a0d6c01b0bf5009e0148699004d057e0af83fb086237ca0afc3fb18c9009e013815f085a19b405182d682bf009c0af8761035908a61908c4e83b70c8461f84291899057e01394b30052057c07080e913aa093c35a8d0f0d2e006c1d282290116076c2d142298452009a157c439084e3362153c95718410a6e3008b1b09822c8210bc58d1d1107a610b8e6b049a1634a29402783d219b4013427f9852107a0f4c02702be028c0f440278052057c00d80cd004e1d8424986c30d8a1a241fb81130493194c22b40278052057c18780e9019a009c127824904c6070c61482f3083e11a41128d0119c2306c66a85d10fb209346c44249849e00a40af830f00361a5c07080e9004e0ff43f6801d0d8e1ad4687824903521694a34824b80ba393a124c64f0835057e9f7815f0256070c114c54907f9057e9f7802702bd085e62383211835057e67883211b91044e058857a804f044c0af80270cda07a621582d680c71f3c03141a790ba29da0cbc01b04be085c016859a82ff02e453b415f8256044e0518027804e034e34c802881370c846208db9171e36ea013c09b0226009c131802920a60284069865305e6141c07080e707ee1a4436286c30e09026e00d809a817316e4a3d80a68137009c13180b927da16e41e2802920a6141c127808b01d23e2c04d85a100060a5c41f80888227153c01340b98386009e01383fc80cf19cc94f84b0804f0fd42dc83c5005219a41248759004e04ac07482250111009e33487ed0d8e150c35a80290d2e001c35e811100fa023c2478099092a) (ReplayFast.packedGroup 6 0x31b42138e2a85db05dc565400d8036178400682ed063112b61cb84ad073d0f360b28052878f0f341e3907281e3083c07844c3803616fa25ccab515d50a8e15682a31c250f0618e83c08003081c00044b7802209bc39643df8c2219c21eac38524a10f1e1eb83c6879b0f541ef83cd17b5036606c91b2827304e428e925c86670ccc27444b39be610a470e446b95a614821fbc38510e5021604291c48493140c48b4089849210e42138e3680cf019c044846b07ed12c6154827a8827172420985a289433d1c5854483848a00920f1c1e318f1120627a8e66816f120414e927324ea47e405b921a890347048cd91bf231a12cc8e14431a1b213148ba413ba57e48a495c813b2485056e0ad8c53087237fa0e6cc571c2e073470e426996d209a20adc43102b511d693a9277098a4472239c7a10f3a0d2a235c4d30a4911361198ad0889713fc0d4444980060ac2217c4f31ab10876001821c885b064c247853e8857000c3504425891e388a20cc003056a1a82209c52f00210c861908b48881f001c20742b7800e0ada190c33706410ade15b849c88231f9c3b1440f85762cf2205c0db05610fb6143817685370fb414d44058eb20fee2f28f98830321143fd818087ef44b4265929a87db4cdc5ac84fb1c890dbe1b7838523590c861908d8687cf181c75143e189924aba1a3d2a9068e4aea1e8ce011c1613e470643b990ee3e621d7d14f23c616ec8e843a589d613a4116823b08210e0e25c88e287031104390824486db1a6c1784043808e010a1a8c7e70f510d2e22083b8868f13248a1431598f60c9462242f78d260c7415a42c9821e43fc2649208856b02ac12142b1889221b2021c03f0086436a14dcb571c8613f472d42958cba2b4c7dc426d8bde179a12dc7450ea209147cc42578156052a126c3110d0a0092124cc63085231f2114cdb3064a3942112c7530bfd085e1268b96840318543d084da83e7178c55341f1863a07120f4c5f50ac902be26280ae81bb006c06e41df800e1ae20ecc1d917dd076e21782b083b310bc21241d78d860e020e5c5890afd049e1f1812683631cac10041a7800e095a0c8c09d012616ca0c5c6950d1e006c18c4149850619d20a3c44d04d904f633f8146825b0ad4427412580360fb2091c0031e79043e9019201098a43ea016c0070059036e001801281a7188c31440b9a45a027e30f8b6081331a5c00d8457074a18f2046d203242216ec8ab406d8172085c63c406b962e26ca031cb1124c100762d5801c80b30e0c1c2916e80af043c007402d87c223d2014c68d0c4a1582013c10f00c5004e5878ae7064632a2001c0290d32000c13285410a0e004c4ea86b51d8e009c9f2812a804f00a400180130d2e275435a824f04ca141ca5987f10132009c07480e10b46006c31384ec804f000c132801313aa1acc0518fc329de1ac42a5854903e22c540168027121606fc4b68cdc805b000c00989d513f2099435980a31f86026444085070a96152409686448027000c1328507296600a4329865f131e126409580e90b4600a4001812b01ce2a8c17982650036115c297802c8007015c00187210026023402c806b02562a8c1e1883b27c901ae00187ed00b21b1c02b872100260234014806b013201b442380e1024a048c00d863281170e141b791ae80db015c00187210fda004c04686c713f2211c1e140598cd2000e02b8059031600a40018013011a006c04580210d221a5c18e83c310764f6c05093e480b30234001802900ae039c070801b067e004c3488697063a0f0c41d805927ca004c0148003061e0164614841901c2023402b80e700360cfc3488697063a0f0c41d88091d7e023c1e2869901d2033408886bd092616940ed806d00ba135a036cb5500da0d2a02cc0570882000c09181250052039c070801b067e003c0748013011a044435e86990d221a5c187831d00d618cc01884f10c4a4f6c41d81d90b46076c24a805d0c8e016204dc01b077a0842001c0030255023e2ad82710775000e00180290d2e1a4402b8013011e09c40e19388811f070c2ab4003862a004c04680570052023c04c878f13f2220434c824f077e0f0c13883ff03ae09c424a809f0b4a15d4001809b00b1000e04484730642000a04fc3ff0ac20c4204dc09b1c9d022603392b92282132495340678986019a036c5d114ee306c66a81cb03d1016609e8b54803b33d41f18ba4802709d402b844100521a4400980e701c20cfc00e88cd0d6a0424758806d00b21fb404486c680db07cc9d7405980521a5c02b82750d220c7400980e101ce0cfc046801d101220ec1e0862107fe115c1a3848307510076036801d00ae110401486910112004c070827501ce0cfc34b831d011a01641e0401d80ae1104014869100da0074044c7ed04ea1b0c2af401d8052004c074806d00ae0eb41e28f8b011a1a5c13a86910d3200742f78353080a023c112819116aa0a9c2d2809e80db015c014801301c209d4073833f0d2e1a4418e84410112036c9f4806d01a64e3a06dc02900ae02240098f8b04ea1a5c348808b01b60084329840481b7015c1d683c504c600a400980e104ea039c04680e90d2e1a4418e86990116093c010835506a2036c2028633074a18f40918225054e2d5404fc48700b90226009802900ae09d434b8691063a02241a383490752115c1d282950ca6)) (q (ReplayFast.packedGroup 6 0xac624d82a105ae015c1738f8307d2154423b824906de258a142ce9f0136169203cc0310d0a126c142802f0f9e1f043dc82d700f23e0c222844b07650a160188273005e126c34d82d71f0e128c31d82fb0a8e016c7c182e707d20cf42a8424b801e0a92104c6390a7d05fe0bf83d9055d05fe0bf824a806300c415841f18dfe07c20c6c79d0f421bfc11e413f850600241e64031806201d624d8057886620ea018c31105e200c416b80e9005d00c618882f101d200c402b8b3f03d20ee446484b680af0a0c00480e901c6014c10481bb00ad00c618882f101d203ac071801b0d360a1403a849b0c7601e441d8f8305ce151c254803107d6146c0c6407586220bc4074869b050a0a0c00480e300a6082402bc13f093620ec7c1807500ad0a162a781bb28860a0c1ab87a10e1a0a14011802e86af00bc4b183e92a4609a2178c35701ee0be41ab85a505e112e671784b784d2258a259c3f900460d2a239c7a107da1c321abc4b3062211cc1588cc5096e126c00d80791f060b9c31d8c2907520fac1ab8546896f0ffc1fa8759075a09a419044b389660ac616b82b0896715142398ea503d911ce349869b062212cc9dc801b0936258c01782d705ce18ec7c182690aba008c23944b3893600bc16b83e91f050bde17b82b50e9a0ff2252d1d70b1e4792242c2fb0aa111e67438e9688970b5c1f484a687ef3acc6c943b387d61542184cbe11c150bfe7c1849a80eb0b5c1418009093611e41fb830880af01d41d98056853706ec7d7424985360bfc12444378a8e03d4374443387ca3e0a211c28300110fde16b83eb02b90f865b683391d0103160628ebe87870b840ba833f02820f0a124c24916c613d469543d98896204a085c10b0be101c603884ee877b4a9c59e91de8567439c59e911c816b1edc05a423d8292151a105c5a51d3e06ec1084205840a08f41598590840b216c89441c983923d8a007c20b040a003a1cdc79f048609bc35d425184a21a6c34985930696139c270436f83923e04193859106e648c2170c01705c10dae566842716890d962da8b3d08e90bde220869b05ed0a06305950905010d7659783e085570b2426782ab21f90b7e1c6816905bd0d0e95084c522650cf629c853508fa1ba42a34331810e4c7a193ca17064d0cae0fb860b0c0e4ab2194d1c510a249da193d1cd093a49ea186c08905e301b418682efa3922cf493c429da3920a7493c42c79c1e15f470442ad8866108c71b41e3896610cc2118e3a814f169c0f185de80db01b405342a5802a2a92145ced91d0909063df87c704ed022e0458326847b4364264917483e309bc2a341d3827a00920e4c36f1edd022e04591e706d6491a0d2c7bf0f8e1f2c13b418b865653f2046c3af011a010c14e88292551021604283f723c60e1c8a74139877a4dba096c19d07c62f72006c52f0aed0006000854f0006003416d801282471a6409140db8d5a10dc21a8c8281a353f43c183da80c7431408c911c803b074c08e811f21210036000800305460b4c006806301a20a2c00e81c903162b8c5758add0d861b1434c84dd15da1bbc12040d180364fa4392862d08ad0076031800d05a60a8c00080030036007402786c30c1e1b1434c869100d62d0406880e302c207c4385897b06d2402c1ae40d180064fd40d280bd01760b3c42e843f035d00760008063001a0b4c1518003003608f400e86cb16821b0c30786c50d321a4426e826906ba00b618e93e8801b0b4c1518001005a05a40318699001a1a44362860f0d86000c00d854b0ca616942d8833d027212e428488b701a216242809140801b000c0318001005a05a416982a3034a4fd405e86c30c1e29fc001801b0d32152c32985a5013e0d9400685dd054e4a32016c001047a018c36286c30036194c016845680c70b4c091402d825a0e6a00ec0eb01c6061c9b7400180c61524016869701b60b6c00080630fe2006c44084ed121641ac00e402d80c6152406d82db005909f660183d917bd099e00c84a4805b00b4000411b8a7212da000c0db0236018c3f88001037e1b1c35986b51a1e15042ea849a8003036c03187f100061b1c3e786b30d6a150424d84851dce09840009420848349bc88d84cf24c5046e08d80db8cda036a0c5c1c9054a2644571412d8d8605dc0c582ec8173001c46340638036018c3f6812d05b6090434b86990d220bc419480b9078e0d0c36e881e8173018c09682410652389c348800300361fb434b82f105b61b1c30c86b50dba02e45a0424184ce04b6334806380c6090416d812c848319b4031812d858e242a031c241025a0b6c003806284cf0b6c091412d8cf2090435e826724324f1c096426784820b6c713849b00060c2404f41c795d22af457681c715c1090633682ad0ca61b14361800300360cc422b848d048201940bb83971685065e1338fc882370b6c001806a80c70afc35e811b00c6065c30384f9107a09f208dc0030d7a136c57184fb05de046c85e8b07215d0bbe847911100760bbc87b44fba182046c88c44f99096211444b87fb0c92188c8f991f5165e43da177c62322320bbc888412da4da49748fa90bf0c0a04b226dc6a524da49748fa8b072229135e6a58d4709f62bda120c00304820a947fe930f013d134e92e804d236d03ee4a780fb0835099e43f88f2838b03ac07181c481db099c11880ec8997) (q (ReplayFast.packedGroup 6 0xc1662a843506110b1e1638e0a8607183c32d831885ff01642368368858b01645b58368854f0cd4a3841f58cb6126c31d82d6838f0bfc16b4041858a0c14181401d854e00740e3403f86e20ca426983bd03ea00fc8e891e123c61cdc020403f807e0e4218ac48f06290c6e08f811d21290c5624682dc81bb098406e430185fe0b6a17ac0070ad50b8e14f82d6858b0c041814041a1de477402087b280a70a0c0048052849b064412641bf837e285c8de849d24c5051614193b505a903664b1805980b2051406c82c5229903661bd837922a1016606c8059237a0e1c8a541a58f6e0692155c2ab16e20dec1bf91c4857f1b7c15f42d9a6c20d82155cb7107aa46da14dc493092a0b720a2c37d06ee0dfc8bd40ed9dce0514076428582b60c9a126c24d05b9018692c924b23660184929427b85260b62128cd2105e909065ae8b4f084e2b5a10fd28d25064a2c2aa83e0842f45e48e48389252d081622083b1048907fea38847083fb0fac337849505ae11940a488e083f751a418841f98cde00ba0efc0f7003a0cba057d1c9224a4a5c942860b015d046613c81df108604643fb867d21b907de1418009094d075e1c6829a836f124c01041a3816a10da087c32b03ee475430191d2811b17243f9404da4f201348e4407f810a0232021c5b5008609ec421884b10ce225c0d181b7021e0d0c311807e836f068c26082ab165e39bc89a41a3859239bc89b835d2531032611a84ef019106863f98551048214fa025c1b700962ca4a7281410dd105fe08584ee82df081423a415189e20032093caaf013a2b3c0c840218042028c991411580361b2c2a640ff80ce197418840a38146102a05bc7eb274501ee1928d7e80d307e458c4063861e24043ad402185f20084307806900c61d84991802529f614b434282a1059a04ac61482f31ed603a4a1480b710ba331419380ff00f6045205bc0250d0a50a43b0848d0a8214b416682e30c1e052ca7d81e9167e0d8c1f285990826049c04480b70651049e044805c822b46fc93d90c523f2182c08f803480f72cf4142406f809e05c41f7909880c701a49eb806280cb0f0c1fc4063804201a4031821f0fd60194132854b0a92173412883fe80cb00bc031c02100d21fac31f83c50cde196c03180cd0036151c08a826501ce152c03d940118522a8c17993a3025e075c2bc83c9048601940d08713029e054418a806f03fe20cc487812709c634fa037c87d064a01ba093ce8b17f205bc10b411580d2152c03180210c1e196c00d80f500d21fac3498547022a19bc25941158d9619bc3f583ef063641d4011857a80c704ac034854b004219bc166806900c60fe400d87eb0d26183c32d80f50696151c18883531f7212341d281d680c7008432d801b0a8e19bc034863f0a82018c1a6811502a22adc5c3812716ed018e010865b0036151c37f860f01ea01a43f587a90622164c32e82a105f205fc265806316a505fe17c836506d60ce463d806f884e38ca034c069167e008449a806900420a8430781a300de53ec012868101d20c3c17c83c51852107c9fd85a1014e05fc1de406f80de068c01080690ec203343f9852d07d206ec0fd406f804201a4012806f03fa1d74337838107e907f6037802100d20f143f983f90882120c395848d03f901be0108761004201a430794fb03d2006c29683e5091a0ccc124806e83f702c42a281fa8637033483a80b085eb397c2c18e928517154449583f883fb006c307863f03d253ec19981fc83f707a42cc8482830b119c0c241a380420934034d32300d203a4095406980d24c8c08880210c1e0be417a81a30ec24c0c98f92e90c5e30a41798abb1f164ef405381fb0f3a1e8428741fb8a26020c9a18e6283471e943cf932300d200843b082f3066101a6991806905ea01ee1878c2926c101a6991806901d20c6a034c021059a4c8c17c866f0cb60bd400d854706de12346148aa300f60ea40c7842103460a842a880a707de0c5414583bd07a207ec034436f8042196c17a801b0a8e183c07a82cd2646039c070866f091a2a8c03d83a9031e16742a88ea50c4d0bd6095932283fb09240fe406f97022e1c55b806f0fbe04da0fecb81170e2ddc37b8ab6830b1c5c0c2853305ea07f21a9c31d06a63baa1abc02300b50ace0ae82d680c7018c159433da3060ac42314147a30a45f48ad91572302188c3028313028d018e0318119093a429a17dcb351d662dba09bc255026d0bde8789147081e44c2158d1410232433a03ac41508d10086010854b00ea00841588b3f04ca141c24d85410b8e04ba158c02f05ae1b7c010932304ca1504a0081ec850b13048e141f190d249fa03ac075004207c42a483fe84a30bcc17b41f1803601d401087eb0a920ff4220849b04a21e740f842518936006c2a087eb04a24e8c01742518d261a6c18e84410fd6172c3cf8243073609441378259069210da03ac0210a92006c3f5869b05ae0a0c004803117fa0a4c1da80f500460042018c07505ad0086018830f025600820bac2b50f4a069203cc4a52155008603c8285056200bc2a7875905ae0fc41f58af5002a00840f4817509710ac60178023050b126c03c8031061e0ac47dc80cb1fb21974979878308ee11ec17d85f3050a1542158c07900621a1418782f905610bc617882d68563126c7cc802f05ae0ac4178c3eb1f05) (ReplayFast.packedGroup 6 0x93c27687cf06920ff416b81c71f46129a002c005002500c65a28b6f02fa2dd2002c019001e0e7499186bd007e006c1508d330aa214a40028031069a115c30d847d00da4f942d2839f078a0e741b182f90622422c20a8417009601541ed84d525e64fea02ac06b00f209e442188450fee1fec23792b3256a180c324404b8b4a529c053806b065d00c699180050d2e0be4018804388ca005ca34875a806316941864005807e006469985510a520b5c141800f1e1a0a841ce839f26460be40f280310a6a53f4068818b05d6018c187822d261e001402184a106462d4a021c04306462f246dc8db51d66363a021cb57155a2d6c7598b30800b0e7c1e28363008600140258b6f09ee399a002c05518e652d44258823000a0c8c6e483f71b9901560578b728087010c067804b01522dba025c4f30a022d7a021d08b229e427c8bf805f023100c634b869100360694021844d0062121c29f40438d2e1a4400d81a50b5e0b9c29f40318622086422680550b36066c29f92f308fa11fc0a8400fa646003c3368012801f4c8c9cf800f0a9615044ea849b0f9e2374152807300ee092ca10400fa73e00640078031019a1b2c9fa80bd017641d40d781bb01660e5a018d323001e16949cf8019007e0c440188043087e012c0dd81b5072e00041a2807480970c449cf8551054a030c1c682950095030e0008f33052d010e2d282f9061900c601882dc801f4e7c00c803f05f205a42a880c9001e0ff44858042801f032499186970d22006c01f801902d215440d2800f027e0b7c0e2400f80364c8c34b801902da059401f81690aa2003c97d859f1f5a084c19a400f862200fc00c81690aa2065422080c9273e1d6c7dc80c3001e012a064d323003200fc0b485510d2e1a449cf81b1038d02be17d8ab08153045c1918bd30a76366204fc33f1a320d5422b8293013101fe1de811d05ed01ae18d82b08033004c00c80a5264619b42a5806b28d20b7401383c503bd01ae00c93230cda029416e83e900a719b40e340278376082c10c4019804e00fc1ff93230cda009c01f888100320b2c247809900460a2a00cd3230cda006c01f80270d2e0b5c029854117fa275496a829111ba100424d946908ca0c4400b801908d63582029c01b007e4c8c01386970aa201aca34939f08ca121c00b8311264619b416b824f0542009c1e2803f00360fe496a82931c4609a422b875b052a142c0298517083a166c0ea833d039a02bc9c1850102b501ae33682d7049e22040fa849b08ae14d496a86e8804f009c20540438a56126c23b809f0121009e991866d05421a5c01f82f905ba0a6c04e824f00fe0c3c01385c1050a0bfc08a80bb017a2afc20f8b2310ba0b3c09684f70651009e336824f11020b7404e80930036038ca3880430fe22754130922f004d010e2a8806b00b2010a03fd3230cda00fc00d807f0152008e01189d4815319b416e809d05360a8417c82850622093c04983150d2215442d2802300ce03fc06480cb0ae614640c8407f86224c8c336824f11020b7404e809305aa0a6c18a82a1007e0be400d807f0aa201ac10c844d0b3614fc2b3851708ae0a4c6f781be80ff006c25487f101ba48bc0a4825d04c20b840cf406b85c25394216403f807e013634c93228097019c035404380a609fa01fc40b007e19bc99186970fda010c12781fc8087012c01f93230d2e006c33787ed0a9248bc2a183f107e60fac39782f9008603341878f8b01620564276824f0d661b240e38093013a0b2c03f830b01a6013404282ad03ba194410b404d80a6013405440d380360a9c076841a809b014c0268dfa8153051c90683af01a64b0a03fc59b0b4a038c19540539c1637ec2c38e0e809b013470184f7164d013628083428087012c01f93230d221a5c00d866f0fda152430e922f0a860fc4150872f05f20c44979805301260274165848f0132093c2f786c90086019c10c830b02b6029c10b804c808715e42cd85a51d3a0784291826900fe010c2508323163d010e087816f0086078c191834280ff060403f4053a45e4052025c03f26461a5c00d939f0c3a1fb41f8866f07d613b4127804b038d00fe00d8183007e07e41a3403f81b20e7c00d8183049a0364017836305f2006c150866f0ada27fc0cc85950a86152416a831505360e5c049809d0282148c21d82fd00a605fc2b180a9062241940338249007d036610f801b0306036210fc21f0036060c017421f8a9e15242a1866f0b2a0664126801b03060b840b981e926da158c25e856300360b7418a8093013a13a425482fd0492087c20e836903c60b1c199424d8036060c126427f8666382a0c1c6970d2219a424f8182849b1524126839f01b109362d28e9f0b362cfc0f4801b049a0d4c307854304fd0d4e0cc854326da3a72126c5a5041e00bc18880cb049a050414a41a983521404120434783320ce41a84331a39248cc1b39254859332d42148cc683030d1c2da82c903020cc212dc25b1ed50d0e596817d16390ce634987a506d90cce707817d1be109c61af863484a351b402c41159dce04520e5c1cb04a10636138818c8663181c25842578006095a086c10d287d0bf613a845484e709cc17e41cf87a6073a13fc52f04fd0cae2fe8626842b097c10a432784ea117a0cfc271033d06ae13a81aa83c31e0c0f040fd809e03f2184c6150aa5)))) (q (q (ReplayFast.packedGroup 6 0x1de2d4810701f9006600c80230112414a00cc1bb0a9e152c02180a10046414c074826300060fbc61494010da6019c03b801880cf001c03340438142010a041cc290565010e0118263008605a40b381610256130c0d680fc8087020c01180e900860872044c0e90439021632681f30519010e011826300860cec042816702c202540948189018203a426c40858046098c345404387d2008c131812b185203940e3804308c9020e11f802280ff001c230407b9cd213cc7424077a9b61e8c1f6404389120b5a011c0a105e60214752807b0046414c07380a1003603842288263011201ec011905301ce028400d80e108a2061c03f854b04c6000c135808f0086020c03b408f8142098c1358043057e4d8c15140898a0e05aa042d46920a501fe2a7854b0142008c17c826300060a84a00809727ce141c6148aa3020a01ec41c832d0b164bb4135829b00fe199c06280f900d6167405381350e1a0da41e883bc80ff0c0413d8c308067017c019407b8142008c09580798006008418781fa80ef33c460c8ccb19d632ea03ac7a7067101ce042804c80db01ec70640238142008a035c51505b9008e2a7821d0256098c0118839025e2a8c0828107065a162c4844063a5b230d2011c12b00c6184c0668263000606ec1f483ef016204bc2a58545000e008c084800300cf00a4042846080c70b7416b8263036604ac141800904620fa40e38d39025501569078d6480a74b0c86792b10242477a013c027271a0762026d1c5251e432c090927c8097006c07a8350804f076c013839880870eec1df86391f8500fe30493c480470fec32680228067182c6e34031803617849b09467167e0c62016c6a10c9a3b2c16c4029920e02b42178d6c803f19bc00f4027886a0882011c1f30e5a080200fc2f10935005e0028fa8802b1a0c78c84ba80271a0408d8244800b009c2a7801b000a004c0138015002e1e843ce86930d321e9c30a8023014a00fc16980330606196c141829f001211cc086801f0dba0a5425e83110db23b9a00bc7a10f3a1a4c30a8557005a1b7411e4015800a1d6400986990042009c002861500460fbc1f485d90e1a51a423281fb0bde005400b8295053e32f43ad946f08e61dfc9b54027800a004c3d0879d0d261a6400d8031004e157432b814905aa00ba013c03100261a4c00286150036008c0198027005251a4232870d002e1b743ad808f04664daa014c7a10f3a185401f865b092e0b4c4708464804f006c00280130062008c3d086930f4e1854021802706061b7401440278c2a1a4c01987a10f4e0b7438686db0dba10940134043800a006c009869300461e743d08031007e0c0c0198def09320b4c2048356807f0b7416a809303ed00ce349818d0dfe0c0c16a4031800a1d6400980050d32008430a801b006200cc1fc844128d211940fd85d908e6005c14a875b26d608d424384ea80671a4c30a818d0dfe1194181809d05ad00c6009869900420014349861500360ff418e83ff0c2a0634776804280534c34013c08f05121542011c013003b1a6401740198a9e1c2a009c019000a004c1dc40198026001430a81e9167e3dac13981fb003a0c4400c803113fd007600980050c2a07a459f827306220334058825a803300bc009c0050c2a0074009866d0cd21b14361870b05d20bb4014844126c612640004013803a1a4400286150036102c011870b0a3e086c2a7801327760b84019819101260274247809f0205004e00286150d22008c385881f08161fb491786dd003a006c2a4851f16760be416e82d50536004c049809d02a20a7c2cd8155004e37a400c885d0662017414e40338e161fb4917854303da0b6a011c40b003a1a440028615004500c6052812680470b7416a80a50126006c2fc84bf0062008c2a8403183620a7a014d39f0729009e0498027043100760028759000a00741c9870a803b00143ac801c804f08ac25480e3029e064200ec40b0cda008c00e801b000a102c38583ef0c2a1c1c36b83632a06176433683c50d220be42a8802905ae02742478495085a14fc6f4823b04564c3c03680130062019c013805c80630abc14e40298816001438583ef0aa214a400e86150e0e1b5ca81866d05420be41658029090e1194a34853f00660864119806d0bc201ac1208079252a07c4866402988160b2c002870b07ca014a013c1a9061e04ea00ec01b000a102c30a95030bb219b434880230b4a093c440859b1d3e3a7400994570d6a12d43638ac701361ef40e081b301d60f2c085401983960402009d335075500160268004801f53f41498a32800b0014991800f081600fc24c8022801f4c8c0028499049e00643488697007e003c2058093013a004c1cb839f05aa0bf44a785510362413c2564013800a0064007840b013a024c15093230932093c440848f092a1a5c01f82f900360b2c04c85ef00260c3c2a8818f032200a4175801d03ae0c7c2cd806716a6166c7268e4f1caa15f403f401d8bde006c1ce86e70a7e0544226859b014e01fc0184013801e102c04e80930542123c24a82f900360c4407d8551031e064407185a500da0224177400f8372070c1cf40058032003c1ce839f264600fc00d80050cda194c36284930d86115c2bd834d0692044c11383fd019a152c013801c800b0064007839d073e4c8c34b803f003600143f8854b13aa) (q (ReplayFast.packedGroup 6 0x3c010805ba8d2012602b8004801f001400c809301461a6c349878700b620e4034866f060601b41b182d31f2a1bfc1cb8049089e0e7c00784cb273e0182036c00500b601a433780190d26028c41c830301260b4c141800902e60d5c02c8dfa80d3001405182dd00b71a641a7404f8cae1172024c18d0c620e5c1a68546808f006c34d8693000a4b6c00c825701d2039c181805b076d00e630b81ea806301246f6402fa61a06ac43c4001805e1ef411785cd041e00e40189469000200845794039819a51a4059800101860e5c21f844104a201b2018c54b005f00c410780cd28d202cc00080c30072050c3d88f9300320e5c037802e80730024a348081019a0d6c0d3884911ee183402380070062083c05980c3009e01a401c902b087a100c9788fc480d318340348385057901a6034878a809f0024a348081019a0d6c0d38843026200c410780b3018641fc7ef837300e6407c066946901663f7c061907f0062083c02781bb02e204cc589840325e23eea039d01f1fbe00241cb900107460b92034c7870b4900c60618031019a51a4003835b00e60204000849d019a02cc04587bd0f8a1ea4350806912c600841cb406981d2408c3de87c50f5210fc1ec906e80631ef406187c50f520334a34835b00e602040008069018e0314018847901d2163464040c5a8d202040008073019a0d6c3de80c30f8a1ea400380c51d19031ea34808100e603341ad8007093901a60038b8100d203162c3849c80031f3c3de86c70cda002414184410932124c34480008187102c43581450011020e2118082818317b42f1800500061a7205fc4d7017e2bf42798af8817f13dc2808d56817b007c16e40bb8032000c6f78287069502be341864a814b30640a98cba813f0e7c1cb804f01e2083c00c843a813b099c232409b800e0ae46e34039a36202748f79245014a49241548623013642e401c800707ce156204ed1b1014a492404e840f2475027604e9245023e02ba04ed1b1014a4924003809d013e42e4434883b2479027e04e91b1000e029492482bb014602ea04ec0072362029492482bb013e48ec24e80bd2172028c04e9245099e13048869241000a37b205ec0a51fd601f416e801f002d02ee0028ad8813f027c057c4952171027e8d880a52492001c434809e814b126485c80a523620ae4003860d091a491491e811f1be902b630382c1032d02a63908410814b124c91d40a180060012028c0510041027e243923c8137028c00b409984fa058c1f1819c812b3ef46044093800a023e0748056810b028c002408385aa102a03cc7c70f9e080439e40738542102a038c7590bb1019e927925324aa16f492540638ba6000c03140658d06137a02bd3ef0815015601086a080a3000c00b404d9f0601c414f404b8d320082016c21d003f04ac00f802d07d6000c026825f01d2083c10186a103e6012c0ae866505ad013600c83f102e500b6095801f0032000c027801b005a0134166805707421a8410780b500c90136016801f0032000c02683a109b21a8412f820f016e2a8c16b850d25aa027c0e4807e809b00b400f801901d205ca016c01b003e013c00183e5005a183c12b8079265e0154028817b04be000c04f804c80ab000c35080ab04ca02dc9eb84af083214f4042402d803e00b400d801900a2097c5794051809e2a8c09782d1095d00b600f83e5009e006407482d7054a071c0638464803f007c3b0812b003e18fc333807300ae30a4551827100ce30a4001915f078a0f941ce802d0f2208542bc8003000e01540288030809b000c00380770062018c2c480510099019e00186f308a6019a02ac003000e01dc018804d005213fc4608abb1ad635cc0c28d36809b000c003803100aa09542e2804d11b501ce00f86670006015c47186a122be02dc3f58541010a0f94102808e80af000c0db40518fbe1f846b9404d8132233c0e793108063001c7418d6c804f09949f6401f8256007c072825f004e020c2f18056804f007c16b800301d200c41d6808e803f013404983eb00f200c400f879128ee2a8c61482d70006044402880f3095e02fc132936106b209a40138f8315ea2aec039409380f200c4049407387a201ca02bc465038d013600180790d4100c600183e5073a00c4026825f047e03a402b81d11c2a19341b0405781be03949eb827507e20f9400c82070b2e0f6c2a8819301820b5c02b8209053d0136095803107ca013400181f328ee0b8a026c003012e1a6c232802080630e74018800304ea0fc41f28363078a006408882d7025630a4551828300ae09c457a829f1576178c2f68007013600a402680950df605340d0409b85ae0f940958aa3185209c414f85ef0bda099404d8b030a2217ac2e483270f0a101a04dcaa3025612bc02881c680630f9400182d7025630a418781e9167e026c14f8031116502560038094813f001c014409b8c2e008204ccd371ae604dc6b64095848e1b5406d8eb3177a309a049c2d70032000c96a808f84d201fa031c00700c50226001802280ef000c33b4055800e00640018ed08087090c2ce853701f1008e00380548033008c0dc82f30031008e0118019046e084406685f68033010c00180190a9e02241d3401980320284011905301d2037c07282630b7e04e403b845081130064050802320a603a406f80e504c6006c2df813903de) (ReplayFast.packedGroup 6 0x41369303005e2cac78483c105b100be00c90748003000403d402d80361edc316805b016900ae00186a10032000c02b80e701d2031c1db402780ba00fa011c2cd0cce149a010c69b0345004e331804e802317d4009400d86c60b12004c78704ca097c00193bd014e0f6c00492a723064b1492183750d9e00aa003c79d0021001600380a30032001400d87a50f3e0034349869b004601d42a8802d051e02840d280c5004208340cd80bb04b1008e003800d0d361a4c00c8003003a006c3d3848d00421544337804f02e60164190402180de1e7c00381ff0d361a4c00c80050036150c06281bd1bdd00360038019000600143d2879f001a183c031807100be154401782f4801b001c0518003003a006c3d2859d03e60084a348617015e21d4784800d00860272010c0a30256028c24d8019000a1e943d380210e3e14e40588098804300640018005003a1e440f9864d00de1e7c00381ff01461e9c2a880a906c20e5c02582d5078d001e0518019000a1e9c2a4854104ca001c2f1860f0c2e1a6c24d84ab013e0262003c7a50f4e1e7c0038693003a0064001805715e6016404f807e800f09942a480a30006006c34f8021005a126c031931f0632025c02b8c2901c2055403540058f4a1e7c01d8023000a01bc0518007008a008613280a30102009c2838aa8800f00ec01e80230d261a6c00d8075000a00640498551018a05cc003848b064a0082022c1fb093500160028023804600f634c86f300761e94363403b807619b4091403ba64612340228abb00de126424987a50f3e018c01d931f003a015c6148f8b26c201a41678085007a3162042c01d00321b040008af2807b0c9401e40458f4a1e7c0318ab3007719bc397801b0f3e1e9c02f84930a9212642a780450d92021401d800500e100ee3d3878700de02ac01d8173000e122c01f833709fe02945d440858c1e024c8af403ba4de497404290bf02e600ec107831705560a048db4085800e49bc92e94b90df100e60b9874103ce001a01acdef07f2001a018d469092a04aa003d16b000e45942498007012a4592003c00722961834018909b023e024401a8df522a600e48b340118f420042018c03122ca125c04a4031810a1c4415080070146452c24e916b099e130486b803122d1025604a849521350256003916d22d61afc2439167015a452a048c2b90586452a03ec57302f2147c2974077803e0b4a038c7b90f8e01f4471406d871e006403886110e02028c96a806c806f00dc05f401d80ee4c8c00e866d0d32124200ec01d00ee3cf200ec0770039023e00f821c80ef015c074808880b7184403b831880ab000c02a404b817a0a62023c3dd00bd00f600b8021889200f4001802301460b7405180970006007c4548020807b028c31f80031b961f8c00c8bcd04a6011c01e83c507e20f9400f8dcd1b261bac3088739122a22342238023011e01ec62280e7087211940258e8c807b011c05180190006372c150805b1b92009c6de809527ae36cc27a803d000e008c03d80e7076e22a4048403d80322f34505803c812b016c6e48019179a373c04a80031b96028c0138dbd0d5218fc3f18089011e36cc62284f511fe39aa02dc00300b6373c0648f0f188a023c01140c980322f3404ac3e30cde373202dc04700322f34505805b007b0f8c1e78dcd1b26196433287210079016e0018023008e18fc0018dcb00322f340498db300f613fc07383b70dd61c0c04a8dcc808f19bc00c8bcd1afe0f5c0018dcd00b63114049802280030004023404f8002013a05ec00101790276000809c803f000400f40438002010a035c00100d5004e0008012818f000412d40c5800205d2061c00103a502fe00086e081730004241403d800200f2058c00105690286000827681370004112408780021372041c00108190206000826e80fb00041224077800205da039c0010279018e0008086806f000401b40118002004202fc0010471016e3ef805a807f00fc114405b82a6421c1c5822300fa24bc68f403f8006028405c400b80b6002c01f405b80b645c40058005000600848b182b7229900b603781fa8017002c00280a30256002c002811101464274031914d000e1164306802d013600d402f915522e600e618a883a801700e48bb800b22ea1304031d46922e1002e01c8683001645c401684cd22c645e40778059139e453201cc0010de643648bb80bf099e13448b89179015e00e42498881048500b600b80a3213a00b48b9805f022245c48a6860d013500b601680170006008403b402d8002005c0018021014645c4350806322ea131c040802c80c7000400186a1003245dc26784cd21b245e47c58eb10b261e7c23b84e5090901161ee8594801301cc3b3400180020024141840b29e2124c000c001008a018c010845b1ce10116022863f0105018e022863f0edd0116000804508b60012022c063008a409a000c0cd0001018e0318045808a0354000845a808b03340224063887e0024a0f822f046e3f0400384430626401c6848403084e3f9c031815701ad011622d80d4807f01dc05c4001800202c2015c045007e00aa05fc43122ed02ce338802103e500a60148003017d022e21f863681031e9c8bc407b80de0c42039c07b09fe1202037c67900ad01b616b83fe80d301a4007866d0ced01a6007871080c31d841c1400f8d32))) (q (ReplayFast.packedGroup 4 0xc0308001001301bc003c1fb00a10016000801907fd00060018001000e002400280b7265e002c39e817b001a007400c800302e6076402c877906a200e41e8809906090036001800700ae4cbc004800528d20174034400b8006001c004800500021e843ce8079006d002621580078002183c051806f0032000c08882f9000e003c00487b70c5a003498f80870542025c03b804918521a74a7d80e9285205ec17f885d060e00540fd8173007e002c167848b09ea04b200ad27d2522432c01991c4801b003c00487bf0f6e000400380a30036183c0378019000619bc2a48743093e1c6c3908683078e00349b1808b02f60f4433082c924a1003e003860f0006052a004c003000e183c004801b0d3a07a405c8681008e0232004c001000e0024341800f092603dc013400f81d20492004c00700060092003c0050d26002401680068013028c037805718524d8407080e7000a02dc00786930126006c000860f0032000c39e862b07ba0d0445483df0db605540b9807d006a37bc7588067014e122c93584ff02bd001e051806f00ae30a49b080e101ce001434980930036000400c8003000e51a417f81730642196c181807702aa01340419523002a002401040018c1e028c037800300560014055808901261a4c00d8013005a001c1cf83970282) (q (ReplayFast.packedGroup 3 0x28c047806f000e001400d87a7016e007430a8001014601bc00181110eb207cc34f80790c9a01940bd800b090e51a44178f0906c60c240538053008200a2005c005000601943d380790c2a1a7c3ac871100de01b43ce841b003a1e8400080a3093600441f281d9004d001600186a100063dac002801b0182026a002c00308090006000860f0146000c00d80050016007c039800d0026124c059400d8002000c051800b003e030a005c49300020154002801b0f421e7437f80630a8e0222002c01b00060004005875707f60014036801907f201bc9c687a7003a028c55180230d261a0c0ec8031004d002e00080a3003e) (ReplayFast.packedGroup 0 0x5c00080a300060b7422440038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36222 : (runProg 6 (evenMask 217) (s36222,get4 s36222 0) p36222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h42 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,Z6470,(R u1 Z3 1)⟩,⟨Z697,(R Z4324 u87 87),Z7354,Z697⟩,⟨Z1447,(R (R Z5039 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2541,(R (R Z5559 u42 42) u106 106),Z2541,Z2541⟩⟩,⟨⟨Z162,Z3602,Z6672,Z162⟩,⟨Z889,(R (R Z4664 u42 42) u106 106),(R Z7702 u94 94),Z889⟩,⟨(R u100 Z1801 100),Z5187,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z5844 u42 42) u106 106),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3842,(R Z6935 u94 94),(R u15 Z318 15)⟩,⟨Z1081,Z4797,Z1081,Z1081⟩,⟨Z2045,Z5309,Z2045,Z2045⟩,⟨Z3002,Z6072,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4096 u42 42) u106 106),(R Z7145 u104 104),(R u15 Z519 15)⟩,⟨Z1304,Z4898,Z1304,Z1304⟩,⟨Z2356,(R Z5425 u87 87),Z2356,Z2356⟩,⟨(R u127 Z3165 127),Z6236,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,(R Z6512 u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R Z4368 u87 87),(R (R Z7437 u94 94) u104 104),(R u15 Z728 15)⟩,⟨Z1499,Z5072,Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z5586,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3651,(R Z6748 u82 82),(R u100 Z185 100)⟩,⟨Z970,Z4733,Z7745,Z970⟩,⟨Z1874,(R Z5208 u87 87),Z1874,Z1874⟩,⟨(R u118 (R Z2803 u102 102) 118),Z5939,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z375,Z3878,(R Z6984 u94 94),Z375⟩,⟨(R u32 (R u24 Z1187 24) 32),Z4818,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R Z2131 u106 106),Z5332,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6118,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,Z4170,(R Z7194 u82 82),Z579⟩,⟨Z1341,Z4924,Z1341,Z1341⟩,⟨(R Z2398 u102 102),(R (R Z5445 u87 87) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3214 118),Z6272,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z6556,(R u1 Z42 1)⟩,⟨(R u79 Z754 79),Z4460,Z7611,(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5093 u87 87) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,(R Z5791 u102 102),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z227 65),Z3719,Z6826,(R u65 Z227 65)⟩,⟨Z986,(R Z4753 u87 87),(R Z7822 u104 104),Z986⟩,⟨Z1925,Z5231,Z1925,Z1925⟩,⟨(R Z2880 u54 54),(R Z5988 u94 94),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3992 u87 87),(R Z7018 u104 104),(R u65 Z440 65)⟩,⟨Z1259,(R Z4840 u102 102),Z1259,Z1259⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5356 u42 42) u106 106),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3097 u44 44),Z6156,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4228 u42 42) u106 106),(R (R Z7239 u82 82) u94 94),(R u108 Z610 108)⟩,⟨Z1392,Z4951,Z1392,Z1392⟩,⟨(R Z2476 u44 44),(R Z5484 u87 87),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3254 127),Z6338,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,Z6608,(R u1 Z100 1)⟩,⟨(R u79 Z788 79),(R Z4608 u102 102),Z7649,(R u79 Z788 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5129 u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2686,(R Z5814 u102 102),Z2686,Z2686⟩⟩,⟨⟨Z276,Z3763,(R Z6901 u82 82),Z276⟩,⟨Z1043,Z4772,Z1043,Z1043⟩,⟨Z2002,(R Z5281 u102 102),Z2002,Z2002⟩,⟨(R u113 Z2953 113),Z6032,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z486,Z4032,Z7106,Z486⟩,⟨Z1287,Z4878,Z1287,Z1287⟩,⟨Z2314,(R (R Z5398 u42 42) u106 106),Z2314,Z2314⟩,⟨(R u108 Z3117 108),(R Z6196 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4280 u102 102),(R (R Z7275 u82 82) u104 104),(R u79 Z660 79)⟩,⟨(R u32 Z1412 32),Z4976,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2524 49),(R Z5505 u87 87),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z6428,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3352,Z6484,(R u1 Z7 1)⟩,⟨Z708,(R Z4340 u87 87),(R Z7370 u104 104),Z708⟩,⟨Z1455,Z5050,Z1455,Z1455⟩,⟨(R u49 Z2549 49),(R (R Z5567 u42 42) u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3616,Z6708,(R Z167 u36 36)⟩,⟨Z935,Z4684,(R Z7711 u94 94),Z935⟩,⟨(R u100 Z1847 100),Z5194,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2739 113),(R (R Z5849 u42 42) u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,Z6961,(R u79 Z335 79)⟩,⟨(R u24 Z1088 24),(R Z4801 u87 87),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2053 u36 36),(R Z5315 u87 87),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3013,Z6086,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z543 79),Z4122,(R Z7173 u82 82),(R u79 Z543 79)⟩,⟨Z1308,Z4902,Z1308,Z1308⟩,⟨Z2363,(R Z5429 u87 87),Z2363,Z2363⟩,⟨Z3183,Z6248,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,(R Z6524 u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z742 79),(R Z4386 u102 102),(R Z7470 u104 104),(R u79 Z742 79)⟩,⟨(R u32 Z1504 32),Z5076,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2610 49),(R (R Z5636 u42 42) u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3668,(R (R Z6757 u82 82) u104 104),Z194⟩,⟨Z974,Z4738,(R Z7751 u104 104),Z974⟩,⟨Z1885,(R (R (R Z5215 u42 42) u87 87) u106 106),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z5958,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3882,(R Z6991 u94 94),(R Z401 u104 104)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z4823,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2189,Z5337,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6126 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4180,(R Z7215 u82 82),(R Z589 u44 44)⟩,⟨(R Z1364 u31 31),Z4933,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5450 u87 87),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3226 u94 94),Z6284,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,Z6568,(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z4482,Z7631,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5099 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),(R Z5795 u102 102),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3737,(R Z6831 u94 94),(R u65 Z238 65)⟩,⟨Z990,(R Z4759 u102 102),Z990,Z990⟩,⟨Z1931,(R Z5238 u102 102),Z1931,Z1931⟩,⟨Z2912,Z5996,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z4000,(R Z7040 u82 82),(R u65 Z449 65)⟩,⟨Z1265,Z4845,Z1265,Z1265⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R (R Z5383 u42 42) u102 102) u106 106),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3105 108),Z6168,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4244,(R (R Z7244 u82 82) u94 94),(R u15 Z619 15)⟩,⟨Z1397,(R (R Z4957 u87 87) u102 102),Z1397,Z1397⟩,⟨(R u108 Z2492 108),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3258 127),Z6402,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,Z6626,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4624 u42 42) u106 106),Z7663,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1782,Z5137,Z1782,Z1782⟩,⟨(R u100 Z2690 100),(R (R Z5820 u42 42) u106 106),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z287,Z3773,(R Z6907 u82 82),Z287⟩,⟨Z1048,Z4780,Z1048,Z1048⟩,⟨(R Z2024 u104 104),Z5286,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,Z6040,Z2961,Z2961⟩⟩,⟨⟨Z497,Z4040,Z7110,Z497⟩,⟨Z1292,Z4882,Z1292,Z1292⟩,⟨Z2327,(R (R Z5402 u42 42) u106 106),Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z6204 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z678,(R (R Z4288 u42 42) u106 106),(R Z7291 u82 82),Z678⟩,⟨Z1428,(R (R Z4984 u42 42) u106 106),Z1428,Z1428⟩,⟨(R u113 Z2528 113),Z5509,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z6440,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3370,(R Z6496 u94 94),(R u1 Z15 1)⟩,⟨(R Z718 u94 94),(R Z4352 u87 87),(R Z7382 u104 104),(R Z718 u94 94)⟩,⟨(R Z1470 u31 31),Z5059,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2569 113),Z5573,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z175,Z3632,(R Z6720 u94 94),Z175⟩,⟨Z951,Z4706,(R (R Z7717 u94 94) u104 104),Z951⟩,⟨(R u100 Z1854 100),Z5200,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u118 Z2783 118),Z5864,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z353,Z3861,Z6972,Z353⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4807 u87 87),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2104 u42 42),(R Z5321 u87 87),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3017 u106 106),Z6098,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4132 u87 87),(R Z7180 u82 82),(R u79 Z555 79)⟩,⟨Z1324,(R Z4912 u102 102),Z1324,Z1324⟩,⟨(R Z2373 u42 42),(R Z5435 u87 87),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3198 u54 54),Z6256,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z6536,(R u65 Z34 65)⟩,⟨(R u79 Z746 79),Z4412,(R (R Z7581 u94 94) u104 104),(R u79 Z746 79)⟩,⟨(R u32 Z1512 32),Z5083,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2624 113),(R (R Z5689 u42 42) u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R Z6772 u104 104),(R u1 Z206 1)⟩,⟨Z978,(R (R Z4744 u42 42) u106 106),(R Z7778 u104 104),Z978⟩,⟨Z1894,(R Z5221 u87 87),Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z5966,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3974,Z6997,(R (R Z405 u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z4829 u102 102),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2212 u44 44),Z5344,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3073,Z6134,Z3073,Z3073⟩⟩,⟨⟨Z599,Z4190,(R Z7226 u82 82),Z599⟩,⟨Z1371,Z4938,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5473 u87 87) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),Z6302,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R Z6576 u104 104),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),Z4502,(R (R Z7636 u94 94) u104 104),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5103,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R (R (R Z5799 u42 42) u102 102) u106 106),Z2678,Z2678⟩⟩,⟨⟨Z262,Z3745,(R Z6868 u104 104),Z262⟩,⟨Z1016,Z4764,Z1016,Z1016⟩,⟨Z1939,(R Z5249 u102 102),Z1939,Z1939⟩,⟨(R u49 Z2929 49),Z6006,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z4004,(R Z7052 u82 82),Z459⟩,⟨Z1273,(R Z4868 u102 102),Z1273,Z1273⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5389 u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6176 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4256 u87 87),(R (R Z7250 u82 82) u104 104),(R u79 Z645 79)⟩,⟨(R u32 Z1401 32),(R Z4961 u87 87),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2511 49),(R Z5495 u87 87),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z6410,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R Z6640 u104 104),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4646,Z7682,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5164 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2695,Z5828,Z2695,Z2695⟩⟩,⟨⟨(R Z297 u102 102),Z3799,(R Z6913 u82 82),(R Z297 u102 102)⟩,⟨(R Z1071 u87 87),Z4785,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2029,(R (R Z5294 u42 42) u106 106),Z2029,Z2029⟩,⟨(R Z2986 u42 42),Z6054,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z507 u106 106),Z4048,(R Z7118 u94 94),(R Z507 u106 106)⟩,⟨Z1296,(R (R Z4886 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2343,Z5414,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6212 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4302,(R Z7332 u94 94),Z689⟩,⟨Z1435,(R (R (R Z5022 u42 42) u102 102) u106 106),Z1435,Z1435⟩,⟨(R u113 Z2532 113),(R (R Z5525 u42 42) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z6452 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R Z6506 u94 94) u104 104),(R u65 Z21 65)⟩,⟨(R Z722 u94 94),(R Z4360 u87 87),(R Z7427 u104 104),(R Z722 u94 94)⟩,⟨(R Z1494 u94 94),(R (R Z5066 u42 42) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2575 113),Z5578,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3641,(R Z6731 u82 82),(R u100 Z180 100)⟩,⟨(R Z965 u87 87),Z4716,(R Z7734 u104 104),(R Z965 u87 87)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5204,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u118 Z2794 118),Z5879,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u24 Z365 24),Z3868,Z6979,(R u24 Z365 24)⟩,⟨(R u24 Z1135 24),(R Z4812 u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2122,(R Z5326 u87 87),Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6106,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z565,(R Z4154 u102 102),(R Z7190 u82 82),Z565⟩,⟨(R Z1337 u94 94),Z4920,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2390,(R Z5439 u87 87),Z2390,Z2390⟩,⟨(R Z3202 u54 54),Z6264,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R Z6544 u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z750 79),Z4420,(R Z7590 u104 104),(R u79 Z750 79)⟩,⟨(R u32 Z1516 32),Z5087,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2635 113),Z5700,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z218,Z3701,Z6817,Z218⟩,⟨(R u24 Z982 24),Z4749,(R Z7799 u104 104),(R u24 Z982 24)⟩,⟨(R Z1919 u102 102),Z5227,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),Z5980,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3982,(R Z7009 u104 104),(R u1 Z424 1)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z4834,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 Z2223 108),Z5350,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3093,(R Z6142 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u108 Z606 108),Z4204,(R Z7234 u82 82),(R u108 Z606 108)⟩,⟨Z1382,(R (R Z4945 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2454,(R (R Z5479 u87 87) u102 102),Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z6318,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z6592,(R u1 Z89 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4593 u42 42) u102 102) u106 106),(R Z7642 u94 94),(R u15 Z767 15)⟩,⟨Z1712,Z5112,Z1712,Z1712⟩,⟨Z2682,(R Z5810 u102 102),Z2682,Z2682⟩⟩,⟨⟨Z269,Z3759,(R Z6890 u94 94),Z269⟩,⟨(R Z1020 u82 82),Z4768,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1983,Z5257,Z1983,Z1983⟩,⟨(R u113 Z2943 113),Z6020,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z482 u42 42),Z4020,(R Z7071 u94 94),(R Z482 u42 42)⟩,⟨Z1282,(R Z4873 u102 102),Z1282,Z1282⟩,⟨Z2302,Z5394,Z2302,Z2302⟩,⟨(R u108 Z3113 108),(R Z6188 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4264,(R (R Z7265 u82 82) u104 104),(R u79 Z656 79)⟩,⟨(R u32 Z1407 32),(R Z4965 u87 87),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2516 49),(R Z5501 u87 87),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6418,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z6660,(R u65 Z130 65)⟩,⟨Z885,(R (R Z4656 u42 42) u106 106),(R Z7693 u94 94),Z885⟩,⟨(R u100 Z1797 100),(R (R Z5174 u42 42) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2717 49),(R (R Z5838 u42 42) u106 106),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R Z6921 u94 94),(R u15 Z308 15)⟩,⟨Z1076,Z4791,Z1076,Z1076⟩,⟨Z2038,Z5303,Z2038,Z2038⟩,⟨(R Z2991 u42 42),Z6064,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z511 u106 106),Z4060,(R Z7124 u94 94),(R Z511 u106 106)⟩,⟨Z1300,Z4893,Z1300,Z1300⟩,⟨Z2348,(R Z5419 u87 87),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6224 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4312,(R Z7343 u94 94),Z693⟩,⟨(R Z1443 u96 96),(R (R Z5029 u42 42) u106 106),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2536 113),Z5531,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z6460,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,Z6478,(R u1 Z4 1)⟩,⟨Z702,(R (R Z4334 u87 87) u102 102),(R Z7355 u104 104),Z702⟩,⟨Z1452,(R (R Z5040 u42 42) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z5562,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3613,Z6692,(R Z163 u36 36)⟩,⟨Z917,(R (R Z4668 u42 42) u106 106),(R (R Z7705 u94 94) u104 104),Z917⟩,⟨Z1810,Z5189,Z1810,Z1810⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z5845 u42 42) u106 106),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3843,(R Z6939 u104 104),(R u15 Z320 15)⟩,⟨Z1082,Z4798,Z1082,Z1082⟩,⟨Z2046,Z5312,Z2046,Z2046⟩,⟨Z3004,(R Z6076 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z525 15),Z4112,(R Z7154 u104 104),(R u15 Z525 15)⟩,⟨Z1305,Z4899,Z1305,Z1305⟩,⟨Z2357,(R Z5426 u87 87),Z2357,Z2357⟩,⟨(R u127 Z3166 127),Z6242,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3418,(R Z6518 u94 94),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),Z4372,(R Z7440 u94 94),(R u15 Z731 15)⟩,⟨(R u32 Z1501 32),(R Z5073 u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2598 49),(R (R Z5591 u42 42) u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3661,(R Z6749 u82 82),(R u100 Z186 100)⟩,⟨(R u24 Z971 24),Z4735,Z7747,(R u24 Z971 24)⟩,⟨Z1875,(R Z5210 u87 87),Z1875,Z1875⟩,⟨(R u118 (R Z2804 u102 102) 118),Z5943,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z380,Z3879,(R (R Z6985 u94 94) u104 104),Z380⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z4819 u42 42) u106 106),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R Z2133 u106 106),(R (R Z5333 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6120,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z586,Z4172,(R (R Z7195 u82 82) u104 104),Z586⟩,⟨Z1343,(R Z4928 u102 102),Z1343,Z1343⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5446 u87 87),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3215,Z6278,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z6558,(R u1 Z43 1)⟩,⟨(R u79 Z755 79),Z4466,(R Z7614 u104 104),(R u79 Z755 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5094 u87 87),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2665,(R Z5792 u102 102),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3722,Z6828,(R u65 Z232 65)⟩,⟨(R u24 Z987 24),Z4754,(R Z7827 u104 104),(R u24 Z987 24)⟩,⟨Z1926,Z5232,Z1926,Z1926⟩,⟨(R u118 Z2886 118),Z5990,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3994,(R Z7019 u104 104),(R u65 Z441 65)⟩,⟨Z1260,Z4841,Z1260,Z1260⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5358,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3099,Z6158,Z3099,Z3099⟩⟩,⟨⟨(R u108 Z611 108),Z4234,(R (R Z7240 u82 82) u94 94),(R u108 Z611 108)⟩,⟨Z1393,(R Z4952 u87 87),Z1393,Z1393⟩,⟨(R Z2477 u44 44),(R Z5486 u87 87),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),Z6340,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,Z6616,(R u1 Z101 1)⟩,⟨(R u79 Z789 79),(R Z4610 u102 102),Z7651,(R u79 Z789 79)⟩,⟨(R Z1737 u42 42),(R (R Z5131 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u100 Z2687 100),(R (R Z5817 u42 42) u106 106),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z281,Z3764,(R Z6902 u82 82),Z281⟩,⟨Z1044,(R Z4775 u102 102),Z1044,Z1044⟩,⟨Z2003,(R Z5282 u102 102),Z2003,Z2003⟩,⟨(R u113 Z2955 113),(R Z6034 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z488,Z4034,(R Z7107 u94 94),Z488⟩,⟨Z1288,Z4879,Z1288,Z1288⟩,⟨Z2318,(R (R Z5399 u42 42) u106 106),Z2318,Z2318⟩,⟨Z3119,(R Z6198 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z669,Z4282,(R (R Z7277 u82 82) u104 104),Z669⟩,⟨(R u32 Z1413 32),Z4977,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2525 113),(R Z5506 u87 87),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6434,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3353,Z6490,(R u1 Z8 1)⟩,⟨Z710,(R (R (R Z4342 u42 42) u87 87) u106 106),Z7374,Z710⟩,⟨Z1456,Z5053,Z1456,Z1456⟩,⟨(R u49 Z2550 49),(R (R Z5568 u42 42) u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z172,Z3618,Z6713,Z172⟩,⟨Z939,Z4692,(R (R Z7712 u94 94) u104 104),Z939⟩,⟨(R u100 Z1848 100),Z5195,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2744 113),(R (R Z5850 u42 42) u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R Z6964 u104 104),(R u79 Z341 79)⟩,⟨(R u24 Z1090 24),(R (R Z4804 u87 87) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2083,(R (R Z5318 u87 87) u102 102),Z2083,Z2083⟩,⟨(R Z3014 u106 106),Z6088,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4126,(R Z7176 u82 82),(R u79 Z544 79)⟩,⟨Z1309,Z4903,Z1309,Z1309⟩,⟨Z2364,(R Z5430 u87 87),Z2364,Z2364⟩,⟨Z3184,(R Z6250 u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,(R Z6530 u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z743 79),Z4392,(R Z7567 u94 94),(R u79 Z743 79)⟩,⟨Z1507,(R Z5079 u102 102),Z1507,Z1507⟩,⟨(R u113 Z2621 113),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3680,(R Z6760 u82 82),(R u1 Z199 1)⟩,⟨(R u24 Z975 24),Z4739,(R Z7753 u104 104),(R u24 Z975 24)⟩,⟨Z1886,(R Z5218 u87 87),Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z5960,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3883,Z6993,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1194 24),Z4824,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2203,Z5338,Z2203,Z2203⟩,⟨(R u127 Z3063 127),(R Z6128 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4182,(R (R Z7216 u82 82) u94 94),(R Z590 u44 44)⟩,⟨(R Z1366 u31 31),Z4935,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5451 u87 87),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6290,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,Z6570,(R u65 Z63 65)⟩,⟨(R u15 Z760 15),(R (R Z4486 u42 42) u106 106),(R Z7633 u94 94),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5100 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R (R Z6832 u94 94) u104 104),(R u65 Z239 65)⟩,⟨Z1004,Z4760,Z1004,Z1004⟩,⟨Z1933,(R (R Z5240 u42 42) u106 106),Z1933,Z1933⟩,⟨(R u49 Z2914 49),Z5998,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4001,(R Z7041 u82 82),(R u65 Z450 65)⟩,⟨Z1267,Z4846,Z1267,Z1267⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5386 u102 102),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3106,(R Z6170 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z621 15),Z4248,(R (R Z7245 u82 82) u94 94),(R u15 Z621 15)⟩,⟨Z1398,(R Z4958 u87 87),Z1398,Z1398⟩,⟨(R u108 Z2493 108),(R (R (R Z5491 u42 42) u87 87) u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3259 127),Z6404,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3561,Z6628,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4632,(R Z7669 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,(R Z5157 u102 102),Z1783,Z1783⟩,⟨Z2691,(R (R Z5821 u42 42) u106 106),Z2691,Z2691⟩⟩,⟨⟨Z290,Z3774,(R Z6908 u82 82),Z290⟩,⟨Z1057,Z4782,Z1057,Z1057⟩,⟨(R Z2025 u104 104),Z5288,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z6042,Z2965,Z2965⟩⟩,⟨⟨Z499,Z4042,(R Z7111 u104 104),Z499⟩,⟨Z1293,(R (R Z4883 u42 42) u106 106),Z1293,Z1293⟩,⟨Z2328,Z5405,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R Z6206 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z683,Z4294,(R Z7296 u94 94),Z683⟩,⟨Z1429,Z4989,Z1429,Z1429⟩,⟨(R u113 Z2529 113),Z5517,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),Z6446,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z6498 u94 94),(R u1 Z18 1)⟩,⟨Z719,(R Z4354 u87 87),Z7392,Z719⟩,⟨(R Z1471 u31 31),Z5060,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2570 113),Z5574,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3633,Z6721,(R u100 Z177 100)⟩,⟨Z952,Z4708,(R Z7722 u94 94),Z952⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5201 u42 42) u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u118 Z2788 118),Z5865,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z354,Z3863,Z6974,Z354⟩,⟨(R u24 Z1130 24),(R Z4809 u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2107 u42 42),(R Z5323 u87 87),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,Z6100,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4134,(R (R Z7181 u82 82) u104 104),(R u79 Z556 79)⟩,⟨Z1330,Z4916,Z1330,Z1330⟩,⟨Z2377,(R (R (R Z5436 u42 42) u87 87) u106 106),Z2377,Z2377⟩,⟨(R Z3199 u54 54),Z6258,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z6538,Z35⟩,⟨(R u79 Z747 79),Z4414,(R Z7584 u94 94),(R u79 Z747 79)⟩,⟨(R u32 Z1513 32),Z5084,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2632 113),(R (R Z5690 u42 42) u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3688,Z6775,(R u1 Z207 1)⟩,⟨Z979,Z4746,Z7791,Z979⟩,⟨Z1896,Z5222,Z1896,Z1896⟩,⟨(R u127 Z2837 127),Z5968,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3976,Z6998,Z406⟩,⟨(R u24 Z1198 24),Z4830,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2214 u44 44),(R (R Z5345 u42 42) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3075,Z6136,Z3075,Z3075⟩⟩,⟨⟨(R u108 Z601 108),(R Z4194 u87 87),(R (R Z7227 u82 82) u94 94),(R u108 Z601 108)⟩,⟨Z1375,Z4939,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6306 u94 94),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z6580,(R u65 Z70 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4506,(R Z7637 u94 94),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z263,Z3746,Z6878,Z263⟩,⟨(R (R Z1017 u82 82) u88 88),Z4765,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1942,(R (R Z5251 u42 42) u106 106),Z1942,Z1942⟩,⟨(R u49 Z2930 49),Z6008,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z471,(R Z4014 u102 102),Z7056,Z471⟩,⟨Z1274,(R (R (R Z4869 u42 42) u102 102) u106 106),Z1274,Z1274⟩,⟨Z2295,(R (R Z5390 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3110,(R Z6182 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4258,(R Z7254 u82 82),(R u79 Z646 79)⟩,⟨Z1404,(R Z4962 u87 87),Z1404,Z1404⟩,⟨(R u49 Z2512 49),(R Z5496 u87 87),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3265 63),Z6412,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z6642 u104 104),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4648,(R Z7688 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),Z5166,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z5832,Z2700,Z2700⟩⟩,⟨⟨(R Z298 u102 102),Z3800,(R Z6914 u82 82),(R Z298 u102 102)⟩,⟨(R Z1072 u87 87),Z4786,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2032,(R (R Z5295 u42 42) u106 106),Z2032,Z2032⟩,⟨Z2987,Z6056,Z2987,Z2987⟩⟩,⟨⟨(R Z508 u106 106),Z4050,(R Z7119 u94 94),(R Z508 u106 106)⟩,⟨Z1297,(R (R Z4887 u42 42) u106 106),Z1297,Z1297⟩,⟨Z2344,Z5415,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6218 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,Z4306,Z7333,Z690⟩,⟨Z1440,(R Z5024 u102 102),Z1440,Z1440⟩,⟨(R u113 Z2533 113),Z5528,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u96 96),Z6454,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R (R Z6507 u94 94) u104 104),(R u65 Z22 65)⟩,⟨(R Z723 u94 94),(R Z4362 u87 87),(R Z7434 u94 94),(R Z723 u94 94)⟩,⟨(R Z1495 u94 94),Z5069,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2594,Z5582,Z2594,Z2594⟩⟩,⟨⟨Z181,Z3642,Z6736,Z181⟩,⟨(R Z966 u87 87),Z4720,(R Z7741 u104 104),(R Z966 u87 87)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5205,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u118 Z2797 118),Z5907,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z366,Z3873,Z6981,Z366⟩,⟨(R Z1155 u31 31),Z4813,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2125,Z5327,Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z6108,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z567,Z4158,(R (R Z7191 u82 82) u94 94),Z567⟩,⟨(R Z1338 u82 82),Z4921,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5440 u87 87),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3203 u54 54),(R Z6266 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,Z6546,(R u1 Z39 1)⟩,⟨(R u79 Z751 79),Z4422,Z7596,(R u79 Z751 79)⟩,⟨Z1519,(R Z5088 u87 87),Z1519,Z1519⟩,⟨(R u113 Z2636 113),Z5704,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,(R Z6818 u94 94),(R u65 Z221 65)⟩,⟨(R u24 Z983 24),Z4750,(R Z7800 u104 104),(R u24 Z983 24)⟩,⟨(R Z1920 u102 102),(R (R Z5228 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2855 u87 87),Z5982,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u1 Z426 1),Z3984,Z7012,(R u1 Z426 1)⟩,⟨(R u24 Z1205 24),Z4835,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 Z2224 108),Z5351,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),(R Z6144 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4206,(R Z7235 u82 82),(R u108 Z607 108)⟩,⟨Z1388,Z4948,Z1388,Z1388⟩,⟨Z2468,(R (R Z5480 u87 87) u102 102),Z2468,Z2468⟩,⟨(R u127 Z3251 127),Z6326,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,Z6598,(R u1 Z90 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z4594 u42 42) u102 102) u106 106),Z7644,(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5113,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u100 Z2683 100),(R Z5811 u102 102),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z270,Z3760,Z6891,Z270⟩,⟨(R Z1021 u88 88),(R Z4769 u87 87),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1984,(R Z5277 u102 102),Z1984,Z1984⟩,⟨(R u113 Z2946 113),Z6026,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4022 u42 42) u106 106),(R Z7075 u104 104),(R Z483 u42 42)⟩,⟨Z1283,(R Z4874 u102 102),Z1283,Z1283⟩,⟨Z2303,Z5395,Z2303,Z2303⟩,⟨(R u108 Z3114 108),(R (R Z6190 u82 82) u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4266,(R Z7269 u82 82),(R u79 Z657 79)⟩,⟨Z1408,Z4966,Z1408,Z1408⟩,⟨(R u49 Z2517 49),(R Z5502 u87 87),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3269 63),Z6420,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z6662,Z139⟩,⟨Z886,(R (R Z4657 u42 42) u106 106),(R Z7696 u94 94),Z886⟩,⟨(R u100 Z1798 100),(R (R Z5175 u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2719 49),(R (R Z5839 u42 42) u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3829,Z6922,(R u15 Z309 15)⟩,⟨(R u24 Z1077 24),(R (R Z4792 u42 42) u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2039,Z5305,Z2039,Z2039⟩,⟨Z2992,Z6066,Z2992,Z2992⟩⟩,⟨⟨Z512,(R Z4062 u87 87),(R Z7127 u94 94),Z512⟩,⟨Z1301,Z4895,Z1301,Z1301⟩,⟨Z2350,(R (R Z5422 u87 87) u102 102),Z2350,Z2350⟩,⟨(R u127 Z3162 127),(R Z6230 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R Z4316 u87 87),(R Z7345 u94 94),Z694⟩,⟨Z1444,(R (R Z5036 u42 42) u106 106),Z1444,Z1444⟩,⟨(R u113 Z2537 113),(R (R (R Z5552 u42 42) u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z6464,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z6480,(R u1 Z5 1)⟩,⟨Z704,(R (R Z4336 u87 87) u102 102),Z7359,Z704⟩,⟨Z1453,Z5047,Z1453,Z1453⟩,⟨(R u49 Z2544 49),Z5563,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3614,Z6700,(R Z164 u36 36)⟩,⟨Z922,(R (R Z4672 u42 42) u106 106),(R Z7708 u94 94),Z922⟩,⟨Z1817,Z5191,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z5847 u42 42) u106 106),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,Z6942,(R u79 Z328 79)⟩,⟨Z1084,(R Z4799 u87 87),Z1084,Z1084⟩,⟨Z2050,(R Z5313 u87 87),Z2050,Z2050⟩,⟨Z3006,Z6078,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z531 15),Z4116,(R Z7155 u104 104),(R u15 Z531 15)⟩,⟨Z1306,Z4900,Z1306,Z1306⟩,⟨Z2358,(R Z5427 u87 87),Z2358,Z2358⟩,⟨Z3175,Z6244,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R Z6520 u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z735 15),Z4374,(R Z7441 u94 94),(R u15 Z735 15)⟩,⟨(R u32 Z1502 32),Z5074,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2606 49),(R Z5623 u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3663,(R Z6752 u82 82),(R u100 Z187 100)⟩,⟨Z972,(R Z4736 u87 87),(R Z7748 u104 104),Z972⟩,⟨Z1879,(R (R Z5213 u87 87) u102 102),Z1879,Z1879⟩,⟨(R u118 (R Z2805 u102 102) 118),Z5954,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z390,Z3880,(R Z6988 u94 94),Z390⟩,⟨(R u32 (R u24 Z1191 24) 32),Z4821,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2134 u106 106),Z5335,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6122,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4176,(R Z7198 u82 82),(R Z587 u44 44)⟩,⟨Z1355,(R (R Z4930 u42 42) u106 106),Z1355,Z1355⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R (R Z5447 u42 42) u87 87) u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u118 Z3217 118),Z6280,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z6560,(R u1 Z44 1)⟩,⟨(R u79 Z757 79),Z4468,(R Z7617 u104 104),(R u79 Z757 79)⟩,⟨(R u32 (R u24 Z1621 24) 32),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R Z2668 u36 36),(R Z5793 u102 102),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z6829 u94 94),(R u65 Z233 65)⟩,⟨(R u24 Z988 24),Z4755,(R Z7829 u104 104),(R u24 Z988 24)⟩,⟨Z1928,Z5233,Z1928,Z1928⟩,⟨(R u118 Z2896 118),Z5992,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3996,(R Z7021 u104 104),(R u65 Z446 65)⟩,⟨Z1262,(R (R Z4842 u42 42) u106 106),Z1262,Z1262⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5362,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3100 108),Z6160,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z612,Z4238,(R (R (R Z7241 u82 82) u94 94) u104 104),Z612⟩,⟨Z1394,(R Z4953 u87 87),Z1394,Z1394⟩,⟨Z2478,(R Z5487 u87 87),Z2478,Z2478⟩,⟨(R u127 Z3256 127),Z6346,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3555,Z6618,(R u1 Z103 1)⟩,⟨(R u79 Z793 79),(R Z4620 u102 102),Z7656,(R u79 Z793 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5134,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2688,(R (R Z5818 u42 42) u106 106),Z2688,Z2688⟩⟩,⟨⟨Z284,Z3765,(R Z6905 u82 82),Z284⟩,⟨Z1045,Z4776,Z1045,Z1045⟩,⟨Z2015,(R Z5283 u102 102),Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6036 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z491,Z4036,Z7108,Z491⟩,⟨Z1289,Z4880,Z1289,Z1289⟩,⟨Z2319,(R (R Z5400 u42 42) u106 106),Z2319,Z2319⟩,⟨Z3124,(R Z6200 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z671,Z4284,(R Z7287 u82 82),Z671⟩,⟨Z1422,(R Z4982 u102 102),Z1422,Z1422⟩,⟨(R u113 Z2526 113),(R Z5507 u87 87),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6436,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z6492,(R u1 Z9 1)⟩,⟨Z712,(R (R (R Z4344 u42 42) u87 87) u106 106),(R Z7379 u104 104),Z712⟩,⟨Z1464,Z5057,Z1464,Z1464⟩,⟨(R u49 Z2551 49),(R (R Z5569 u42 42) u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z173,Z3619,(R Z6714 u82 82),Z173⟩,⟨Z940,Z4696,(R (R Z7714 u94 94) u104 104),Z940⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5196,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2745 113),(R (R Z5851 u42 42) u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3858,Z6970,(R u79 Z344 79)⟩,⟨Z1093,(R Z4805 u87 87),Z1093,Z1093⟩,⟨Z2095,(R Z5319 u87 87),Z2095,Z2095⟩,⟨(R Z3015 u106 106),Z6090,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4128,(R (R Z7177 u82 82) u94 94),(R u79 Z550 79)⟩,⟨Z1317,Z4905,Z1317,Z1317⟩,⟨Z2368,(R Z5431 u87 87),Z2368,Z2368⟩,⟨Z3189,(R Z6252 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,(R Z6532 u94 94),(R u65 Z31 65)⟩,⟨(R u79 Z744 79),(R (R Z4396 u42 42) u106 106),(R Z7571 u104 104),(R u79 Z744 79)⟩,⟨Z1510,Z5080,Z1510,Z1510⟩,⟨(R u113 Z2622 113),(R Z5679 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,(R Z6761 u82 82),(R u1 Z200 1)⟩,⟨(R u24 Z976 24),(R Z4742 u102 102),Z7767,(R u24 Z976 24)⟩,⟨Z1887,(R Z5219 u87 87),Z1887,Z1887⟩,⟨(R u63 Z2820 63),(R Z5962 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3885,(R Z6994 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1195 24),Z4825,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2204,Z5339,Z2204,Z2204⟩,⟨Z3068,Z6130,Z3068,Z3068⟩⟩,⟨⟨(R Z591 u44 44),Z4186,(R (R Z7220 u82 82) u104 104),(R Z591 u44 44)⟩,⟨Z1369,Z4936,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5452 u87 87),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z6292,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z6572,(R u65 Z65 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z4488 u42 42) u106 106),(R Z7634 u94 94),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5101 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),(R (R (R Z5797 u42 42) u102 102) u106 106),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z247,Z3739,(R Z6835 u94 94),Z247⟩,⟨Z1005,(R (R Z4761 u42 42) u106 106),Z1005,Z1005⟩,⟨Z1935,Z5243,Z1935,Z1935⟩,⟨(R u49 Z2920 49),Z6000,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R (R Z7042 u82 82) u94 94),(R u65 Z452 65)⟩,⟨Z1268,Z4847,Z1268,Z1268⟩,⟨(R u108 Z2287 108),(R Z5387 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3107 108),(R Z6172 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4250,(R (R Z7247 u82 82) u94 94),(R u15 Z622 15)⟩,⟨(R u32 Z1399 32),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2504 u104 104),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3260 127),(R Z6406 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R Z6632 u104 104),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4636,(R Z7670 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1785,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1785,Z1785⟩,⟨(R u100 Z2692 100),(R (R Z5822 u42 42) u106 106),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3793,(R Z6909 u82 82),(R Z295 u102 102)⟩,⟨Z1058,Z4783,Z1058,Z1058⟩,⟨(R Z2027 u104 104),Z5289,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,Z6050,Z2976,Z2976⟩⟩,⟨⟨Z502,Z4044,Z7115,Z502⟩,⟨Z1294,(R (R Z4884 u42 42) u106 106),Z1294,Z1294⟩,⟨Z2331,Z5412,Z2331,Z2331⟩,⟨(R u63 Z3138 63),(R (R Z6208 u82 82) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z686,Z4296,(R Z7321 u94 94),Z686⟩,⟨Z1430,(R (R Z4995 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u113 Z2530 113),Z5518,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z6448,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R Z6500 u94 94),(R u65 Z19 65)⟩,⟨(R Z720 u94 94),(R Z4356 u87 87),(R Z7412 u94 94),(R Z720 u94 94)⟩,⟨Z1490,Z5061,Z1490,Z1490⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5575,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z178,Z3637,Z6727,Z178⟩,⟨Z963,Z4710,(R Z7727 u94 94),Z963⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5202,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u118 Z2790 118),Z5869,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u24 Z359 24),Z3864,(R Z6975 u104 104),(R u24 Z359 24)⟩,⟨(R u24 Z1132 24),(R Z4810 u87 87),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2108 u42 42),(R Z5324 u87 87),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6102 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4138,(R Z7184 u82 82),(R u79 Z557 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4917,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2378,(R Z5437 u87 87),Z2378,Z2378⟩,⟨Z3200,Z6260,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,Z6540,(R u1 Z36 1)⟩,⟨(R u79 Z748 79),Z4416,(R Z7587 u94 94),(R u79 Z748 79)⟩,⟨(R u32 Z1514 32),Z5085,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2633 113),(R (R Z5691 u42 42) u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3690,Z6776,(R u1 Z212 1)⟩,⟨Z980,Z4747,Z7793,Z980⟩,⟨Z1912,Z5223,Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z5970,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3978,Z7001,(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z4831 u42 42) u106 106),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u108 Z2217 108),Z5347,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,Z6138,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z604 108),(R Z4196 u87 87),(R Z7228 u82 82),(R u108 Z604 108)⟩,⟨Z1376,(R Z4943 u102 102),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5477 u87 87) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6310,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3505,Z6588,(R Z87 u82 82)⟩,⟨(R u15 Z765 15),Z4510,(R Z7639 u94 94),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5108 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2680,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2680,Z2680⟩⟩,⟨⟨Z267,Z3756,(R Z6884 u82 82),Z267⟩,⟨(R (R Z1018 u82 82) u88 88),Z4766,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1977,Z5254,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6016,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z480,(R Z4016 u102 102),(R Z7057 u94 94),Z480⟩,⟨Z1277,(R Z4871 u102 102),Z1277,Z1277⟩,⟨Z2300,Z5392,Z2300,Z2300⟩,⟨(R u108 Z3111 108),(R Z6184 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4260,(R Z7256 u82 82),(R u79 Z647 79)⟩,⟨(R u32 Z1405 32),(R Z4963 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2514 49),(R Z5498 u87 87),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),Z6414,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R Z6644 u104 104),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4652 u42 42) u106 106),(R Z7689 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5172 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2712 49),Z5833,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3805,(R Z6916 u82 82),(R Z299 u102 102)⟩,⟨Z1074,Z4787,Z1074,Z1074⟩,⟨Z2033,(R (R Z5296 u42 42) u106 106),Z2033,Z2033⟩,⟨(R Z2989 u42 42),(R Z6060 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z509 u106 106),Z4056,(R Z7120 u94 94),(R Z509 u106 106)⟩,⟨Z1298,(R (R Z4888 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2345,Z5417,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6220 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,Z4308,(R Z7336 u104 104),Z691⟩,⟨(R Z1441 u96 96),(R Z5027 u102 102),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u113 Z2534 113),Z5529,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z6456,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R (R Z6508 u94 94) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z726 15),(R Z4364 u87 87),(R Z7435 u94 94),(R u15 Z726 15)⟩,⟨(R Z1496 u94 94),Z5070,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2595 49),Z5583,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3644,(R Z6737 u94 94),(R u100 Z183 100)⟩,⟨Z967,Z4724,Z7742,Z967⟩,⟨Z1871,Z5206,Z1871,Z1871⟩,⟨(R u118 (R Z2800 u102 102) 118),Z5915,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u24 Z369 24),Z3874,(R Z6982 u94 94),(R u24 Z369 24)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z4814,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2128,Z5328,Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6110,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z568,Z4160,(R Z7192 u82 82),Z568⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4922 u87 87),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5441 u87 87),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u118 Z3208 118),(R Z6268 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,Z6548,(R u1 Z40 1)⟩,⟨(R u79 Z752 79),Z4440,Z7604,(R u79 Z752 79)⟩,⟨Z1525,(R Z5089 u87 87),Z1525,Z1525⟩,⟨Z2645,Z5706,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3706,Z6819,(R u65 Z225 65)⟩,⟨Z984,Z4751,(R Z7802 u104 104),Z984⟩,⟨(R Z1922 u102 102),Z5229,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z5984,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3986,Z7013,(R u65 Z434 65)⟩,⟨Z1235,Z4836,Z1235,Z1235⟩,⟨(R u108 Z2225 108),(R Z5354 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3095 u44 44),Z6146,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z608,Z4208,(R Z7237 u82 82),Z608⟩,⟨Z1389,Z4949,Z1389,Z1389⟩,⟨Z2469,(R (R (R Z5481 u42 42) u87 87) u106 106),Z2469,Z2469⟩,⟨(R u127 Z3252 127),Z6334,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,Z6600,(R u1 Z91 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4596 u42 42) u102 102) u106 106),(R Z7645 u104 104),(R u79 Z785 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5114,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2684,(R Z5812 u102 102),Z2684,Z2684⟩⟩,⟨⟨Z272,Z3761,Z6892,Z272⟩,⟨(R (R Z1022 u82 82) u88 88),Z4770,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1989,(R (R (R Z5278 u42 42) u102 102) u106 106),Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z6028,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4024 u42 42) u106 106),(R Z7096 u94 94),(R Z484 u42 42)⟩,⟨Z1285,(R Z4875 u102 102),Z1285,Z1285⟩,⟨Z2304,Z5396,Z2304,Z2304⟩,⟨Z3115,(R (R Z6192 u82 82) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),Z4268,(R (R Z7272 u82 82) u104 104),(R u79 Z658 79)⟩,⟨Z1410,Z4971,Z1410,Z1410⟩,⟨(R u49 Z2518 49),(R Z5503 u87 87),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z6424 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z6664,Z141⟩,⟨Z887,(R (R Z4660 u42 42) u106 106),(R (R Z7698 u94 94) u104 104),Z887⟩,⟨(R u100 Z1799 100),(R (R Z5177 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2724 u54 54),(R (R Z5842 u42 42) u106 106),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u15 Z314 15),Z3830,Z6924,(R u15 Z314 15)⟩,⟨(R u24 Z1078 24),Z4795,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2040,Z5307,Z2040,Z2040⟩,⟨Z2995,Z6068,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z517 15),(R Z4064 u87 87),(R Z7130 u104 104),(R u15 Z517 15)⟩,⟨Z1302,Z4896,Z1302,Z1302⟩,⟨Z2351,(R Z5423 u87 87),Z2351,Z2351⟩,⟨(R u127 Z3163 127),(R Z6232 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4320 u87 87),(R (R Z7346 u94 94) u104 104),Z695⟩,⟨(R Z1445 u96 96),(R (R Z5037 u42 42) u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2538 113),(R Z5557 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z6466 u104 104),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,Z6482,(R u1 Z6 1)⟩,⟨Z706,(R Z4338 u87 87),(R Z7363 u104 104),Z706⟩,⟨Z1454,Z5049,Z1454,Z1454⟩,⟨(R u49 Z2545 49),Z5564,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3615,Z6706,(R Z165 u36 36)⟩,⟨Z934,Z4676,(R Z7709 u94 94),Z934⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5193 u87 87),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2738 113),(R (R Z5848 u42 42) u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R Z6960 u94 94),(R u79 Z331 79)⟩,⟨(R u24 Z1087 24),(R Z4800 u87 87),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2051 u36 36),(R Z5314 u87 87),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z3012 u106 106),Z6080,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4118,(R Z7157 u104 104),(R u79 Z539 79)⟩,⟨Z1307,Z4901,Z1307,Z1307⟩,⟨Z2362,(R Z5428 u87 87),Z2362,Z2362⟩,⟨Z3177,Z6246,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3432,(R Z6522 u94 94),(R u65 Z28 65)⟩,⟨(R (R u15 Z741 15) u31 31),Z4376,(R Z7443 u94 94),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1503 32),Z5075,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2608 49),(R (R Z5625 u42 42) u106 106),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z188,Z3666,(R (R Z6753 u82 82) u94 94),Z188⟩,⟨Z973,Z4737,(R Z7750 u104 104),Z973⟩,⟨Z1880,(R Z5214 u87 87),Z1880,Z1880⟩,⟨Z2806,Z5956,Z2806,Z2806⟩⟩,⟨⟨(R Z400 u88 88),Z3881,(R Z6989 u94 94),(R Z400 u88 88)⟩,⟨(R u24 Z1192 24),Z4822,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2135,Z5336,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6124,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4178,(R Z7199 u82 82),(R Z588 u44 44)⟩,⟨Z1356,Z4932,Z1356,Z1356⟩,⟨Z2401,(R Z5448 u87 87),Z2401,Z2401⟩,⟨(R u118 Z3220 118),Z6282,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z6566,(R u1 Z45 1)⟩,⟨Z758,(R Z4478 u102 102),Z7629,Z758⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5098 u87 87),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2669,(R Z5794 u102 102),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R Z6830 u94 94),(R u65 Z237 65)⟩,⟨(R u24 Z989 24),Z4756,(R Z7831 u104 104),(R u24 Z989 24)⟩,⟨Z1929,Z5234,Z1929,Z1929⟩,⟨(R (R Z2910 u88 88) u104 104),Z5994,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3998,Z7031,(R u65 Z447 65)⟩,⟨Z1264,Z4843,Z1264,Z1264⟩,⟨(R u108 Z2278 108),(R Z5382 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3101,Z6166,Z3101,Z3101⟩⟩,⟨⟨Z618,Z4240,(R (R Z7242 u82 82) u94 94),Z618⟩,⟨(R u32 Z1395 32),(R Z4954 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2479 u44 44),(R (R (R Z5489 u42 42) u87 87) u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3257 127),Z6348,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,Z6620,(R u1 Z104 1)⟩,⟨(R Z810 u96 96),(R (R Z4621 u42 42) u106 106),(R Z7660 u104 104),(R Z810 u96 96)⟩,⟨Z1765,Z5135,Z1765,Z1765⟩,⟨(R u100 Z2689 100),(R (R Z5819 u42 42) u106 106),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z285,Z3767,(R (R Z6906 u82 82) u94 94),Z285⟩,⟨Z1046,(R (R Z4777 u42 42) u106 106),Z1046,Z1046⟩,⟨Z2022,(R Z5284 u102 102),Z2022,Z2022⟩,⟨(R u113 Z2958 113),Z6038,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z496,Z4038,Z7109,Z496⟩,⟨Z1290,Z4881,Z1290,Z1290⟩,⟨Z2326,(R (R Z5401 u42 42) u106 106),Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R Z6202 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z677,(R (R Z4286 u42 42) u106 106),(R Z7289 u82 82),Z677⟩,⟨Z1424,Z4983,Z1424,Z1424⟩,⟨(R u113 Z2527 113),(R Z5508 u87 87),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z6438,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R Z6494 u94 94),(R u1 Z12 1)⟩,⟨Z715,(R Z4348 u87 87),(R Z7380 u104 104),Z715⟩,⟨Z1465,(R Z5058 u87 87),Z1465,Z1465⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z5571 u42 42) u106 106),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u100 Z174 100),Z3620,Z6719,(R u100 Z174 100)⟩,⟨Z941,Z4700,(R (R Z7715 u94 94) u104 104),Z941⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5199 u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u118 Z2781 118),Z5853,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z349 u87 87),Z3860,(R Z6971 u94 94),(R Z349 u87 87)⟩,⟨(R u118 Z1112 118),(R (R (R Z4806 u42 42) u87 87) u106 106),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2096,(R (R (R Z5320 u42 42) u87 87) u106 106),Z2096,Z2096⟩,⟨(R Z3016 u106 106),Z6092,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4130 u87 87),(R Z7178 u82 82),(R u79 Z551 79)⟩,⟨Z1318,(R Z4906 u87 87),Z1318,Z1318⟩,⟨(R Z2369 u42 42),(R (R Z5434 u87 87) u102 102),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3196,Z6254,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z6534,(R u65 Z32 65)⟩,⟨(R u79 Z745 79),Z4402,Z7577,(R u79 Z745 79)⟩,⟨(R u32 Z1511 32),(R (R Z5081 u42 42) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2623 113),(R (R Z5688 u42 42) u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,Z6767,(R u1 Z201 1)⟩,⟨(R u24 Z977 24),Z4743,(R Z7769 u104 104),(R u24 Z977 24)⟩,⟨Z1893,(R Z5220 u87 87),Z1893,Z1893⟩,⟨(R u63 Z2826 63),(R Z5964 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3886,Z6995,(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z4826,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R Z2210 u44 44),(R Z5343 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3071,Z6132,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z595 108),Z4188,(R Z7223 u82 82),(R u108 Z595 108)⟩,⟨Z1370,(R Z4937 u87 87),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5453 u87 87),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z6298,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R Z6574 u104 104),(R u65 Z66 65)⟩,⟨(R u15 Z762 15),Z4498,(R Z7635 u94 94),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5102,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),(R (R (R Z5798 u42 42) u102 102) u106 106),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z251,Z3741,(R Z6865 u104 104),Z251⟩,⟨Z1006,Z4762,Z1006,Z1006⟩,⟨Z1937,Z5245,Z1937,Z1937⟩,⟨(R u49 Z2921 49),(R Z6002 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z4003,(R (R Z7046 u82 82) u104 104),Z455⟩,⟨Z1271,Z4848,Z1271,Z1271⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5388 u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3108,(R Z6174 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),(R Z4254 u87 87),(R Z7249 u82 82),(R u15 Z634 15)⟩,⟨(R u32 Z1400 32),(R Z4960 u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2509 49),(R (R (R Z5493 u42 42) u87 87) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z6408 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z6638 u104 104),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4640,(R Z7672 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5160 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2693 100),Z5824,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z296 u102 102),Z3794,(R (R Z6910 u82 82) u104 104),(R Z296 u102 102)⟩,⟨(R Z1070 u87 87),(R Z4784 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2028 u104 104),Z5290,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,Z6052,Z2978,Z2978⟩⟩,⟨⟨Z506,Z4046,Z7117,Z506⟩,⟨Z1295,(R (R Z4885 u42 42) u106 106),Z1295,Z1295⟩,⟨Z2342,Z5413,Z2342,Z2342⟩,⟨(R u63 Z3139 63),(R Z6210 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z688,Z4298,Z7331,Z688⟩,⟨Z1434,(R Z5021 u102 102),Z1434,Z1434⟩,⟨(R u113 Z2531 113),Z5519,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R Z6450 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z6504 u94 94),(R u65 Z20 65)⟩,⟨(R Z721 u94 94),(R Z4358 u87 87),(R Z7423 u94 94),(R Z721 u94 94)⟩,⟨Z1491,(R Z5064 u102 102),Z1491,Z1491⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5577,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z179,Z3639,Z6730,Z179⟩,⟨(R Z964 u87 87),Z4712,(R Z7729 u94 94),(R Z964 u87 87)⟩,⟨(R u100 Z1860 100),Z5203,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u118 Z2792 118),Z5870,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z364,Z3866,Z6978,Z364⟩,⟨(R u24 Z1133 24),(R Z4811 u87 87),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2121,(R Z5325 u87 87),Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6104 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z562,Z4142,(R Z7185 u82 82),Z562⟩,⟨(R (R Z1336 u82 82) u94 94),Z4918,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2384,(R Z5438 u87 87),Z2384,Z2384⟩,⟨(R Z3201 u54 54),Z6262,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R Z6542 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z749 79),Z4418,Z7589,(R u79 Z749 79)⟩,⟨(R u32 Z1515 32),Z5086,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2634 113),(R (R Z5692 u42 42) u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,(R Z6782 u94 94),(R u1 Z213 1)⟩,⟨(R u24 Z981 24),Z4748,(R Z7797 u104 104),(R u24 Z981 24)⟩,⟨(R Z1918 u102 102),(R Z5226 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z5978,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3980,(R Z7002 u104 104),(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z4832,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u108 Z2218 108),Z5349,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,Z6140,Z3086,Z3086⟩⟩,⟨⟨Z605,Z4200,(R (R Z7231 u82 82) u104 104),Z605⟩,⟨Z1381,Z4944,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5478 u87 87) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6316,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z6590,Z88⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4592 u102 102),(R Z7640 u94 94),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5111,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),(R Z5807 u102 102),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z268,Z3758,Z6889,Z268⟩,⟨(R (R Z1019 u82 82) u88 88),Z4767,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1978,Z5255,Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z6018,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4018,(R Z7061 u104 104),(R Z481 u42 42)⟩,⟨Z1280,(R Z4872 u102 102),Z1280,Z1280⟩,⟨Z2301,Z5393,Z2301,Z2301⟩,⟨Z3112,(R Z6186 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),Z4262,(R Z7261 u82 82),(R u79 Z648 79)⟩,⟨(R u32 Z1406 32),(R Z4964 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2515 49),(R Z5499 u87 87),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),Z6416,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z6652 u104 104),(R u65 Z129 65)⟩,⟨Z875,(R (R Z4653 u42 42) u106 106),(R (R Z7690 u94 94) u104 104),Z875⟩,⟨(R u100 Z1796 100),(R (R Z5173 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2713 49),Z5835,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z300,Z3809,Z6920,Z300⟩,⟨(R Z1075 u87 87),(R Z4790 u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2034,(R (R Z5297 u42 42) u106 106),Z2034,Z2034⟩,⟨(R Z2990 u42 42),Z6062,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z510 u106 106),Z4058,(R (R Z7121 u94 94) u104 104),(R Z510 u106 106)⟩,⟨Z1299,Z4891,Z1299,Z1299⟩,⟨Z2347,(R Z5418 u87 87),Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6222 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,Z4310,Z7340,Z692⟩,⟨(R Z1442 u96 96),(R Z5028 u102 102),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u113 Z2535 113),Z5530,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z6458,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R Z6510 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z727 15),(R Z4366 u87 87),(R Z7436 u94 94),(R u15 Z727 15)⟩,⟨(R Z1497 u94 94),Z5071,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2596 49),Z5584,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z184,Z3649,(R Z6741 u104 104),Z184⟩,⟨(R Z969 u87 87),Z4730,Z7744,(R Z969 u87 87)⟩,⟨Z1873,Z5207,Z1873,Z1873⟩,⟨(R u118 (R Z2802 u102 102) 118),Z5931,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u24 Z372 24),Z3875,(R Z6983 u94 94),(R u24 Z372 24)⟩,⟨(R u24 Z1185 24),(R Z4817 u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2130 u106 106),(R Z5331 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6112,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z576,(R (R Z4164 u42 42) u106 106),(R Z7193 u82 82),Z576⟩,⟨(R (R Z1340 u82 82) u94 94),Z4923,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2397 u106 106),(R Z5442 u87 87),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u118 Z3211 118),Z6270,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z6554,(R u1 Z41 1)⟩,⟨(R u79 Z753 79),(R (R Z4444 u42 42) u106 106),(R Z7605 u104 104),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5090 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z6822 u104 104),(R u65 Z226 65)⟩,⟨Z985,Z4752,(R Z7819 u104 104),Z985⟩,⟨Z1923,Z5230,Z1923,Z1923⟩,⟨(R u24 Z2878 24),(R Z5986 u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3988,(R Z7016 u104 104),(R u65 Z437 65)⟩,⟨Z1236,Z4837,Z1236,Z1236⟩,⟨Z2241,Z5355,Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z6148,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),Z4224,(R (R Z7238 u82 82) u94 94),(R u108 Z609 108)⟩,⟨Z1390,Z4950,Z1390,Z1390⟩,⟨(R Z2475 u44 44),(R Z5482 u87 87),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3253 127),Z6336,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R Z6604 u104 104),(R u1 Z92 1)⟩,⟨(R u79 Z786 79),(R Z4604 u102 102),Z7648,(R u79 Z786 79)⟩,⟨(R Z1735 u36 36),Z5126,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2685 100),(R Z5813 u102 102),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z275,Z3762,Z6898,Z275⟩,⟨Z1023,Z4771,Z1023,Z1023⟩,⟨Z2001,(R Z5280 u102 102),Z2001,Z2001⟩,⟨(R u113 Z2952 113),Z6030,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4028,(R Z7100 u104 104),(R Z485 u42 42)⟩,⟨Z1286,(R (R Z4876 u42 42) u106 106),Z1286,Z1286⟩,⟨Z2313,(R (R Z5397 u42 42) u106 106),Z2313,Z2313⟩,⟨(R u108 Z3116 108),(R Z6194 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4278 u102 102),(R (R Z7274 u82 82) u104 104),(R u79 Z659 79)⟩,⟨(R u32 Z1411 32),(R (R Z4972 u42 42) u106 106),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2520 49),(R Z5504 u87 87),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6426,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨Z158,Z3598,Z6670,Z158⟩,⟨Z888,(R (R Z4662 u42 42) u106 106),(R Z7701 u94 94),Z888⟩,⟨(R u100 Z1800 100),Z5186,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z5843 u42 42) u106 106),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3832,(R Z6925 u104 104),(R u15 Z315 15)⟩,⟨(R u24 Z1079 24),Z4796,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2044,Z5308,Z2044,Z2044⟩,⟨Z2998,Z6070,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z518 15),Z4074,(R Z7138 u104 104),(R u15 Z518 15)⟩,⟨Z1303,Z4897,Z1303,Z1303⟩,⟨Z2352,(R (R (R Z5424 u42 42) u87 87) u106 106),Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6234,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R Z4322 u87 87),(R Z7352 u94 94),Z696⟩,⟨(R Z1446 u96 96),(R (R Z5038 u42 42) u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u113 Z2540 113),(R Z5558 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z6468 u104 104),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36222 ok36222)
