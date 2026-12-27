import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s37508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 8560117993903508357140) (lf 57349)) (node (lf 1315106069726691332) (lf 113262784577614) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 98531217821735768159698950) (lf 109963243061300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1004421475568648234) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3408215) (lf 990883183661285414) (lf 11476885643)) (node (lf 16174817455) (lf 837755296490520604) (lf 16174817455) (lf 16174817455)) (node (lf 121509793800333) (lf 123158994157644) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 1098981670956818492) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 7969876246530466807864) (lf 1220629)) (node (lf 101717107957927) (lf 1116988373152940072) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 115461539487826) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122617) (lf 134155384815696) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127663781805736280076) (lf 131952334995500) (lf 7969939303522319876164) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 864793387331960876) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839352759550854397980) (lf 122605479264276) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105595) (lf 7231970430594467725324) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3506487) (lf 8560172037099036901396) (lf 1597575)) (node (lf 127005338427527) (lf 1080981571400237142) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906183) (lf 123157382594612) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860044900) (lf 1004413779524010034) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112710479126669) (lf 3514795) (lf 846770193803214890) (lf 112710479126669)) (node (lf 11289920815357093109778) (lf 6715425576528734748700) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1071978770998050958) (lf 131956429357168) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974505) (lf 990899682979577924) (lf 1974505) (lf 1974505))) (node (node (lf 1237139) (lf 107212853379100) (lf 8117513249515194957880) (lf 1237139)) (node (lf 66524279136309) (lf 1116992771199516712) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 1004400582834143244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 1044957723592818776) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6936696433977169445004) (lf 109964250480692) (lf 1098989367538090058) (lf 6936696433977169445004)) (node (lf 864795044787683484) (lf 131954818023468) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 778319) (lf 860285396503117862) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 9002902897670079692812) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1613957) (lf 3547567) (lf 9002983966861419020308) (lf 1613957)) (node (lf 32438747488267) (lf 1008892088101863440) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291233316286277107722) (lf 8043708257722201391158) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465800) (lf 1004410481391730744) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13892706443) (lf 3195253) (lf 846774591849726002) (lf 13892706443)) (node (lf 64325524299827) (lf 918844285615964188) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 981897974504915022) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 1004421477447696454) (lf 2007157) (lf 2007157))) (node (node (lf 12416458901) (lf 112161125400616) (lf 891816085681651772) (lf 12416458901)) (node (lf 16711622839) (lf 1117004865827602472) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 122604942393356) (lf 16711885015) (lf 16711885015)) (node (lf 2056435) (lf 7969660049559096819724) (lf 2056435) (lf 2056435))) (node (node (lf 1564833) (lf 107214866645050) (lf 8560280157574954451026) (lf 1564833)) (node (lf 12953559225) (lf 1117010363385823276) (lf 12953559225) (lf 12953559225)) (node (lf 942183) (lf 122606687223846) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 9002983962463372509196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187975) (lf 3260747) (lf 7969822193439333613606) (lf 1187975)) (node (lf 3020251149) (lf 1008911879311458320) (lf 3020251149) (lf 3020251149)) (node (lf 51132727140427) (lf 918844288031883328) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974507) (lf 882808887433527356) (lf 1974507) (lf 1974507))) (node (node (lf 1204243) (lf 3506559) (lf 9002956961756329164850) (lf 1204243)) (node (lf 134702322573461) (lf 1008926173768138780) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369477) (lf 1008926177660452950) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 1044946171204460618) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 105564055535660) (lf 9003002003250161090620) (lf 12550643867)) (node (lf 138001394393259) (lf 864786790262095916) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 860278798225293332) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248985309) (lf 8117333081340843999244) (lf 17248985309) (lf 17248985309))) (node (node (lf 10805813393) (lf 13423370324) (lf 10805813393) (lf 10805813393)) (node (lf 11953868503918561476612) (lf 123156979941422) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990851) (lf 1004403883382341674) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 6789203541226405904404) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 90119) (lf 3260715) (lf 7453331363877431509012) (lf 90119)) (node (lf 30239724216359) (lf 123159128334414) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 1080973873812209716) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1044957720505810986) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3211609) (lf 8560262118987189125158) (lf 1155085)) (node (lf 16107700398) (lf 1116978477548240924) (lf 16107700398) (lf 16107700398)) (node (lf 1695823) (lf 963883583377424462) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 909834889686761540) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 107212853051420) (lf 891813886658396216) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 109963242799144) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 134153237332063) (lf 48934106587207) (lf 48934106587207)) (node (lf 66527500640313) (lf 990907373118521426) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386186381) (lf 837765199141748782) (lf 8117540277710028996676) (lf 103914386186381)) (node (lf 11658630518499585720364) (lf 123157785034796) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15101305051) (lf 972882532805312532) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 7969840193544191967244) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3326265) (lf 9002920916466635718676) (lf 1335443)) (node (lf 1035927981061849222) (lf 1080983770423492698) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270277) (lf 1117015864970772532) (lf 14564270277) (lf 14564270277)) (node (lf 13282196226605860044840) (lf 972882534818578482) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 918813498284261508) (lf 3342691) (lf 882798990822244394) (lf 918813498284261508)) (node (lf 133603213615283) (lf 7527082315773431414812) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 8043708269816829296716) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 1044942872669577284) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 123158389817372) (lf 8560262128882793775160) (lf 12282159251)) (node (lf 35737953542185) (lf 1116998268757737512) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 846753702135431180) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 1044956066809110620) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8117414155484147122316) (lf 123158390014004) (lf 972892974139195472) (lf 8117414155484147122316)) (node (lf 516151) (lf 963882476215304236) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 860290894061338662) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 8117477196528920117260) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1105927) (lf 3260741) (lf 6789167522324991524902) (lf 1105927)) (node (lf 10994736881380184383498) (lf 918813493921382416) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 113813212455051) (lf 1008926175512969270) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960491) (lf 122607895183416) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 882803388868755506) (lf 7600842263877932630150)) (node (lf 4094107701) (lf 1117002669220626460) (lf 4094107701) (lf 4094107701)) (node (lf 102158438002440724053245970) (lf 1008923978100293710) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724918087124272185396) (lf 1044957722384859206) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14564139157) (lf 131954482479144) (lf 7969903270327254335548) (lf 14564139157)) (node (lf 16711688377) (lf 15033073704) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 972882532268441612) (lf 16711885001) (lf 16711885001)) (node (lf 16846315739) (lf 6567788564747913576460) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564827) (lf 109964049014848) (lf 9003056061838852423768) (lf 1564827)) (node (lf 17248559289) (lf 136354475212844) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 972882534013272102) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 6272640663966070390804) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646737) (lf 3178833) (lf 7305757421183091310630) (lf 1646737)) (node (lf 25841409253391) (lf 918813494458548240) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688525) (lf 918839882737614912) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974477) (lf 909830485197799484) (lf 1974477) (lf 1974477))) (node (node (lf 3422773267) (lf 89619861667856) (lf 9003056040948131495986) (lf 3422773267)) (node (lf 134702859460757) (lf 98959536521256) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672045651) (lf 1080987070501879898) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 1099000918181838922) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 112155286855724) (lf 9002902928456405270596) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 819754091852234796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407790235) (lf 1004396185324437524) (lf 138003407790235) (lf 138003407790235)) (node (lf 2007261) (lf 7969795157547918180364) (lf 2007261) (lf 2007261))) (node (node (lf 1581217) (lf 15034024131) (lf 1581217) (lf 1581217)) (node (lf 112713432342661) (lf 7084369478396991160372) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1004410480452206634) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 7748434233061047418900) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 8117414150532183326740) (lf 1106053)) (node (lf 30239724199943) (lf 119859854393428) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489772093634) (lf 1008918478797242420) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 1004403883919212594) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 3342681) (lf 6936777505910978658346) (lf 42334217707533)) (node (lf 16107700368) (lf 864776894657429532) (lf 16107700368) (lf 16107700368)) (node (lf 100949364644900102929465358) (lf 119860189937748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792662138960) (lf 107758515519556) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10182981059645553156100) (lf 819744752848519196) (lf 7969903268128231079992) (lf 10182981059645553156100)) (node (lf 7010591510958326464662) (lf 963869282075574312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 860278797688422412) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 1098993770618060882) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506840682645) (lf 927848737299611694) (lf 9003056050843736145988) (lf 121506840682645)) (node (lf 12953559227) (lf 123158187737132) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 1004423673115541524) (lf 15101305037) (lf 15101305037)) (node (lf 2056383) (lf 7453367388276404027404) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3277117) (lf 1044916484390387732) (lf 1409392645)) (node (lf 57728185999399) (lf 136354475565176) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 1008911881861595190) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1044957721042681906) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3154255887) (lf 3342697) (lf 1044928579018293290) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 837755298235498524) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1513254010252525584) (lf 981896874993287244) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16443662547) (lf 1099000917779185732) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 4496654376) (lf 9003056044246666379320) (lf 14429905047)) (node (lf 11511308769138242404404) (lf 119860189937704) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1549304248486510676) (lf 1004410478438940684) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854497302812360920) (lf 1099005865245966440) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 778273) (lf 109964250497078) (lf 990910671452045392) (lf 778273)) (node (lf 1564855) (lf 1117004865827602476) (lf 1564855) (lf 1564855)) (node (lf 1013431976714764448) (lf 1004410480183771174) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249018081) (lf 972854491232206860) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1237127) (lf 3211591) (lf 8560054953404329705510) (lf 1237127)) (node (lf 129204361715851) (lf 109960826814480) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314768011) (lf 1008911882130030650) (lf 129207314768011) (lf 129207314768011)) (node (lf 2056427) (lf 990893079467360312) (lf 2056427) (lf 2056427))) (node (node (lf 1225023081257508878) (lf 3539321) (lf 9002902918560800620594) (lf 1225023081257508878)) (node (lf 7852236853) (lf 8043699236229295472668) (lf 7852236853) (lf 7852236853)) (node (lf 120410953375891) (lf 1117015866715603022) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 122609103142986) (lf 16712114419) (lf 16712114419))) (node (node (lf 1777849) (lf 107214061027372) (lf 1098981670956695612) (lf 1777849)) (node (lf 67624059232299) (lf 123159932780584) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626206978123) (lf 990868890211549196) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 7453232280287582666764) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826967) (lf 981891934036115520) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 900818893197967406) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1004423674323501094) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 7748380189865518874644) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033271307) (lf 3293521) (lf 8560136018197622521894) (lf 5033271307)) (node (lf 11745452175) (lf 1008919575892967440) (lf 11745452175) (lf 11745452175)) (node (lf 51132458639373) (lf 123158187900992) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 945859282216828988) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 7748479288848530505784) (lf 12013707411)) (node (lf 1098981675319574676) (lf 13422133288) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327135158293) (lf 122605479125012) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 118753631862864) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 10939433004) (lf 8117477227315245695044) (lf 1286173)) (node (lf 9224227823600260169882) (lf 918833285130780716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 1004406080929234964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058959936684220) (lf 7231952416195958210572) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 15101075617) (lf 112163272949836) (lf 15101075617) (lf 15101075617)) (node (lf 1026932878448541828) (lf 7084387492795500675124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 958565) (lf 1004413778987139114) (lf 958565) (lf 958565)) (node (lf 3178789) (lf 6936804515414115024916) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 882786896194338836) (lf 1597573)) (node (lf 10847144907794660253702) (lf 136352529055828) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489704943750) (lf 1008919578308886580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 882803389875388466) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 3539291) (lf 7231952432688632627242) (lf 81000834017453136196747268)) (node (lf 63225878470707) (lf 981870486713892892) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717199) (lf 981902379933450326) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 1004418178778546244) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147990677) (lf 878307490923020316) (lf 990893079265935416) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 765688908842614796) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 990910671653404760) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386137229) (lf 123158389964846) (lf 945866977925791818) (lf 103914386137229)) (node (lf 106115557138589) (lf 13422460972) (lf 106115557138589) (lf 106115557138589)) (node (lf 1008927827197264028) (lf 1098959680724262932) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958111) (lf 8117450174931155845132) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 8560235087493820203028) (lf 4630683653)) (node (lf 32438747504683) (lf 6641530507245635469328) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979639883) (lf 123158725574710) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063176) (lf 1099000916571226162) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956871) (lf 3482023) (lf 7969822200036403380274) (lf 9731956871)) (node (lf 31339638579221) (lf 7527136358968959959068) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 1008926176989364300) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 122608834707526) (lf 16846315731) (lf 16846315731))) (node (node (lf 1515671) (lf 102265520603176) (lf 7748515319844572790844) (lf 1515671)) (node (lf 12416639157) (lf 927853678659469352) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930391) (lf 909832137485139980) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302006923448) (lf 6789068428839538032652) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664369572614215221262) (lf 1116992774085738550) (lf 1098999263142838352) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 15033073708) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 843877) (lf 909832139229970470) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 7969939272735994298380) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 9002812839971183280166) (lf 13355835527)) (node (lf 1053937981793255562) (lf 1116971880478507024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058123378647646346) (lf 1008919578711539770) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 1098983324787834936) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805715085) (lf 3359103) (lf 990889780731052082) (lf 10805715085)) (node (lf 101716973740181) (lf 1008919576698273820) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771729391762) (lf 123159932780628) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443547829) (lf 972888576562495562) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107144219) (lf 100066497314860) (lf 8117540273311982485564) (lf 6107144219)) (node (lf 103916399648939) (lf 1117024657037197352) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439179) (lf 1044957718492545036) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056413) (lf 9002758782482003574796) (lf 2056413) (lf 2056413))) (node (node (lf 2214830097) (lf 112163609403468) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 837765193840148526) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1098983323579875366) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 6789167512429386874900) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11476770955) (lf 3227987) (lf 7969876236634862157862) (lf 11476770955)) (node (lf 16040452239) (lf 1080987065535823888) (lf 16040452239) (lf 16040452239)) (node (lf 14832738507) (lf 927853686846767180) (lf 14832738507) (lf 14832738507)) (node (lf 16175194343) (lf 990895278490615868) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 107212048072720) (lf 9002857885863061717048) (lf 12013756563)) (node (lf 30239992635415) (lf 117653515894824) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 105015977697340) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393833) (lf 122610311200848) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51131384569877) (lf 119857706909740) (lf 972885277557784644) (lf 51131384569877)) (node (lf 35738222026781) (lf 864791188308672556) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 1004411578487455764) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 7969822179145682452492) (lf 1056863) (lf 1056863))) (node (node (lf 3557138473) (lf 123158994116684) (lf 3557138473) (lf 3557138473)) (node (lf 12027736550504854511682) (lf 864790090139303988) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241477) (lf 945849386612178986) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 828743700665794580) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3457321) (lf 9002839851673342902292) (lf 90117)) (node (lf 1315106070263562244) (lf 963883583041880142) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 118211393167559) (lf 963880283500363828) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 990885382885965866) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624369291) (lf 3424599) (lf 1044926379995037734) (lf 13624369291)) (node (lf 16174669969) (lf 864776894657396764) (lf 16174669969) (lf 16174669969)) (node (lf 13758931085) (lf 1080976074177642572) (lf 13758931085) (lf 13758931085)) (node (lf 16040911055) (lf 1099000917242314812) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 1116999919636250640) (lf 8117450199120411656248) (lf 29139004465171)) (node (lf 101717107957911) (lf 819754091852234792) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045589) (lf 118760074371160) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 972892981051457618) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86322065875085) (lf 136350381572140) (lf 8117513256112264724548) (lf 86322065875085)) (node (lf 35738221977629) (lf 109963645501484) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839352759550854397980) (lf 945860935041040404) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105591) (lf 7305757406889440149516) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3522871) (lf 9002893894868871446548) (lf 1204363)) (node (lf 819750800901554310) (lf 1117010368419266646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270279) (lf 1080962874132299828) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205487820840) (lf 97862910869554) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112710479093893) (lf 3162467) (lf 7969840210036866383914) (lf 112710479093893)) (node (lf 11289920815357227327506) (lf 6862999529118679597084) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1071978770998018190) (lf 136354475868280) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2105585) (lf 990899676537126980) (lf 2105585) (lf 2105585))) (node (node (lf 1237127) (lf 963877533110681628) (lf 8560235107285029503032) (lf 1237127)) (node (lf 35737953558569) (lf 109964048203816) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571222) (lf 860288693293219852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 1098997069152944216) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117288054694580748428) (lf 107214463991860) (lf 8117513259410799607882) (lf 8117288054694580748428)) (node (lf 1564735) (lf 136352864600108) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1004400584578973734) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 909804095912099852) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 9003001981259928535060) (lf 10000375941)) (node (lf 58827831894059) (lf 9150287701274697891856) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 1008919578443104310) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621449416) (lf 1004411580903374904) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745222791) (lf 3277173) (lf 7748479285549995622450) (lf 11745222791)) (node (lf 3557187605) (lf 109961632448540) (lf 3557187605) (lf 3557187605)) (node (lf 50033618214931) (lf 123159127425102) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305913909) (lf 990900776048754758) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14563942549) (lf 10939433000) (lf 7969885255928744820796) (lf 14563942549)) (node (lf 12953526453) (lf 123159127375912) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930377) (lf 945860934504169484) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056427) (lf 8559955859918876213260) (lf 2056427) (lf 2056427))) (node (node (lf 1826977) (lf 123157785894970) (lf 9003002015344788996178) (lf 1826977)) (node (lf 12953559201) (lf 123159932780588) (lf 12953559201) (lf 12953559201)) (node (lf 942187) (lf 945860936248999974) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 8560280119092047478796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646727) (lf 3342667) (lf 8117396146029278461990) (lf 1646727)) (node (lf 33538124898317) (lf 918844284810657808) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921869) (lf 109964048367680) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925325) (lf 1004410481660166204) (lf 1925325) (lf 1925325))) (node (node (lf 3422724115) (lf 3539327) (lf 8117540267814424346674) (lf 3422724115)) (node (lf 103916265447573) (lf 1080987066341130268) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610195) (lf 9150566962934502342742) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 1044957722653294666) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 13423108140) (lf 9003056046445689634876) (lf 14698127515)) (node (lf 102816351084699) (lf 95663149137964) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 747678908379611156) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105565) (lf 8560054939110678544396) (lf 2105565) (lf 2105565))) (node (node (lf 12953329821) (lf 117661167542358) (lf 12953329821) (lf 12953329821)) (node (lf 11953940561512599404548) (lf 1008926174976098350) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 1004406082405629994) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 6936777493816350752788) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 846758099175309332) (lf 155655)) (node (lf 25841275035655) (lf 1080977173353726030) (lf 25841275035655) (lf 25841275035655)) (node (lf 118210990497927) (lf 1117002670831239220) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1098983323848310826) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740152582155) (lf 3227993) (lf 8560280133385698639910) (lf 24740152582155)) (node (lf 16107552912) (lf 810733698323677212) (lf 16107552912) (lf 16107552912)) (node (lf 44535523139655) (lf 981897981886939214) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 909834883244310596) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645553156114) (lf 783715955829489692) (lf 7969885253729721565240) (lf 10182981059645553156114)) (node (lf 135802102669463) (lf 918833285130780712) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 860268902083624972) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 1004423677276291154) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230797) (lf 864786796906020910) (lf 9002983993249698086980) (lf 121506572230797)) (node (lf 11658617006051033448476) (lf 1116994970222805036) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123709890977949) (lf 972858889748545556) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 8117414146134136815628) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3391803) (lf 945837291111841812) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1117012567442522202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 837769591886659638) (lf 15638012101) (lf 15638012101)) (node (lf 13282196226605860028456) (lf 1004421476105519154) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 918820095555379338) (lf 3178857) (lf 7969876238833885413418) (lf 918820095555379338)) (node (lf 6863008549520194945170) (lf 1008905283046899740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 1008919579919499340) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 1044957722250641476) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 1080971123422527516) (lf 9002983986652628320312) (lf 14429642899)) (node (lf 66524816023605) (lf 112163608428584) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 1004406080392364044) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 1044957723861254236) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117414157133615890572) (lf 1080962877555081268) (lf 990907372917112912) (lf 8117414157133615890572)) (node (lf 516143) (lf 981896874993221676) (lf 516143) (lf 516143)) (node (lf 141302345474265) (lf 1004406082137194534) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105569) (lf 8560199054298754662412) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 6936741474914936373286) (lf 4764917767)) (node (lf 10994736881380318601226) (lf 123154966315024) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 120410282221707) (lf 1117015865104990262) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266859) (lf 1004418177973239864) (lf 8255266859) (lf 8255266859))) (node (node (lf 1187857) (lf 3375481) (lf 7969876243231931924530) (lf 1187857)) (node (lf 3825639445) (lf 7600977378459460927516) (lf 3825639445) (lf 3825639445)) (node (lf 102158438020455122562727954) (lf 1008926177123582030) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 1098987168514957382) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1515681) (lf 136350381572136) (lf 972880879511273532) (lf 1515681)) (node (lf 1116998273120780468) (lf 136347495596072) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570696) (lf 972854491702034444) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846315707) (lf 6789149493632830849036) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826971) (lf 109964250579008) (lf 9003056064037875679324) (lf 1826971)) (node (lf 9445602264933595545760) (lf 6715425586424339398702) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925349) (lf 972868785353195558) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 6789149498030877360148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 109960827551876) (lf 3211601) (lf 846767994779959334) (lf 109960827551876)) (node (lf 11142328850567594852366) (lf 1008918476381323280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140421) (lf 1008918479602548800) (lf 51132727140421) (lf 51132727140421)) (node (lf 1876173) (lf 1004413780195098684) (lf 1876173) (lf 1876173))) (node (node (lf 5570453523) (lf 89619861700624) (lf 7231970454783723536440) (lf 5570453523)) (node (lf 846777897163571348) (lf 100059182366760) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51132995624981) (lf 1117015867520909402) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 115455096930384) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 112163272884268) (lf 909834882237677636) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 837768490630152236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 1004400583371014164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2007229) (lf 8117369110137863028748) (lf 2007229) (lf 2007229))) (node (node (lf 1843361) (lf 131954818703472) (lf 1843361) (lf 1843361)) (node (lf 1026932878649893058) (lf 900819993112264756) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 891806191083634730) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 7969795161945964691476) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 8560136008302017871892) (lf 1138821)) (node (lf 56628540203047) (lf 15033720916) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 927840484922605620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 846774592856358962) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 3359067) (lf 7969795174040592597034) (lf 42334217805837)) (node (lf 1466419) (lf 109961632120860) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 15034024020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200723024) (lf 122608700489796) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10537312403) (lf 878301993364799516) (lf 8560199078488010473528) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 981883680853491752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 747674510333100044) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 1098993765584724050) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914654638221) (lf 95663149309998) (lf 7748542346939895201862) (lf 103914654638221)) (node (lf 103916399665309) (lf 1116998268757737516) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890863261) (lf 1044916484390510612) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023663) (lf 882782498147827724) (lf 2023663) (lf 2023663)))) (node (node (node (lf 106501) (lf 3350935) (lf 1098959680724140052) (lf 106501)) (node (lf 7046897705) (lf 136354475827320) (lf 7046897705) (lf 7046897705)) (node (lf 50033081294923) (lf 9150449851752004452406) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803301) (lf 1098976173398417458) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301739535) (lf 3285391) (lf 8560280135584721895466) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 1008908581581832220) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396716465226540220432) (lf 123158993207372) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16443662515) (lf 909835982755938374) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237141) (lf 95668450738216) (lf 7305793462074738245692) (lf 1237141)) (node (lf 11511308765289750364200) (lf 15034023976) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 189124053770326) (lf 891817738975625228) (lf 189124053770326) (lf 189124053770326)) (node (lf 9445854497302812360888) (lf 1099005860212703327) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 221207) (lf 107214598209590) (lf 1044953867785797712) (lf 221207)) (node (lf 1564847) (lf 123159127375916) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005191840) (lf 891817740720455718) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249018049) (lf 990868890010124300) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1368199) (lf 3227975) (lf 9002776811174164250662) (lf 1368199)) (node (lf 129205167022219) (lf 918813493921415184) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058124478226456770) (lf 9150449853951027707962) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925323) (lf 1004423675531460664) (lf 1925323) (lf 1925323))) (node (node (lf 9731956877) (lf 3187075) (lf 7969903264829696196658) (lf 9731956877)) (node (lf 64325524299797) (lf 1008918477186629660) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605361344659) (lf 981902372551442516) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662517) (lf 945866978798223434) (lf 16443662517) (lf 16443662517))) (node (node (lf 972878685320429716) (lf 98966985670700) (lf 7969939299124273365052) (lf 972878685320429716)) (node (lf 32439015923739) (lf 1117012562409111592) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 1004423672578670604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056437) (lf 747674509326467084) (lf 2056437) (lf 2056437))) (node (node (lf 1564815) (lf 123158188548160) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 810743596075876398) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1044940128051331110) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 7969741118750436147220) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033517067) (lf 3342673) (lf 9002857875967457067046) (lf 5033517067)) (node (lf 16040452267) (lf 123154966675472) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849541) (lf 1008923977160769600) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 1004418178241675324) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 109964250185744) (lf 7969840217733447778360) (lf 14161191059)) (node (lf 1098981675520925844) (lf 112155286667304) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51133264076869) (lf 105013293342740) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 122610042732624) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477261) (lf 13086916652) (lf 8560199085085080240196) (lf 33537319477261)) (node (lf 1548349) (lf 98961684070444) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 882810540257738772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 7453313345080875483148) (lf 1056891) (lf 1056891))) (node (node (lf 1368227) (lf 963882483530252364) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 900822192135553076) (lf 1630279) (lf 1630279)) (node (lf 827461) (lf 105014769614890) (lf 827461) (lf 827461)) (node (lf 3195173) (lf 7231952420594004721684) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 7748515297854340235284) (lf 1138823)) (node (lf 10847144912192706764806) (lf 981902377450422358) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119310502125765) (lf 9150512901047276126260) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 1004410480989077554) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3244381) (lf 7969822195638356869162) (lf 86321394720907)) (node (lf 11289668611578937106450) (lf 123155771654172) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 131405532684431) (lf 123159665246294) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974511) (lf 972885284470063172) (lf 1974511) (lf 1974511))) (node (node (lf 12147925125) (lf 109964250284060) (lf 1044936275599687736) (lf 12147925125)) (node (lf 1515577) (lf 109963377033256) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1004396184787566604) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 1004423677678944344) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506572181645) (lf 1080971124630487086) (lf 972888576092667978) (lf 121506572181645)) (node (lf 12953559221) (lf 117661166649388) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1099000914557960212) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 8560172032700990390284) (lf 1958079) (lf 1958079)))) (node (node (node (lf 565253) (lf 3473729) (lf 9002956945263654748180) (lf 565253)) (node (lf 58827026571307) (lf 900805697044971536) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918146) (lf 1117002670965456950) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465828) (lf 1004406083345154104) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745239183) (lf 3506545) (lf 8117396152626348228658) (lf 11745239183)) (node (lf 64325255864371) (lf 864776895999770652) (lf 64325255864371) (lf 64325255864371)) (node (lf 63227757764691) (lf 1080987069562355788) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 1777815) (lf 105564055535656) (lf 7969876248729490063420) (lf 1777815)) (node (lf 136901614297269) (lf 112155823800360) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272279) (lf 909804096918732812) (lf 15101272279) (lf 15101272279)) (node (lf 9445854496202495295672) (lf 6936642381429482881036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319067) (lf 864793393975787578) (lf 1099005860212703312) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 136347495596076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876645) (lf 1004413778718703654) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 9002956940865608237068) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 6936804525309719674918) (lf 11208417415)) (node (lf 1053944578863022218) (lf 900818891184701456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 963872580610719802) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 1098979471933562936) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187981) (lf 3383707) (lf 1044932977064804402) (lf 1187981)) (node (lf 134702591025331) (lf 981870486714220572) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089990970752647314) (lf 1117012562409111636) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1117027414004498612) (lf 1004421477716131914) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 6107389979) (lf 100060054863916) (lf 8560262131081817030716) (lf 6107389979)) (node (lf 103916399648923) (lf 810743593928343596) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139091) (lf 1098983321835044876) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056381) (lf 6936741460621285212172) (lf 2056381) (lf 2056381))) (node (node (lf 4362346525) (lf 113263120769102) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 918844286823923758) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1098969576328912934) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 6936741465019331723284) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624254603) (lf 3277139) (lf 8560172046994641551398) (lf 13624254603)) (node (lf 131403384971407) (lf 1117015862554853392) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793849485) (lf 112163608494156) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 1004423675799896124) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 7453367412465659838520) (lf 14161240211)) (node (lf 65424633258023) (lf 119852807585832) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 107764958093380) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440393785) (lf 127550328922192) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51131384569869) (lf 119859854393388) (lf 990899676335702084) (lf 51131384569869)) (node (lf 33539064504365) (lf 109963377033260) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398229021) (lf 909808494965243924) (lf 51133398229021) (lf 51133398229021)) (node (lf 974943) (lf 8117396131735627300876) (lf 974943) (lf 974943))) (node (node (lf 3020234757) (lf 1080976071694614604) (lf 3020234757) (lf 3020234757)) (node (lf 12027664488512300269574) (lf 1008911881727377460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007269) (lf 1004418177033715754) (lf 2007269) (lf 2007269)) (node (lf 3326245) (lf 7748461254658811691028) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 7231970434992514236436) (lf 155653)) (node (lf 1315106070263595012) (lf 981897981551394894) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 127007486189767) (lf 981894682009878580) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 1004423674591936554) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3490135) (lf 1098969576328790054) (lf 13624500363)) (node (lf 16174817425) (lf 109961632088092) (lf 16174817425) (lf 16174817425)) (node (lf 14832738445) (lf 1117004871196672076) (lf 14832738445) (lf 14832738445)) (node (lf 16040911023) (lf 891820484734795844) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 89620666974236) (lf 8560172056890246201400) (lf 46732801187861)) (node (lf 135802102669491) (lf 837768490630152232) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 120959097626716) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 972892974609006674) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186389) (lf 136352529055788) (lf 8560235113882099269700) (lf 103914386186389)) (node (lf 35738221912093) (lf 918836583665713196) (lf 35738221912093) (lf 35738221912093)) (node (lf 1567303803253391388) (lf 945837291984273428) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 2105583) (lf 846753701128798220) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3211577) (lf 9002902902068126203924) (lf 1335435)) (node (lf 1035927981531652258) (lf 123159933378650) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012103) (lf 1008923976355463220) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040680) (lf 122607492530226) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 702640716170477700) (lf 3260771) (lf 8117414162626811232298) (lf 702640716170477700)) (node (lf 102816619602099) (lf 7084360458003596869660) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 1117024662405972080) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1004423676336767044) (lf 1990771) (lf 1990771))) (node (node (lf 1499287) (lf 981891931620196380) (lf 9002956965054864048184) (lf 1499287)) (node (lf 66524816023607) (lf 918839882200645672) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061472918) (lf 1004403881369075724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238745) (lf 1098997064119607384) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8117414157133615939732) (lf 981891933230809140) (lf 9002956974950468698186) (lf 8117414157133615939732)) (node (lf 532543) (lf 927853678659469356) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 860288695038050342) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 7748542315054057996300) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 9003056024455457079316) (lf 13221601413)) (node (lf 10994520702001000833034) (lf 79167790317584) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410416455883) (lf 1116992771199762486) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 1004413779926663224) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3309941) (lf 7969840214434912895026) (lf 13892706439)) (node (lf 7852171315) (lf 981894680399265820) (lf 7852171315) (lf 7852171315)) (node (lf 102158438020456222141603906) (lf 1117005965339295822) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316500) (lf 1004423676470984774) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1515669) (lf 15033720872) (lf 8560181066288524214332) (lf 1515669)) (node (lf 136902151184565) (lf 1117005965339246632) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101272265) (lf 945832893937762316) (lf 15101272265) (lf 15101272265)) (node (lf 2056411) (lf 9002677717688710758412) (lf 2056411) (lf 2056411))) (node (node (lf 1269911) (lf 123158390063162) (lf 9003056058540317540434) (lf 1269911)) (node (lf 17248559293) (lf 1117012562409111596) (lf 17248559293) (lf 17248559293)) (node (lf 942147) (lf 945847187588923430) (lf 942147) (lf 942147)) (node (lf 3318163) (lf 9003001976861882023948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187973) (lf 3359055) (lf 8560118003799113007142) (lf 1187973)) (node (lf 4094009357) (lf 123158725263376) (lf 4094009357) (lf 4094009357)) (node (lf 51132458688581) (lf 123158725656640) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974501) (lf 891816086688284732) (lf 1974501) (lf 1974501))) (node (node (lf 5570207763) (lf 95668450910254) (lf 9002983983354093436978) (lf 5570207763)) (node (lf 134702859493557) (lf 1117015863360159772) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972369429) (lf 1080987070233444438) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 1098989372571549770) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 13423370284) (lf 891820483728162884) (lf 12550627475)) (node (lf 138001260109979) (lf 123156979630124) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 1004393986301149204) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105533) (lf 6789203536828359393292) (lf 2105533) (lf 2105533))) (node (node (lf 15100813469) (lf 119860190797914) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 1117015864568119342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 882810541734133802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 7231925398996240449556) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 7748479269057321205780) (lf 155659)) (node (lf 30239321546759) (lf 1117005970372755534) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023109831) (lf 918833285667848244) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1099000916034355242) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3277145) (lf 9003056034351061729318) (lf 24740957921293)) (node (lf 131954281660560) (lf 819740897712635932) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028331806795) (lf 123159128375374) (lf 61028331806795) (lf 61028331806795)) (node (lf 70926084153425) (lf 1004413780731969604) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10182981059645083369476) (lf 878297595318222876) (lf 8560181064089500958776) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 927840484519739432) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 666609717040283660) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 1044950569250971730) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121508719730843) (lf 109964250431534) (lf 8560280149878373056580) (lf 121508719730843)) (node (lf 106115557187765) (lf 109964048203820) (lf 106115557187765) (lf 106115557187765)) (node (lf 14832853197) (lf 1004421474092253204) (lf 14832853197) (lf 14832853197)) (node (lf 2056431) (lf 8560136003903971360780) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 972858889278717972) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 131956429054064) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 900825490804703286) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 1004423675128807474) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918820095354028164) (lf 3211625) (lf 972870983906623530) (lf 918820095354028164)) (node (lf 8929061901273753084066) (lf 7084387479601361141788) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843418129) (lf 9150512914241415659596) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896691) (lf 1098986074036666436) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 8560280143281303289912) (lf 12282159239)) (node (lf 66524279119913) (lf 113263120072744) (lf 66524279119913) (lf 66524279119913)) (node (lf 1549304248486510676) (lf 882810539720867852) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956185273) (lf 1098999263142862940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270363) (lf 837769597188259894) (lf 1044950569250865232) (lf 270363)) (node (lf 1581247) (lf 123158993141804) (lf 1581247) (lf 1581247)) (node (lf 123709890961569) (lf 882810541465698342) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105537) (lf 9002920912068589207564) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 7969759143044550311974) (lf 4765048839)) (node (lf 102816082649227) (lf 1116971880478474256) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314800843) (lf 900825491073138746) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 972882535221231672) (lf 7181262891) (lf 7181262891))) (node (node (lf 1224996691971784716) (lf 3449251) (lf 9002893911361545863218) (lf 1224996691971784716)) (node (lf 7852204085) (lf 918820091528314908) (lf 7852204085) (lf 7852204085)) (node (lf 102158438020456222074355730) (lf 8855419053356566134862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724904574675183108148) (lf 1099000917913403462) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1777825) (lf 95668450738220) (lf 990895278289190972) (lf 1777825)) (node (lf 1531963) (lf 123159664312360) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1004421473555382284) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 6936723446222775697420) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237135) (lf 918841539252813888) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 6862999539014284247086) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1004421475300212774) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 6936723450620822208532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3244369) (lf 7969840207837843128358) (lf 1138699)) (node (lf 11142328850567594819598) (lf 9150503874056812068880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957100675276) (lf 103360469008444) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10134659219) (lf 783715955024183312) (lf 7453331383668640809016) (lf 10134659219)) (node (lf 1098981675520925874) (lf 102258474057768) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158341) (lf 1117024664016584816) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 122609640030288) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 113260637044780) (lf 7748542345840383574084) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 864790088797028396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 1004403881905946644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16443482301) (lf 9002812825677532119052) (lf 16443482301) (lf 16443482301))) (node (node (lf 12953329809) (lf 136352865214584) (lf 12953329809) (lf 12953329809)) (node (lf 8412634141899923931268) (lf 819754093865517108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 860261) (lf 1004411579963850794) (lf 860261) (lf 860261)) (node (lf 3440927) (lf 8560090972305744085012) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 9002857866071852417044) (lf 1204357)) (node (lf 56628540137479) (lf 15033983060) (lf 56628540137479) (lf 56628540137479)) (node (lf 8486430125394151096454) (lf 7896134304032744914996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 1004406082942500914) (lf 16577781959) (lf 16577781959))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 9002812842170206535722) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 918820090991181852) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 131954818023508) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 945863686705791044) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12147925139) (lf 837759151358033948) (lf 945857082321141816) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 123157382332456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1004393985764278284) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554793) (lf 1099000918718709842) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506840682637) (lf 107214061338670) (lf 1044943972181082182) (lf 121506840682637)) (node (lf 12685107381) (lf 112163608428588) (lf 12685107381) (lf 12685107381)) (node (lf 15101304989) (lf 1044957719029415956) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 7748515293456293724172) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 7969939277134040809492) (lf 4630618117)) (node (lf 1333122668064743462) (lf 1117024662070427760) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 58829174317131) (lf 918844287360794678) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835899593) (lf 1098983324385181746) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301985295) (lf 3375473) (lf 6936804531906789441586) (lf 5301985295)) (node (lf 1482805) (lf 9150422815860589019164) (lf 1482805) (lf 1482805)) (node (lf 1513271052884099088) (lf 8043744298613848326220) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880275) (lf 1004413780866187334) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376981) (lf 98966985670696) (lf 7453367414664683094076) (lf 12416376981)) (node (lf 11511308769138242388008) (lf 131954818023464) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 189124053770324) (lf 891789698409218060) (lf 189124053770324) (lf 189124053770324)) (node (lf 9445854497302812229816) (lf 1099005867393450088) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 221199) (lf 123157517459510) (lf 1098997064119550032) (lf 221199)) (node (lf 1581121) (lf 1117005965339246636) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 891803992060379174) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 1044912086343876620) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1630343) (lf 3260743) (lf 6789203551122010554406) (lf 1630343)) (node (lf 837765199679471754) (lf 79170474704912) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 918844287629230138) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925291) (lf 1044940129259290680) (lf 1925291) (lf 1925291))) (node (node (lf 9731956877) (lf 3219847) (lf 9002920932959310135346) (lf 9731956877)) (node (lf 7852171285) (lf 8855355975473992138780) (lf 7852171285) (lf 7852171285)) (node (lf 1089990970954113218) (lf 123159664312404) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114405) (lf 1004418179181199434) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 98960543219756) (lf 8560235109484052758588) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 131956428636200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357895706) (lf 1044940126306500620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846332125) (lf 7969741114352389636108) (lf 16846332125) (lf 16846332125))) (node (node (lf 1826959) (lf 123158390112320) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 819750795330633774) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1044926379995160614) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 8560036929110215540756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597722763) (lf 3162451) (lf 882796791798988838) (lf 9597722763)) (node (lf 11745419407) (lf 1008923973939544080) (lf 11745419407) (lf 11745419407)) (node (lf 13758980293) (lf 1008926176184057920) (lf 13758980293) (lf 13758980293)) (node (lf 7449731119) (lf 972882535489667132) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 918823943845543952) (lf 8117414170323392626744) (lf 12013723795)) (node (lf 1499191) (lf 113254932512808) (lf 1499191) (lf 1499191)) (node (lf 64327672078421) (lf 105014769737770) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 120959097602128) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537050976269) (lf 117658683621420) (lf 9002920942854914785348) (lf 33537050976269)) (node (lf 35738222026805) (lf 123157382332460) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 882786897200971796) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 828739302619283468) (lf 1056887) (lf 1056887))) (node (node (lf 1400995) (lf 981896882039767116) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 837768492375031860) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908965) (lf 93464864358442) (lf 1908965) (lf 1908965)) (node (lf 3227941) (lf 7305739396888977145876) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 7969876226739257507860) (lf 1204359)) (node (lf 100617059360903) (lf 123159664943190) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 963869282075836468) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1004411580500721714) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 3277149) (lf 8560118005998136262698) (lf 112710479093899)) (node (lf 11289920815357227335731) (lf 1116978477548273692) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1071978770998051014) (lf 1117010368754810966) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194345) (lf 972885278027612228) (lf 16175194345) (lf 16175194345))) (node (node (lf 810733704834072708) (lf 918841536836894748) (lf 1098979471933440056) (lf 810733704834072708)) (node (lf 35737953558581) (lf 918834384642424872) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 860285394758287372) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 1044953873624399960) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730837) (lf 819754099167117364) (lf 990902974870585418) (lf 121508719730837)) (node (lf 12953559197) (lf 119860189937708) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 860280998456541222) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 9002893890470824935436) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1155205) (lf 3506497) (lf 8117540251321749930004) (lf 1155205)) (node (lf 32438613270539) (lf 7526974222785304559632) (lf 32438613270539) (lf 32438613270539)) (node (lf 99739700883462732043010058) (lf 8043699250522946633782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080992019110461640) (lf 882810542673657912) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892722831) (lf 3539313) (lf 8560118010396182773810) (lf 13892722831)) (node (lf 4094074931) (lf 1008911880116764700) (lf 4094074931) (lf 4094074931)) (node (lf 47834460741651) (lf 1117015866581385292) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 972886383981690950) (lf 16309182643) (lf 16309182643))) (node (node (lf 14564139159) (lf 13423108136) (lf 9002893916859104002108) (lf 14564139159)) (node (lf 12953526455) (lf 123158993141800) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 1004413776973873164) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 7231790286609372577804) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 109963646361658) (lf 8117540285406610391122) (lf 1319063)) (node (lf 11806492703664705601568) (lf 981902372551442476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942181) (lf 105014501179430) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 8117540246923703418892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 7231952430489609371686) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 7527082309176361648144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 123157785247802) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 1099000916973879352) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805715085) (lf 3408255) (lf 1098976173398556722) (lf 10805715085)) (node (lf 103915996995733) (lf 123155771981852) (lf 103915996995733) (lf 103915996995733)) (node (lf 8929206034056095482002) (lf 131956428636244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 990902975072010314) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 102265520603180) (lf 9002983988851651575868) (lf 10537361555)) (node (lf 138001394393267) (lf 819750793317302316) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439131) (lf 1098955282677751820) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846135485) (lf 765688907835981836) (lf 16846135485) (lf 16846135485))) (node (node (lf 4362346513) (lf 113263121031246) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 109962840408110) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8560054943508725055508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11476787339) (lf 3293523) (lf 9002893904764476096550) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 85764860084252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980237) (lf 963882483865796684) (lf 13758980237) (lf 13758980237)) (node (lf 16175194287) (lf 1044938474623066172) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 123156242235408) (lf 882806687403638840) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 15032746024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 122609103093823) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440295481) (lf 127558314950736) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85835946946058649289785356) (lf 15033720876) (lf 1044942872669454404) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 100061195714604) (lf 33539064504349) (lf 33539064504349)) (node (lf 51132995575837) (lf 1004413777510744084) (lf 51132995575837) (lf 51132995575837)) (node (lf 909407) (lf 8560117989505461846028) (lf 909407) (lf 909407))) (node (node (lf 1315079681447624708) (lf 1080976073842098252) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 12027736546106338197510) (lf 918844287226576948) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876165) (lf 972882534281707562) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 7969822183543728963604) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 7305757411287486660628) (lf 548869)) (node (lf 1368103) (lf 123159128072270) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 123158725558324) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 1044928579018416170) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 9002956955159259398182) (lf 7453250302387237781643)) (node (lf 12886327440) (lf 918820090991149084) (lf 12886327440) (lf 12886327440)) (node (lf 990904631520952460) (lf 113263120121934) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 1004411581708681284) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931262867980292) (lf 89620667007004) (lf 9002893914660080746552) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 864790088797028392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 127556167467103) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 1004421478253002834) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230805) (lf 810743601377476654) (lf 9002956971651933814852) (lf 121506572230805)) (node (lf 33538661785629) (lf 102260219002924) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890977997) (lf 1004418175557320724) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105567) (lf 7748479264659274694668) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3277113) (lf 7969903248337021779988) (lf 1597579)) (node (lf 1035923583015338118) (lf 123159933640794) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906181) (lf 1080987067951743028) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004648) (lf 1004418177570586674) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7526974222789667537028) (lf 3309923) (lf 8560136020396645777450) (lf 7526974222789667537028)) (node (lf 133602945179827) (lf 900818891990007836) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434573) (lf 927853679062138956) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679251) (lf 1044942878508122180) (lf 7852679251) (lf 7852679251))) (node (node (lf 1761431) (lf 123156242333724) (lf 8117540271112959230008) (lf 1761431)) (node (lf 66524279136297) (lf 123158187737128) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 860290892316508172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 1099000919121363032) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939724) (lf 123157383241780) (lf 8117540281008563880010) (lf 8117414157133615939724)) (node (lf 516155) (lf 112155823800364) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 1004403883113906214) (lf 1827031) (lf 1827031)) (node (lf 2105593) (lf 7969903243938975268876) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 6567806593440074252326) (lf 13221666949)) (node (lf 10994736874783114616842) (lf 109960826781712) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129206509478091) (lf 1008923976489680950) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960523) (lf 101161445752888) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892968591) (lf 3342709) (lf 9002857882564526833714) (lf 13892968591)) (node (lf 64324987412501) (lf 123158725361692) (lf 64324987412501) (lf 64324987412501)) (node (lf 102157552558725185994768402) (lf 8043744299713359953998) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272316468) (lf 1044943972181205062) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1777813) (lf 15033983016) (lf 7748542341442337062972) (lf 1777813)) (node (lf 16711622837) (lf 117653516222504) (lf 16711622837) (lf 16711622837)) (node (lf 16711950553) (lf 1004418175020449804) (lf 16711950553) (lf 16711950553)) (node (lf 2056379) (lf 6272640659568023879692) (lf 2056379) (lf 2056379))) (node (node (lf 1269903) (lf 1116994973108994106) (lf 9003002018643323879512) (lf 1269903)) (node (lf 12953526433) (lf 131956428636204) (lf 12953526433) (lf 12953526433)) (node (lf 13060808272824844976194) (lf 1004418176765280294) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3350935) (lf 9003056020057410568204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646725) (lf 3408207) (lf 9002839861568947552294) (lf 1646725)) (node (lf 1433647) (lf 1117002668415320080) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1117002671636545600) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175112397) (lf 1004411581171810364) (lf 16175112397) (lf 16175112397))) (node (node (lf 3422740499) (lf 878287698908119056) (lf 9003001997752602951730) (lf 3422740499)) (node (lf 134702591025301) (lf 95660598984744) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995625029) (lf 1117015867252473942) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 1098989367538212938) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 112161125400620) (lf 7969885260326791331908) (lf 14698111123)) (node (lf 138001260044443) (lf 1116988373152940076) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855771) (lf 765693306889125908) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248788669) (lf 6936777489418304241676) (lf 17248788669) (lf 17248788669))) (node (node (lf 1319057) (lf 15034024099) (lf 1319057) (lf 1319057)) (node (lf 97926681115943859833552900) (lf 6863008549512073887796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 882798991828877354) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 801722102901522452) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 9518817189505810874372) (lf 3440943) (lf 7969840197942238478356) (lf 9518817189505810874372)) (node (lf 56628540153895) (lf 117660831105108) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486173319) (lf 8043699249423435006004) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 860288695843356722) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 3293529) (lf 6789203553321033809962) (lf 42333143965709)) (node (lf 131954281660560) (lf 837755296490553372) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028331806791) (lf 117661166649428) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657395039200723048) (lf 107757508788287) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 83418980840616371454885892) (lf 810737553593761820) (lf 909828285167910968) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 98961684070440) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1004384090159480844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 1044957723190165586) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521223348365) (lf 918841538044854318) (lf 9003002007648207601732) (lf 88521223348365)) (node (lf 106115557187741) (lf 105558753935404) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832853149) (lf 990873288258060308) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 7305793435686459179020) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3522875) (lf 990873288056635412) (lf 1089541)) (node (lf 7046766631) (lf 131956429316208) (lf 7046766631) (lf 7046766631)) (node (lf 1044953874296258756) (lf 7527136373262611120182) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789404873) (lf 1044932977064927282) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918820095555379332) (lf 3309929) (lf 990885382684540970) (lf 918820095555379332)) (node (lf 8929043885775664726162) (lf 900822190524940316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513271052884099148) (lf 963882476215369804) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16846332147) (lf 1098986069003329604) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 10939105320) (lf 9003002001051137835064) (lf 14429642887)) (node (lf 66524816023593) (lf 13422460968) (lf 66524816023593) (lf 66524816023593)) (node (lf 189121973370964) (lf 882782499154460684) (lf 189121973370964) (lf 189121973370964)) (node (lf 136904835801273) (lf 1099000919389798492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 270351) (lf 109963377926198) (lf 1098993765584617552) (lf 270351)) (node (lf 1564859) (lf 1080976068271767596) (lf 1564859) (lf 1564859)) (node (lf 1153045214564942040) (lf 882796792805621798) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249018097) (lf 945832893065330700) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1171591) (lf 3162439) (lf 8117333095634495160358) (lf 1171591)) (node (lf 129205167055019) (lf 810727101253910544) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439435) (lf 864793388674187322) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958123) (lf 1004421476508172344) (lf 1958123) (lf 1958123))) (node (node (lf 10035389081661512728588) (lf 3473785) (lf 891810588123512882) (lf 10035389081661512728588)) (node (lf 4094074901) (lf 7896125283639350624284) (lf 4094074901) (lf 4094074901)) (node (lf 133605361377491) (lf 1080987069696573518) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087123332661300) (lf 111057050402890) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 14564139169) (lf 95662008287276) (lf 1044938474622943292) (lf 14564139169)) (node (lf 33539064487979) (lf 1117010363385823272) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 990896930777956364) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 7231871351402665394188) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564823) (lf 927848738507571264) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 990896932522786854) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 7231871355800711905300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885787659) (lf 3260753) (lf 8117414160427787976742) (lf 2885787659)) (node (lf 11745452199) (lf 8043708236831480463376) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140365) (lf 1008919579114192960) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 122608163618876) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 846777890384609336) (lf 10403094675)) (node (lf 1098979476296319124) (lf 105557411594280) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 46734814781461) (lf 105012756471820) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 118760074313808) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 113262784528428) (lf 7969903274725300846660) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 109963242799148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 846758100181942292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1810621) (lf 6936804511016068513804) (lf 1810621) (lf 1810621))) (node (node (lf 15100813457) (lf 927853686511222860) (lf 15100813457) (lf 15100813457)) (node (lf 1026930679425286276) (lf 7896026217641687826484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 909820589593149482) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 9002812830075578630164) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 7453367392674450538516) (lf 1335429)) (node (lf 10847144912193109426215) (lf 131954482479188) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8486466154191170060422) (lf 8043708256622689763380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 882810542271004722) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 6936804527508742930474) (lf 81000834017446539126980612)) (node (lf 32439284424723) (lf 85767544471580) (lf 32439284424723) (lf 32439284424723)) (node (lf 113813078204559) (lf 136352864600148) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200673872) (lf 945863680263340100) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10537312389) (lf 864780749122306076) (lf 972878680488017976) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 837769590141796392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 860280996711710732) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 990910678095855704) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121508719763613) (lf 123156980588590) (lf 1098987168514834502) (lf 121508719763613)) (node (lf 12685107357) (lf 113263120072748) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 1098983322371915796) (lf 14832738461) (lf 14832738461)) (node (lf 2023615) (lf 7969876222341210996748) (lf 2023615) (lf 2023615)))) (node (node (node (lf 172037) (lf 3408193) (lf 8117513229723985657876) (lf 172037)) (node (lf 1400875) (lf 702640709391581200) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 109963377279030) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803273) (lf 1098976173398679602) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956875) (lf 3457393) (lf 828760193340211250) (lf 9731956875)) (node (lf 3825639475) (lf 900825489059872796) (lf 3825639475) (lf 3825639475)) (node (lf 1728595) (lf 1008923977966075980) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 108858027147334) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563860629) (lf 100066497314856) (lf 882808886426894396) (lf 14563860629)) (node (lf 106115288719541) (lf 136352864600104) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 1004411577950584844) (lf 123709622509769) (lf 123709622509769)) (node (lf 9187586568371679461560) (lf 6124985642184786214924) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 778255) (lf 123158390030390) (lf 1044956066809086032) (lf 778255)) (node (lf 11806208975238779568160) (lf 117653516222508) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564909216) (lf 1004411579695415334) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248952513) (lf 1098955282677628940) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 6936777503711955402790) (lf 11208351879)) (node (lf 1053944579064422562) (lf 123154966347792) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634004080183119200394) (lf 109963645714490) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 1044957721445335096) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187983) (lf 3416479) (lf 972875381953134642) (lf 1187983)) (node (lf 103916265447603) (lf 9150503880653881835548) (lf 103916265447603) (lf 103916265447603)) (node (lf 981902380672499858) (lf 1117010363385823316) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114357) (lf 972888583004946506) (lf 16712114357) (lf 16712114357))) (node (node (lf 3959660571) (lf 107214463729708) (lf 9002956967253887303740) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 136354475212840) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825607806998102042) (lf 1044912086343999500) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846332093) (lf 8560036924712169029644) (lf 16846332093) (lf 16846332093))) (node (node (lf 8191210140627507527822) (lf 1080971125838446656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 1008906383766503470) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1044957720237375526) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 9002758786880050085908) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10403029131) (lf 3195219) (lf 7748515307749944885286) (lf 10403029131)) (node (lf 16040452263) (lf 1008926172962832400) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 1117015865776078912) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 1004421476776607804) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 918841536031588368) (lf 8560136028093227171896) (lf 14161207443)) (node (lf 31339772796967) (lf 5637505064) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076821) (lf 105015306608690) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 120952655151184) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 117660831105068) (lf 945863679390908484) (lf 51129237020685)) (node (lf 35738222026797) (lf 837769590141796396) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398294605) (lf 1004410478975811604) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 7748461250260765179916) (lf 1056879) (lf 1056879))) (node (node (lf 1466531) (lf 123158993854540) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 900825490670485556) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 122606955659306) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 7453313349478921994260) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 8117450179329202356244) (lf 1335431)) (node (lf 127005875364007) (lf 123159665205334) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 981883680853753908) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 909824987639660594) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720901) (lf 3318163) (lf 9002839863767970807850) (lf 86321394720901)) (node (lf 11289920813158069854226) (lf 6641611578635998052380) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 999912930287337614) (lf 123159933681754) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952553) (lf 1004421477313478724) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838921751) (lf 927848736091652124) (lf 7969939296925250109496) (lf 5838921751)) (node (lf 31339772813353) (lf 123157516566568) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 801717705861644300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283625) (lf 1044953867785855064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730829) (lf 837768497676632116) (lf 1044946171204337738) (lf 121508719730829)) (node (lf 12685058205) (lf 15034023980) (lf 12685058205) (lf 12685058205)) (node (lf 778327) (lf 1004396186532397094) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 891789697402585100) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1220741) (lf 3522881) (lf 8560262109091584475156) (lf 1220741)) (node (lf 58827831877675) (lf 702640712344371216) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 9150503894947532996662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 882806688410271800) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745222795) (lf 3178869) (lf 9002839868166017318962) (lf 11745222795)) (node (lf 33538661834773) (lf 9150449837458353291292) (lf 33538661834773) (lf 33538661834773)) (node (lf 63228026200147) (lf 963883575726997582) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 972886377539240006) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319061) (lf 13423370280) (lf 7453376421863937851452) (lf 1319061)) (node (lf 136902151184567) (lf 1080976068271767592) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384969) (lf 76972189941772) (lf 14564384969) (lf 14564384969)) (node (lf 8255135803) (lf 666609716033650700) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 109964250529850) (lf 9002984000946279481426) (lf 1319055)) (node (lf 11806492703664705568800) (lf 123159664312364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 91265841102886) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 8560262104693537964044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 828753596270444582) (lf 13356032135)) (node (lf 4094009387) (lf 1008905282241593360) (lf 4094009387) (lf 4094009387)) (node (lf 44535388921925) (lf 1008923976758116410) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 882810542942093372) (lf 15772246187) (lf 15772246187))) (node (node (lf 1319057) (lf 3473791) (lf 7969939293626715226162) (lf 1319057)) (node (lf 134702859460787) (lf 1008923974744850460) (lf 134702859460787) (lf 134702859460787)) (node (lf 51133264076883) (lf 136354475212884) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 1004423676739420234) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 102259078152236) (lf 8560280145480326545468) (lf 10537361547)) (node (lf 103916399583387) (lf 837765192095219756) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139083) (lf 1099000914021089292) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105589) (lf 7969759128750899150860) (lf 2105589) (lf 2105589))) (node (node (lf 1319069) (lf 13423108180) (lf 1319069) (lf 1319069)) (node (lf 11953940565911115702338) (lf 123158725509166) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925283) (lf 1004400584847409194) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 9002776801278559600660) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624270987) (lf 3342675) (lf 972868784883367974) (lf 13624270987)) (node (lf 12953444497) (lf 810733698323644444) (lf 12953444497) (lf 12953444497)) (node (lf 14832738501) (lf 981896882375311436) (lf 14832738501) (lf 14832738501)) (node (lf 16040943823) (lf 1044957721713770556) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 123158389719056) (lf 7748515317645549535288) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 136347495268392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045637) (lf 111063492976714) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 134148203995216) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736280084) (lf 15033983020) (lf 1098986069003206724) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 1116992771199516716) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567303803656110156) (lf 81370236452884) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 115457138689183988937637950) (lf 9002839847275296391180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1315106070263595048) (lf 1117004870861127756) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 12027736550504384708614) (lf 927851486481334324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 972870984376451114) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 8117396136133673811988) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p37508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c086829f24df204c3ed526d815e1e9c3cf526b87ae16a42d38418a4cf1ee4933472d8e3a1cb43cf526980e6091a409c8d31025499e2d181f10b6d499607e84dc85fb0ea417e526387ae01640638418844f07cc02f8277044d498618088b6a4bf01ec22a480b91b6202a3f2c8d70fc9480e9018864815f1d0c3a085e4815702ac00980aea4bb07cc113525b80f6115a45bc1f3116d49662fb87270c75495e0ac8554a4a719cc104826ca41b16a4063920ca4a301ec22c52498bea194c33652458e7e056c1aa52418cee1e7a91fc5a5075e1d443cf523b8d7a03f415741ab8d5a179437286da835306a40dd81aaa4730b1c28280e3021d48c62f68202a44b181c02683fe90b702042ec85d70ba609740b2802c8b8b171491f484f81e21f16021819902391f063f888431156080c1f286c30c4d1cee3a3879e8e6f1cec3c187368b8b49243e085c5222201ec7bc911708da1f12402d1fd108517162e287bd88be445a2e2c7c10bf644ac40286a7223e17142e1806d0046179c2e785cd244a210c3de885b0882153426d48058f8217f4880884f100a426c03c808524a52016427845d0bfa440492287c100da008c00985fb2256179c2e885cd246243cc12f92550fe21ef4402923b1ef201ec06d9111015e119432691270492066c1a6834f05e648e291dc84f0bfa48ec8805231a4623de491dc46d222d48c622e801300f6036c88880af08ca067c893484f8bfa44041e687c100da008c00d85fb2256179c2e785c91c9e489442187bd10b6228c3e28f7900f601e4888909b0c9a171c220843f0c0a153424490610c06442c20c85d10b9e17342e4822909b6489a3e2c5e70bf644ac3e085fd2202489442587c50ff24914011801b0ba217349189111109e426c91d82010406099415a82c521e6490485c484f90961f143fc88430f7a20142fe910100da006c2e885c924660984326822f048e213c83052319c9a393c042808300fe426c1309229245e3ff2912c3cd07c600d47bc80772461213e13382268f8317ec895884f244a1f04924524d8a061b32912c5d10b9e0b541628ffd217200fc078802c8f831f0422e85fb2256173c2e5924d0fe21ef443a9251007a00fc7bc8ffd08ce11c42829111224e489422c5251a49a1fe43e2884b00760f3442785fb2256179c2e885cf005a49447fe850507c9494e7bc8467222149463fc87c510960f342fd912b0bce03cc88f84ed07c949363e0845d0076213c2f38203040a48ec84d82611ef21f7601e80db01511f0601d83cd109e17ec89585e70f8200f401f8f791ffa0b54916884b0f8a1fe4914820304c248ec84d47c18076213c2fd912b0bce17442e7802d24a2212442587c10f8a1f743fc924d213648ec10182d524a5493601d925701c23934727925521e609847bc924d01b63ff405282d50a0a05c40875257840a48a4929c2c524a63ff292ac2d104be0812929c0f1217149461e6922d07ce3ff427680f3223d493e0ef8152a49b064c0cc80ed01a60292427c84f248b00ec924484f909e4912925c26701961a2c145419383260364052524580a64184028804f003a17ec89585e70ba217347268e4f045e080c15a82d505a20b147fe90f321720ac41ad9244909f007402480552216213c924c5fd2201213e3fc87c510961fc43de884f0c060f3c2fd912b0bce173c2e683ff07ca141c27684d9223d48ee2e885c9045e48ea923c7c111861b32922c13f03ad490e3798131062949061ac82b0a47f17d4894523d90b6234c421523ba0c209bc1135239856242e291bc01b002601aa91ac85b11a61fc2919c03504c217cc1005231879a48b47fe8e4d1c9e0f8c01a8f7900ea48be09f813303ad48b62f780390a0a0f9a240c48107e11a7e34f86990f3d48ae27880e5021d48a62f882d50409489e37981310a4548962a68559223e0f4c35380e50995488e08792218fee487e45987dca43b1c5438f879e919701141f6481d903a236c465521b8e8a15ba90cc0790149485e2d185b68e571cac3cf5215828204d40eb521387aa109c1f752118e9e0daa907c07904de0962076c0ef01da075a906c6870941482e2d48687094947960fb82e123c94826354829ea40f16a42504857913e215a902c77f0d2a2364901c8db11694806469885aa3ff0f541f851fd8f7a213a8f8c3d523e147ee4698804a3f3214442e4829824e075a3e3c7c7105121ee3e0887a800f001c00091f78c060ff28fac47f07e122b631387bf8f7e22b240cc7c1103121463df8850a3e70f541f747ff91aa1ffa8f8c5ff07e1205e078811c8ffb234c3fe4807902e232440351ef8c0a189a8f6c0f302391f5645c87d4a3d704ac097802c825304b4094802c8247048c090802c98671d140b1856e916f017c11443bd874a0ef23e4c7c9116e1a4a594c2d901e20aba590c08d01992c6658c832b063a0ca45904b19963230cc18f8b2896330c841968b18a3d30dec62751e7a3ce137c27990fea3cf4404273911ea3cb03c435982aea3c706f40e281a6a3c3057c0b18458a3bb06fc0e381a6a3b747748f091daa3af475c16482b72181478616682b7218d477616491dca3bf153c4fa51dba3b6477616882bd217d476e85a82c521f147662538c8ca3af42dc15e90eea3ab015c02d81d6a39b01148e651d3808604728e8c4e109e640da8e7c3cd09f60f828e6c47707e1) (ReplayFast.packedGroup 6 0xefe1d283be84d70eac135444387a2110a1fcc3cf07f10ffe1e783fe85ff0ea417f426d875609b221fc3d1087d0eee1d283ba87730e941dc43b7874a0eda1f1c3cd07c5210601c91ce87bf0f341ef43e7879a0f9a264c3d309910fee1e783fa87fb0f3c1fe4401879e1002262c3d3098913361e984cc898f0f4c26345558b3a1552248c5a1092120fe420883e905f210441748239082208a3ecc8410fb106e645081b88fcf22843f348339142225a3ebc8a10fad1fee41987fa8fa320cc3e8400f913e003a447c89f111d21c644f88708f9f227c3e7487d913e21f2408c8b91021200e45c880291072334441489591ae2252415c8d71055229646d88a48f87236c3e1489391b6224a432c8db10c922ce45988c2913b22cc44e488d91662232418c8b31061209e45988269137232444d486d919221b242fc8c910bd1f3646487cc91132354444486b91aa21aa412c8d51049228e46988a28f77234c3dd487591a621d23bfc8df0efd2366471877e915323743bf48a791c21dfa452c8d90efd171e45285c69147228c2e347ef9152171a3f6c8a70b8d06e63f781b88fd71fb40dc47c38fd606e2007c7c3001d1eee3dd800ea5ff011c8ff4355874e0d521abc3a706ad155e2ce85568aa716742a9450d8b3e1432287c59f0a1d124e2d08492887b0f4421e444187a2110221dc3d10875132e1e984caa3a313ec8e852f183ea4bc28fac3d523e94b9e2d292e6a5a30ebc96843ef87aa0fba90dc5a5243516de2d185b6a54f0eb495352b183e64ac2240c3d509014a2e2d3928a98a707d462952a9875e4aa294ec0a125394ade1ed92b6a5430d0c95052618c324982944c64d251149ee061927aa4bf0f6492f52658d7a4992928c3d924a148b61e6922ca48b0e9c922525b87b2496a912c3cf2449232e1ea88caa5fb17e49095211875e4842619c58f186509f61d9827c894b16a4252425583ea095212cc1f504b1095e0fa8256a39b0f648e643ed87aa0fb22b5c5a50ad50fae1ea83ea88b70f6422d445587b21152229c3d908a52ca60fb8b28893f16a424f449d8b521272251c5a909450c4e1d88312862f0ec418b431987620c6226ac3db09a90dc61d7837086d70ebc1b54369875e0da2114c1f3045108960f98224845707cc115425b83ea096a155c1f705550abe0fb82ae89bb0f6c26e44d787b6135a111c1f30445105e1eb84168a4f169c29345258b4e1492291c5a70a450c461d88310862b0ec418a42b383ee0aca156c1f705590ac60fb82b084bb07d412e441987ae106220ac3d7082910461eb841088270f5c209445787b2115a22cc3d908b1136e1ed84da8a3f169c28f45218b4e14821e5c3ad079516ce2d185b28ae716942b9456f8b4a15ba2b6c5a50ad915c62d28570a3c30f648f045b18b4616c22d7c5a30b5d16d62d185b4a5cb0f5c9725079868241e296ec53f25b94abe1ed92aea52f07d494b52278b4e489a91dc1f72475490e1d89242a5f7011c8f842278c32089a97cc03907c94bde0728ab4a10f049c8434821904222164508884903f233440f52f58d964bce1f2884b118941f60718ab49fa33f4483e52f184e201f412c52ef8fbe2312976c05725c24972975c6170c1e1cca8fac5fd23e94ba633086650bc94b9e0b5921aa5cb017c30c8418a5c707dc3a3874105654b8606180bf00590f961e683e4a5bf175c010925ca0f30ec43748125062941de83b84e309fa13e480d5077a0ee13c4276901ca0ef40d4282918089b30f6c26c4fd3a0ee41e42828fd2a0ef13f427c8fce9fa34b7c7e8850520ed4b7e27884ed1f9d4b7609392c482ff076c1bc815702fd4b6e2789182a5b314142789184a5af05ac05b81d6a5ab17d431f47e990821fa2969c15b0e7e12e42a952d18e8e0daa967c52b16990fbe02083eea59b169c2d1854aa597183c31f46778cf219dc2f252c98762049418852c78c1e18ea940c26f04ad2e2e811918b09ca461a55fd043231e13bc8e14ab5879a00e4086928107c9136635e84d8953b2e2c55f8ab506ee2a72962c5a70dde102429250878b4e22dc95886ef0a4941f67eb908709de41f2961cd9b1e2a13bc75852c1a02a455c277913ca57f07ac2a2815289b303f426c4c5387b2197c2f24b8b98a62e4c1bc8b8aa57b168c2a281eb0f5616ca240c04509010db61d7836ca577136c26a812b0a7e14921f8c47307e14ae60ef81c503494ade07984daa56b4ab495852b3856600b4126816906dd4ac60298228a55f16942d384d4a55b185c309879e98a70dfc1c28c52a5570f6c07984d8a5531d1c1b652418f524902953c7ad07954a961ed84d8a547049418b4fa19f423eb42458fb6a5430eb40f4839b07954a7e058826ca53b07841cb859725310dbe1d7836ea5370ebc3a3836ea53305840d352978cbe021412d52958bd6189a122c06f04894a4e34286810bc914c6284853087c30f341f0529180de09222dbc7b50b6d4a3e5318ac1011a2e528b8c46f08da118c8b8528d8f161e0439c528b824e148a944c0730491212e44f884aa50f039401b82d509e248a4942d22102191f7e44f87dea5070f342388177245a48e4940c84d0fc320cc3f048b78c3222da93fc10502fd49f62fa860f015d49ee3c8878d044209f2250c5a3017a128293cc3ad0f7207c41e552778f7216d293ac673075602c41355273a3f61fc2938c6a909fa)) (q (ReplayFast.packedGroup 6 0xec435286a7056603f46e1543f87660eb4a1ec6a105114bf602392fca82750cca09543b83fa50e63e68096a86b50cc1d783ad286a2e02a19c25f2865504e1d783ad170250a4a09543781b60a1aa14c3af076650a2a1ac34f28673674a18c3af07664d22a17c6b305591fd603780988f9b1f343fa542d8336474a410c82105fd50ae3818696a85301e412a5427821a488491854258bfa11fc1f554238bfe0fbaa0fc037283b04349108202a837180c94a54198a224aaaa0ac5ff281710a41f75409807e17fc21491f29797502c6d094091795503e10286cb11661fdaa05d40f17970ec41d9940b17960ebc5f38b6904724d246ce5413869e3672a08c42b2831502ea099415283637240a28d61283a50442f685f1281550763ce879709f613dc27284fd1b5a373c6e18dd90bfe010435883ef23fe107c2c69228a82350540a28d61283a00dca0986f72822043490f87df0fee2314102941f1b42508c6ec86a90d95508e1d983ad050e036c688826528431dac6d4541f875e0ec415686a50d661b2c6ec541d875e0ec407080e305563682a0dc151282b504c3c48797282a1cd43998549283650646d6541b875a50446d294130f121e5ca0a87352836376428281471ac1506e587832317f150662fc83eea82b3694a0994110f1207041d69415064608cc6e98725242e2feaa0ad4110f120704a0a92171629505e35892b6a82b5044a0985491611504ea0883b1075a1a5c1a58da5064a0c9c583540da81a1ccaa08d4091b42503e15b82c31b4a05146b0540d82921cc2a04c3af07625022a05cdd30e4e3762a04c2ad277a1acc6b082d51bb1501e1d883b3280b014c11154038f4a4cde0ee9336a80320fc46c53ff99424ff664684ab14c94fee9a08200a34712e4219857723454d6635d9358a7f33fe416a911ca7ef00dc0fe53f58f6a4c1a9f9c1ef0b6d4fc60e28572a7df02840f081a6a7db05b43a8856e817302dc05c802ca7d71ec40f253e982be05749f3c06500c200b29f2c1eb26e71eac9b95311a6220efa46bc1f111ad07960f285b2a7c707bc90b42ff8dc2047c17f53e18be60f927a0c17902f63d029efc1310a4d4f7636e870ca7b705740d040f781f603dc0eb523981f248e29ecd33b024a0b740a953d782c20e4c0d053d594f612a466853d3875e05840eb537d818a19ec9be53d182c20dba9c8c2590cfe4e42676cced14f612ac66853cf8d0e031c25153b5823e4ed29e6c2b5277a476a9e5c357278e0ef29e4c357278f20ac41b53c580f24f0a9d0d3a107c54f0e32a8258a6bf0e5c9af53c182c24aa29b0c6b30db549fe0ac857924fd190e45293608c8319042e48642a77f00f405253bd81e20aaa9ddc1310a494ee60938524a76f0f6c1ec856ca76b1b8417e444b889605ac2b853b383b2023494153b182ce075a9d7c7810f0a15c49d6c1c7240d4eae02180a4a753049c92b455382b2154a9d3c1c70ae14e961f1809727471f4442653a18c4e4e7e3df8844a73b07949a5539b808a47d29ccc03f254600b29cbc40309394e568ae900f0a0a44ea9c9c1ef0f5616d29c8c65f240d4c7e3a2931ea71f1ed498e538d8ac2075a9c5c407093d4e2624280aaa70f15149335385824a054a9c1c7ab25a54e062e585db0db54dfe0ef81a4a6fb101c251537b8cd20a429bcc403085d4dde2fb86daa6eb1eac98e53738b2216d29b8c47924194dbe0f28593269506061de818126db1f9c41e536ba6820f92982c7ab26094da60938526a6cf1adc37a536582ba057c016534586ee4d129b1c6b12555219e44a8866a6c322d4349535f82c24a6a9aec3f309254d6e375879e892310cc33a8490a6b31adc3cf53578cea09aa9aac62726a71efc3f95351806a02629a7c15706f206029a6c79304f94d2e3da85b4a693195412b53478bfe47ca414c5a710514d160ee8091266d4cc608b9330a66b1e9499a53438f56164498353418ff621322aac73f0866155299fc129062d4cf63a88572a677049418a53398086029a99bc3bd2622033a99ad319266722f4349489391261f8a998c11300594cbe307932d80a64972995c1cd02a54ca60d68356a64f1ed49694c298bfa0faa34bc69718514c960b18570a64719c424853218c32105a34bc7ab0d2d4c7e2228570a63b07ac2da531b888a483298bc16d0ea215c2605c7930a491a5e98b8c0a8d231a5c3bb8690a633076c98a5317a5a630a298ac7a507794c4e35686daa6231f5c41e53058b2a4c12987d20d05154c362fb863ea61701ec05653098e8a15c245ec83f11794c1e0f785b4a60b07942da5303a54601aa980c8650fa54bb633a826c8fb3183c958469581a21f6434a52d790f62122969c545257707ac90b52b583ca485a959c07d010a481a951c04f00a2075a3f6c00f0fd94a7e2fa863a837306e44535283819e1a4c3ecc7d911794a0633d84a2a4fb17bc97a52779166171a934c5f5258d495e2018524a4ab02cc068524181fa1af4158523983ee4aca3e0c5ef0f8148a61ed92baa10f07cc843520f87624a8a8fbc1f32569473e0f992ec971741dc5c54b2183b22c82471c5a525ad23862ce92d291bf1d0c92048dd83e64a021f8c3d907e1236e1d5929e91af168c93b48d583e649f2469c0392505233632692689193167492b48c3879e47da45cc037245122862f89254832700f40c9489f807248e244bc1f5241d) (q (ReplayFast.packedGroup 6 0xec41d68be717d20de45505499902622fc3665497909a52563f0810ca48f491c4245493917e1b1aa46c7fd043108eea238293150608ec2f985f11a5a3a54a178ead056a0b6c16f82e1285238f472f8d731bca08b401b8f1104be4fdc3fc87df021a13ac3b48ea0847708ec6d25479802a008c054543f803602a2788c0e128f108ee11d80db287e3552772c3af07621acc16d82ac9c170b54a1742438426090c451423b95060ebc1d8822f291e00ec11d91e5277a0ad416c92310fe61efc54186050c3a4a540a38da89b0713b438286ca8477523c01d8a83045e511c1d783b10476360c6858e0b09da365c35982ad056a3b92705c03b1506181411783e5108a1efc705423ba91e08ec01d8a83045e48c43fc884b288e3c446888d429e2300ec541822f1dcb48c43f987bf15061814705d48d0c49344627783e48477523c01d83cd150618141179447075e0ec41d982b505aa0aac15680e100461a942ed86b304ba356c7058f1109de344410083e51086228c11d823f17b134461e687f10ff221d4451884b099619341f3854d1dca1174688549188fa3442a47d4371a59523634583b3075a036c146548b8a9e1102a44d1fd07f9521e69682611bc95216039864d091610faa41cd17284e34e2a40c6030c4951fe8fc843ea8fb1ac495252138bee484aa3dd451040551e607283af0762511c15986b31e213a2603780711bca509c7445477859a080aa3ac5ed0be63a9aa39c6d70e6551c62e485d30cd92a0ea038a82a8df0ebc1d880f1056551ae35486cca8b7194c92d54578ab2135283ec50520f9512601d94490405514e38286968c474d4c31154498fe61efca0d5441a6d6080aa17c3af07623ab4a178e16a86701bc04b5427875e0ecc32f808504b94d569a986249e63193421f4f1d8f761fc41014dbd8bd20b1c6de4dd990f621526e9c5ed26aa48c26e4c0e30586509a6dec6a9282536e600787f89b6732342548a649b5b186402f822a9b5336a46d68f230e0a3c726d6c7090e0e3cc26d4ce4d1caa1c0c72c4d9d8c6e1cc26b0c1990ee134463299250979717f48ff4a839b9235845418dad1796011c8ff8a830bfa36b25e5ca831b5a2f2c0199456979711745418dad075e0ecc2fe848308ea34446dc8bcb1b66191432682571b392f2e6888da9150636b42fe8bcb056a08142f6945b1ba536ce0388dbd150636b43f89201087e122c6d98dcf883e0fba6d4d43104c236726d2c3b3075a0a1a541d4491b9e2a0c2358dbc950700ec2f994491b9e37246b08bcb056a2a0c27f8dd905d236a4a199452950700ec2f98dc91ac22a0c5e582b507ce213442487fb1166080c10294331b520b8c1748da51bb20cbca2086caa8932f2c15a944928de36b42f9803b040a1fe442583e328de36b4a358dbd1b923584236845f1a2236e4021819b261551be6e4946d1ac151ae6e48d6128d636b4a36c04723e951ae22e944917960ad4a34c5f30076514e10294518ff2212c1f15421a6d60812926c60307f13726a10924d1bb214146d685fd1b91513e2ac92509b9350849268dd90a0a36b427e940b1b914936a10924d289e00dc5e582b528a21fe43ef9453020d519e288946580aa105aa31c0730c9a1102a2dc42b07dd5086a27803717960ad4a108dcf250a5146a24803717960ad410285e70be617b46d68dd308fe510aa24d4330ede36a2a10c3b3075a50846ec9451289222e2a28d4211bb251042f88bcb056a50d692387f6a84300dc5e582b507660eb4a1a8dad0be650843fc8205289350c46ce8261050e036c6885421a89e00dc5e582b50fbe043c0bc9420a86b17fc020857502021e6c0e98789038207241f791ff2816107c2d98db31b7a128c661848b1b7211dc6888dc3834605dc56e4a8397960ad4a1f8dd30bda516ca1a8037289e08143fc87df021a50d46e18dd9150649366e7850109ee36b4a0a8dc89b872a0c6e7943f1ba617b45e582b528b650d401b82050fee22cca20924c9507370c541939b1b592a0e5418dd928b650d4282945095072a0c3b68da89b87370c6d6944928bb01048fa54499a22516ca1a8101038207241d68dcf034605dc54854138e0613f43654dc39a222a0c6d48dc308e21dbc6e74dc3a87e374c2f6945b286a00dc5e582b5040a1fe45418da9109648b43b58dd89507516ca1a8101038207241d68373150634440d08175152136861d783b30caa47d4009825c95072a0ca098da09507511c6e19449287e374ca2e8dd917960b6c6d2823306e650d408081c103920eb468881a102ea2a0aa24d45d1bb250fc6e985ed17960ad4a2d9435006e08143fc87df289e512408784ef09d636b4a308dcea89351746ec943f1ba617b45e582b528b650d401b82050ff205e46e7944909de36b4a30c5ff090151761b9943f1ba617b45e582b528b650d401b82050fee22cc08086c128820bc4a238dc309e21b32a1acd611796517416c8da105c650d46d4545f8fee22cc363545d9b4a50fc6e9823328b60eb4577545ba86236741308d11286f0ecc1d69436a8b3120c8ff545789063442a2ac42707d5514e3b58da902f21da46e754498fbe5122a28c3ad171d510635494411b415126a24944f81ca038c6e194471b41513601b810ca897109c2fc83eaa89300dc5e582b50219511e1d783b1288b03f435e82b2a88710ac1f548cb8bf2109c4655441875e) (ReplayFast.packedGroup 6 0x53362d185a7193547bea66866923dd5336a6694d10b4e01a463e54d18b46169c2d48cc929723b8c2d185a70b4a10cc67054cd9dfa52ce2d185a714ea168c2d385a9199212a465b51ef9dfa34ae2d185a70b52332467284ab193601a453a42bf9ab20afc6a68d2b23de1c246af51ef857e353469594c3296635642f591eea9871384a648d46a96752cc6ac54bb81e613728f7d1ef115e212c01d83e4a96708cc6afc1451a4934ae15f8d4d1ab217ac3c387951a1e00e427d83e5109222cc6958d5f0e621c0ca5982d50d2d52ce38182b50d9d34ae6878d59057e353427d80390bd60f9442687e129a61dac69582cf021e05e4a6642bf9ab217aca5d8d2b298652cc0a38d0f007253441f288450f7e47bc37b82bea9a7169c2d280e101ca038c6a38d210d7a137215fc03929a20f9442687e1057e357c1698b0e857f17ec36d87690d621acc6a98d471a4205e407282bf021d53363b48d52a993169c2d294c8a96752cc01c81471a1d52ce15a8d59298652ec2f594b3299a5102a68c50509de357c6a394cf8d624abaa66c5a7028e343c17584ef09b2351aa59c2b5298652ec2f585a30386072c2d282030ff2212c1f1845d297252cc0a48d53299706842cc54c981e6135aa63d24707c953161ed9264a97752eca61c23302a23492a5dd4bb007617ac1f1884d0ff6051c687876b1abe530616a8202a97f1dac6af54bd9a6e4b9468a54bb88ba52e4a59876f1aa552e62d285a9296f194c22954b580aa104a8f7c5eb0b4e16a4a0d8d3725ca47bc68a54b388ca11c469e54b18f564ad2a57c069052152b63a8816d06dd4c8602f9320a9530e5495454a78f5e1ce239dc7a90e7549be07186a9058e043493782a0a73f4e7c31254a58bd2504aa4dc34d04b552560268218a91701c4234948aa90701c4072817708d2153c08787db240221d422085c309954d8632a9360a86b183420a4d1d84ca34721ffc4c900160ffa750c4b70aea3a829efc2d104ca08129b0c35904b54a1e381852ca4470b4c0ba922a9e3b1d142b54ea18ad6153c2348cb09d37153c6584d5b84c24a1a6aac6550cd9353e9158d438fbe23143664d3984de4f0a699c6250d1619b2691c6ef0bc93476167817524460812685c65308ad30ae32f8458829f09bc92e413d829e04f40eb4bd982c615ca0dcc7a303712f561628fe697a70c04114487fa92a21fa5e6c1270a41264e37993de9013015420c47ef8076081214cc0eb057a0a844c98204849300dc1a780e3049220248fd88190fe20a842de820484830b849b0400d9a3a003415e876b1a4d084e96b83e6801b0034693876d1a9e0ba42f9803b1506084ca4182991a861ac412084f31a920524a0c8d231a660bdc1168607009a080c10d87ed8ffe1fca120c3af07622fb45fa829704810a6627380eb0481084e6a78791039210c42b894171a86139ca4d400d842600340a48d4909e61fba006d4a9007617cc10287f123f6204c109800d1a2e509c3fe8a830f22072469182f7045a0a6414f86a50d56350c95b829b8ed215c214cc1f51506002c075821b1a86180430283db0d6235542fb86550bc90036541834f251234e400682f71a4605246a484f309c2353c6a186b1047b156495b400d853a0a6c2e1800d0491084e01d85f3295208143f883cd15060ebc1d894a7069e2f3461582e705ee348a107c23b04261fb470b8d73006e0b0c071823d1d36083c14c8b6316fb1dac7564b638be21aa4101829f1327204c3f84299950608b40a88e3c841f083c74d823b1c2e2a0c17b8e3d05323ab4281876f1d410a661d883ad05ca5292107c23b1c2e0b0c6968a83075e2df417b8e3d041e3c7435482991d5a0b945fa420f8476385c5418d2d16fa0bdc71e94291bca038c16183af07662f4c5ec82e50532083a11ecd2d2852379411d8e171ae6038c16183b31a16356c5ea8b7d1e3a2f4c172820f9d5a17c41d98993075e2f6401b8a8316c650d411f823d041d3c765be94291bca2a0c1d78209286a3ab41728f1d17e950d601b85f1286a080a5bed42916fa37926adcd7309fa13dc6ad8eac9a1735cc3548ead1a1613dc6adc76d1d41342e3548ead075e0ec45ea82e517da0a645fa4bd58a52073c0e081528fdb084ca1b8d0b047634745ea94a6841f083410787ec97ab038c16194ad048252bc69182e517aa356aa57ca8305ee2df2120ca83075e0ec41d98bed17ea09045e954ad8a0214146a7876d1ab506060ed8180a50b0a6410b4bd581c617cc01d83cd15060ebc1d986a9250a22e41018b7d041a083c1048bd9047a08fc3f6424184822f5278ec23916e52f562f9803b079a08241088f1c96fb0ebc1d883b318562f5411c8b7ca50b038c9424bcf81d61aac2654213842650dc6934bcd95060ebc1d883b317da2fd45e982990485084e11d81c1039250dc6968d1d1a16068401d85f3057a52a410287f10ff21fec3ef821305e2038c5e6810f0a021fba5e6c1790fdf1da46a7421381c60f3455094ad0fde0d3c1098d168fdf2a0c1d78bcc84272a0c1d783b3075a0a641bc8bcf042608443f787bb0c8a01b412e54ad81c6041aa55c3af075a2dac5b68379151552a612f94a7a862345aa52c7290695528e41f88d0979b0ecc5e6820916095266a4c82a0a89f11eca27470d8f461c3446894a1907e0efaa4fcb77293b2d7c1048aeca937153c60f4aa1875e)))) (q (q (ReplayFast.packedGroup 6 0x12c1fe550b8b46169c2d48cc8a9e7169c2d486050c0635949728d78a9e31aa4362540d9b3636446bb84ff097a1e1c2d187951b1a3b263988cdb8e06337a653cd9b097a1e1c2d18795194e363439887032a15329e6538d870a9e36042148cdb183635e266dc5a50b52122c6454ca7a55e1734a0544c39d42329c261940d1d92336c21487870f2a53cc9664cdba9921e1c3ca85a50e6253c4a86854f09be336aa86c5a31e2a542e27a8cdea9e316947938f0709d253c2764cca71d425034a6481470b4616947648f271e2a137ca7f4ec9897a1c0c7648f06a81b12f4774940d2a161c143818e4502923b6aa06c7870f2a5032a85cee929923b5427495098b46337a77ec5a70b5218143018dbb25ca3ad2261c1471df90ffe2e185bf07fd0fde26183f70f7553662d385a929b1540e2d385a90c0a180c6d892e51d0d3bf66538ea1097a1e1c3ca87311dfa3a347588e9f0e0613d4a81854f2a0f532474c55038b4a336a77ec7951d421e1c3988ca7097a540c77e87050e06051472755058b4e16a46e692e51d81540e25e8f270f2a1e1c3988efd0e1254060a28e5ca9ff153c66c54f78b4e16a46ee92e51d993bf677e8ee91e4e13cca6485a51e2a53c62a78cdaa977169c2d294ba9dfb168c27f8cde996303c41584ca79d4200cc79794c91e161a9c25e85e91dbe01c4a7894d71d4a13b423385a70b4a16a46578cb1194e0f9c26184391dfa210aa78d4f11e5d53ce0a48732a9e3532478594f31d4a17f4a78940b1e3553c627194f0a9e702241ee84869e6b169c2d486050c0637449728ec49d43022425e8f3529e63a84752848729ed3bf690083d11dfa10faa7bc467006a12f42f594cf1e1601c41e885a70b4a16a4a7b8caf1962329c1f384c1098610e44218efd8f76228c02483f71df953de23394cf1e1653d42d385a5175612e45d454f584ca51ae3b58e7a9d4353cc03894cf0f1e11a4a7a94f70bd600d4750946b07c621343e894f901320994a7ec76b1ce553e62d185a50af232e2a35c46928d53a862738ea0a9ef11a4a6785a30b4a3a642a78cb8a9eb022424354f3a99e022476a8edf1d1a11c4273848728d7168c6594f35a99e168c2d385a9282a51ac79a8f1b1e163be460d8ec50a12122c66454f18b46169c66a85092997306c7624f35a99e168c2d494cb1dda3cd4a788cc29e6b3bb40448f3529e3122c60d8eba9e6b168c0e181cb0b4a16a466585791e6a2b62a65c54f2906137c77985a30b4a16a460d8ec10916332aa35c5a30b4e3b5476d8edf09be33542848c1b1d694bbe2458a70a4d7023453b4f358ed6069a795c76b1ae13c862f6803304093c3e2a78bce9dfb18049358ec49dc70d3c9444eab8d6603c417082b09cff39ac15e8dbb1c8a388418091e48fdf17cc3f74e57a8c2168c0e181cb0b4a4beca654e318a123352704c04d0c0e0ff26a7c6a71a9d365602285fd28b135662d385a509ae4abc00e85d524d51fae44187ea9a8701549354c1b8b4e16a460d44bd897a35642d385a51a863c3c1ed92652992135c95794cf1c62365400a80e10d4a173479a82c71c123cac2818e7f0906395a73fc50323fe395e75585ef1569382616385a30b4a12149cd94f50b323aac0b885ef0d9a4bbc44f4d43897a35642d185a51cae3cd43538e091e5612149cd85990ede3aac0b8819b1cfe17bc2768d9505a600e46a181109c13395c79a8e0929e53b262a784e928d5395e3b48f2b097a35647048ee30a9e51ac27584e71b2a3aac56dc48325f512f656d84bc9837015420f841295b71da47958e091dc6533c78788d31b2a53c426f81471e41234e04481c30396169408081770346153c2758ada897b382477180710f0e1e5479a88d31e563bf4a648f0f097a51b475584ed1d9200d42f791ef056a0b344218e5702923c843988c1a9d935324787946d1d5613b47048ee30be200cc76491ef88ce0f9a764c5f129923c3c3539246897b532478791ef097a130ca354c1b8b5247bc2848ec910ea1a9c7048ee307a2132c3dd804924d618040a288a31cae10e438382cd18353bf679a8efd1b2a00c404485a30386072c2d294f71e1e53e490f8849245a3aac23f94fb8b321dbc0d054f98062488c3b78e7ea9ef53d42d385a507b6499426b8e31002a038416391f5021a3aac90f8849245953d62d385a50a0a13c47558f0f23ea005426b4efd9c123b8c2318efc91a7234c01894f51b29234e79a88d329eb382479a94c91e1e53ce27494f19dc6520e2a7946b8b46169466c48d39c123b8c2d385a51b2a05dc28188d31d560f542f882d52906044478787df24ca2314a358e3091a7140c0bb8e091dc611a4469922d1c622134a6f87e11e1e039408454e987ce4d043f74e098b4e16947048f0f0b5253a422d802309ad53a67048f0f0bb64aba704c5a51c1252446ac4e09a9d238246ca54ef8b4a16a4a76c0850cbe116aa75c6b3056138263c385a30f2a16942d494b90ca611d422e847908b63aac7958085006a139c70483e1109a1fec1308145028e395c39c85f30fde08041968bc8a9d3039401894b908ea117423c8eab1e5613bc0bb8109243e539e42483e0a9cb11cca7054e38642085aa70c5a50b52115422980130b9647faa6fc5a70b4a5312a6ed3fb07cd536e23883e6a6af02d49ab54d9884652d2a6bc5fd25fd535623c94b8a9a714bca68c8891089) (ReplayFast.packedGroup 6 0x4e942738b0d9dbe117c77c47ff961a357c5e794c90bf6012c25e8c410ffe011ca3692fb08ea2b6c6a991f31a7a351c690c41b102b353426f94828fff17b4a6481d10f2a540c74c8db1028a0c5c72091e51c361aac07582f7053e205440c87ff0fee086c000820298832c345e794c9009631049d18e99028a53ea620cbcf299217ec02581d10f2a16942d4946d25f611d456d8de11aa635041208d3d1a2a34dc6a382e70916348418c854f1a4a0bdc6204b0d979e532402594dd161a351c56d8e98961b16a42d392e529ba2c345e7804b0b461694a7d8e571a6e34c46a992fb08ea350469e848b0a9e332aa7dcadb1c822b6c74385a529223a3425e87691d4a153ca7d81471d3d53ee2d385a50e12142467154dd9abe12f42f68bcf2992012c2d2803b057e080ca4887f910960f8c1f28769274a139c27081471e354e9678584651da92c362d485a725ca357c25e85ed179e53242fd804b0b4a0b9c6f093a329222c341e6803b04061fc43fc884b07c60f943b486db0d4a4e9423284e71da94e962f68f351dbe10d44514b0d8b4a52441738e8d0b52169c9728e871d26122c58653a3857e34c26f0cbcf009616942d494c928da4bec23a8adb1a8e354c6a08d3d1a6e153c2458c169abf2f3c02584bd046608bc6af8de115b6010c2d385a925ca036c029806b1a67051c2174bcf809612f42d385a91a1e17b49d18d951aee00eca6e884d0ff634cc5e78203046608bc6b68d6525ca014c01e80db00d63cae0a8842e9a6712f4a79804b1a1e17b49d18d951aee00eca6e88450f7e36042d185a70b521bdc31086270d1608cc11780db1ada35949ff872925ca10ba5e7c5a5292235f46ca8d770bda00eca6e884310ea34cc2428d911e561ac43598d87179e35aa795c2b50bf61b6a699c5ed1b2a35dc01d94dd108a1efc42687fb108648042fd85a5292235f42d385a9274a170c6998d6900e6360422f843f091635e49728d65045e080412f8f2aa9bb1694a488d7d07c611943b48d90886f17f4a6e44358b4a16a421b8435182d4e962d294911afa0f442f694f31086211445187bf0c9a34cc6b453a39b36012c68784bd1b024e8c6ca8d769a6717b4a79865529f634ca9d1d3a30b4a52446be83d10bda53cc01d845f07c6210c42688a30ff619143268d6900f2096ca7d8203058a0b449d28d6aa9f708bc44b8d64a9e316942d4807b08b5537602291f2a81b16942d4847724bd4e961ac8d70a747169c2d286a70d52361ca628d6a9d43168c2d2819b090a166272bc2bf28da34c25e7c54f09ce2f3a706c26302f602626f1c6a70d9537860a28da6809700cc25e85ed009653bca5c845d08ea395c13082651ad237a41f1884d0ff605146f185ed1bc208cc10182cd0ed6383272bc04b297211d422e8033097a17b4750884d07c6395c7494ea18b4a012c2d4865308b6008c036801329721174a6a8033097a17b43e887fb0132025c1008f2102e2032c11982b51d424e8c0a28d9102f635c29d1c3c126f53a8608e8d6c9caf169402585a90ca6116c03694b908ea00cc25e85ed1aee395c3e787f9040208cc0a28e409caf117401980971d4219a472b4ea18b4616a4737c4ab1765395e2d18bc699e309941688f2092ef122c704450d87ce4e8c04c43f78bda0802151c5eb07c5012e151804b07ee00cc3b4826519e212f42f694c90a1a25dc6c1c76f1d0525de42488b3028a12f42f694c90ede39cc4bb8e3a99e351b4132876f1cc50fde02583f705452bd632a825a87ef53243b48033097a17b4a3683f71d62143442687fb040208cca8043f7806612f42f683f715ea143442687fb1e420b44162876f1c292bd625e85ed07ee51b47468e992a06386c1e880eb0d560b1479087f11026228c15086450c9a0d346f488dd1b6208bc57a450d99e2143476a84ed1dd133c68f783e708da3b424bbc6a7059a360a286c46707c50fde25e946d07ee051401984bd0bda537c0e887870f2a0c5c8f287330a1a39047258e451b4e3974233822f09da5372286c787038608cc5758aff06420c945748aef05ba0f2a1fbc0330bda03c4a6f81f728da02240ea85a7039616942d492e50a1a021c57a823319e239047258e451c860f342338071007e014c1f1802d108625ec4b783f712ed33c616c878f03960c049de876f06dd2bd62d18afc8a1b16a42d392e50f0e070c32a826f11ba4f0c1ac806d0036088c18082a507960a1c0658cf10466143457a8e6b1cde122c7334cf1806617b47208e4508ce4e92323d3a307c5143611982c915d10a8e02584bd0b5235f4a7980710a1a191c6bb85eb006a119c1f1884323fa204c9008d8109160ff4704843f001601246b285c30c8a19346b4826f11ba088c1a682f5054635ac1ac83011ae235b4132823315e9329e1e082908dff168c0e181cb0b4a53ea37cc76d1cad191e6c08463091611fc2d185a9195514366bc850d183635da286c04b1afa35e425e84670bd600d41f188450f7e53cc2d485a725ca359411786270ed2366c38194d91b19130e0468bb2809712f475084c31b2235f4653940d009653646bc404b9b3636446bb84ff0bd200d4a6d8843240211a40388529009610f42458d80809753cc27f85e9006a536c42488b3108647f41e88cf10b4e166c2d2854f0aa2361c1ed92651ad61aa4a7886f90dfe228c3238439114e2214a85850d0a1e)) (q (ReplayFast.packedGroup 6 0x1e1c3ca861d020200dc16a8b291d361ccc38282330d2e080c17787f729be22cca4d94bc965336dc02994f724e2204c16a8f35044600dc2f48d110ba63bf43c387950c3a09bc6f6944d1d0e0544a8287310e06504c34b88c70ff62ca445082611cce395c06d8483073e02aaa26c0370b4a16a41e685051146193475a94f108a6395c22e826107ce4d0445c52718bd21fc445f9271006e0b54a0982032a0a08cc0a88e9aa4e322ac2f48efd0c3a2f3c93881451d361c143134b299b6e17a468885d50c3a22e45e7927103fe0b1416694091d360c0459452718c3a2f3c11995009a2349c4a0494fb1d36350c6db861d1a220ad4a7982c900962f3c733884f1cad3446938940929f63a6c11985ed29be52f41e98d431dfa1e1c3ca861d1a2237b4a268e872a06395ca068eb50c9a543c5e7948329ee1ccc38286a70d2e228c16e87f11cce097c0ff54838f0e1e54a4185ff0e720902a81cd43289a3a1c938940929f63a6c11985ed29be52f430e804b0066080c3fc87df2a06520ca82544da4e25024a7d8e9b046617b4a6f94bd1a86187401d82030ff2212ca888e57009613bca2694db1d6a535476255118076350c2d285a90546117492f95109a2349c4a0494fb1d3608cc2f68d431b6e014c0f9861d1a22012c5e78e57007e03c403c802d07aa3a1c01d82030ff2212c15194ef2a233ad422f8eb89a23350c938940929f63a6c11985ed29be52f401b82030ff2212ca878d111d0d543e938940929be52f4a7d8e9b006e08cc2f682030ff21f7ca8195050c3a520aa81c0e509ca0432a4dc4f10d95513627791eea4e3350c6db805303a21e541499271062a08a297ac81311460a84322949aa4e3350c6db92b1265a4bd42f682c324e2099c6db805304de37b4a268e5729bb00f406d806aa89b00dca265271a5ea00dc16185ed04ce36dc9388e5704de37b4a26c26100de08143f891fb1026091c2e18f34a4e300dc16182f50b4618740a883392a0a10bc93894f728c23b1427b8c20a5eb1874a6e4efd8c3a180430286031a863bf45e792f528125134a80c1451d354bd630086050c06350c77e94fb25ea3a6aa7dcd432a013bf630286031dfa18046db94f385860b2ca0494fb1d35513615b8efca813169c2d494f2a74b47946d152f59dfa0ad430186050c3a012c5e78e57056e0b2470e884f1ccd3bf6301860528123bf40a895049e6b0bd41808e1d01c60a7a77ec6030c0a3cd4a2694f71dfa4bd4a814efd8c061814a2694f70a523bf4a0486010672306c9d255019b6e53ee0298bd2a5eb1c0c2dc85c125e951363018605289a533ca5e544da9f63cd4a0486030c0a1704300861d183636dc958805317a60bd470e80eb053e206c3ef944d29b953eea818f35281216e430e92f729bb05145e74f358c061814a6e94f7299e3cd4a5e84e12a05537630186050c3a138c27e94fb29793cd630186050c3a533ca5e84e509be012c79a94611cad502630186050c3a5024a8294dd0096395ca8094bd2a1e137c27084e31e6a540ca3094f6aa1f18143018e9b0c3a08cca0495050e121e543c38739169554360cd8598aa031874a6e94fba9922f3a97ac03b25e953ce70e92e51b4553760e881c3281204040a954bd8b4e16a46e392e51d7551061198202a8135024a6f860329b23aec0a394f3288200dc07285b90c3a043490f884929060f94a81548388521e1c3ca94150e664b32a20c6030c0a13bc2789503282a53daa04c1d10f2a0c5430186050c0253649d2d2b11b6d3bf636086030c0a1e1c3ca861d0e6250aca824e9b8b4e16a472192e51b4d39fea648dc69caf169c2d494bc9bc300eca204d5f80f20962265c655112d0afe5e784bd057e0ad42658c0f0ed2357c72982b7059238b44278e7a9abf2b6c3b48ea50076532478585ed02923c6c27083e510861ff43b587691e6a1e3c0e58e7b057a38b475591e506de0bd4180865500f209646af8dd0981f2f3c0258e571aa5132e15f84bd0bda2f3c02585a509964e8ca488de1181e3bf4746803b09ce0f94421884d0ffa1fec74d876b1cfe39ac11782bd0402388412f91e51be20bd432a80791882096274dc2c90ed639aa6f0c5a5292215d425e85ed29923a649d2803b07c6210c3fe8de11c960b24a7e4de1897a1daca64878f039639cc15e8e271d5647941b782f50602195403c8dc704b218146afc22f1883099c10b4c0f8a9e132c15f8bcf0b4616946078c41193d34862d385a9296931062d385a9085e4b9461e876b028a205261ec1d10f2a47940a28316981f0afc2d185a5193e15246074815902a0adc1648e14981f2f3c2fd81d10f0e070c3ca824102920c543b583cb1632205671d82bd1c21132e5e794c900964bec23a8adb1a7a351ca048814857f2f3ca6485fb009612f415f94dd0996395c6988d471aa6011c97d84751a8247cc69e854f1882122c6908d3689971bdca6485a529222b6c3b48e8d1d323a942a78c4109963a4ca648e990a9e07442d387950b4a16a4230848b181e3a1c17082e725ca386c18c8e411b620bdc61e44cb8b4a5244746854f2a0617b42d385a908ba3a4c2458e8725ca36c41178627115622c490088750ff6080c00180050882170ca6c84cb09be3a7a620c5a50b521b5c60b47ff89ce119474d42bf897a17b45e794c9009616946af87ff00760afc10194910ff2212c1f183e50ed2) (q (ReplayFast.packedGroup 6 0xc408687db08ea47f476f8ef909160fe237cc6f90b46169c2d285a9196e3324670843329723b7a29ac1070a6a137c28485a30b4e335229ac5750982533c2d181c3039618746a3804b02ee040421a81a315b913066ca81038c3a040c15f410980760f8a081cbb70bd620641ff843500720f9442687e10ff6130470094df0d6614d407080e50212040c91882331c960c0416d82ae8a6b10d42f5803907ca2124446810107fe2ad415a853503a2070c75a4e0189822edc21a85eb00720f94424888d1c4e2ad421a810705863802713c0e11bda39fa700d4cf1c4e142429744c1886a2edc2f588190982399c71544c187fe014c5db84351032041c2f5803907ca21143df884323f616942d494df0d663c1c0728ab5056a0b2c1678e4f1cee13041808bd30dee088c15782ad0ba6506c133802306b2116c0fc8e01119a3b6a75ac6f70982054a73fc0e501c6389a733c0e305862ad2084c11102120ad407080e31bda389c35982af05960c047254e57867a054a6f6c5a70b4a1ac426e4bb7976e370ea678e98976f2edc08388191d3e142421a85a7191e041c1f9861d085d2ede40c8e9f020e18745e794c91d32142474f87870b4e1e5430e81450e7239043848233169d206630e82bf176e505401b94cf1d32039421a85ed10321104a0e4dc185962ba26ddc5a30b52330a6d5c5a3169120661198bb7103134861378359187b4cb42e98256976f17ac61e843500720f9442687fb176e08cc688c2cb04052ede5db94cf02a2392a61ec61d028e2f3a5dbc61d057e30f45db85eb086a039455a82cf046605443b58e3a976f00e42f5843507ca21143df884d0ff60ffc77e86270dee080c3b58bb705960b3c2608e3a987b187415f82b50bd610d497b4bb785860b3c70a4b4784de09521ffc61d168e012c5e78d152992371c1ff82bf1bba13b42748d111b610ffe1ff8dcd0c3a2d1c5e78c3d0bda05246d38233176e37846d84bb78c3a2d1c0258bb6987b30f46ee82cd0292369a61ec1d10f2a05246d38317056e4e925a3c3ff1b9a10d46d58b471b6217ac55a82cb02a2369a5dec68b194d2d1e21a83ff1b9a041c2d48dc1097636ec2458429190d206e2d385a5255e135c2e6801523e50ffe083861d168e0ffc6d8881b0b4e16a40258bcf1a2a5324a068dc71b7614245de8c8887ff041c77e861d0bd600ec6908bcf1cfe0f3c28484e107ca210c8fe887507fe228c35386ab1bba30f46d14d21807617ac5a381070b4e10d41f28849116634846e38509191d34862d385a51a4136ae2d385a501ca038c6e394c51b45367e00083e49a430f6c93294cf1b4636f46ee4b47968e041c1f9861d0a5210ba688d39b1ba12d1e5a38bb79b2a34525a3cbb71b76041c30e804b086a2d1a5dec48b1b812ede083852907e618745db94e5085d2ede30e810707e614a45de8d15176e012a5ded40d085d2ede083852907e6187421a842f020237442d181c3039650346e18d149037010421a85290f0e1e5430e93470e62206c64b4b478b4616a46e0848b19852ca645c92731199206e6ee87031b9913063c781cb00a60c045e9834b0446175415683c1098111063c387950c3a0ad416a82cf05960b0c2208ddd1d06397471c830102a21cc41e0834a88830b2c2208819a82a171e0a88e4088831104a678107059e10d42e3850929f9171e2d38b4703f22eda260c26f06dd1106167876b1ced10d6220843509820b3c2e394cf0a0213bc785876d1ce5171ea678e991cc613ac3b68ea4898310d4a6780370bda3bf42d185a9098213ec2778f0702a2392c11982030ff21fcc42587bf07c6189477684a71685130621a94cf08823a6427587691d4910d62f68441020e0f3c77e85a70b4a16a421a8db11d620b542788e9907b6499426b92af1c360384011801d0baa1a942ed845b1d1a4ac417a925d053e20642e3826f0c9a37a221ac0370bda11040808107079e3bf42d385a50b52141428092c31e5e37741ed926509ae4abc71c80e1004600742ea86a50bb60b0c22d8ee9086a0a7c17a8228886b206c40c884b0b8e0f8c21a876f05e111062fe940b008247d422044bf802a47d225dc47529c1110622094cf09763cbc27e8f1a8977140c27b8f268883110427b84eb1e0d110678584e51e35092623f86f8820f110459481070ed6399a083c2491cae34442ea861d0bda041a124c441165234442ea85d31dfa18742f694f11d6a0f446db85a70b4a0afc44b803709820b3c6f6825f0c9a01cc10282490fe21fe4a0488a30fbe537c08694bd097612fc5de410780961304167803704ca05d410287f90fbe041a260c5a70b4a038407284dd2979110659494cf1a4201a430e9271179e52f407285a90b4e4b9460d8db129b2541427d85eb00720f946e0884d0fc2210c02a8b291a2217642eb85d30882395c68e876b1b55110630e8bcf01ca480401c85eb079a3bf4a788dbb08be504c6cf864d00e6228c22084c10a9e52cc2428dd0a82700f40e881cb00f200b412d93bf01fe05c41ac810f059e36aa938cb290c3a3cd608082be9d3706649d54b299a22175c3c385a70f2a16a430e94f71d362ca497294d9183654143988db10e0613e4a844e9b8b4e169435386a9297a4994a044b299b6e53dc2f48d110baa174c77e861d24e22ca40258bcf1cae52eca7894bd1d6a0f4c451864d112e37b2594d4f70bd2) (ReplayFast.packedGroup 6 0x17d431e55cb8a56326aae4d3690a95571e642832f18c156d6ada8c80ab8b0d1c39a55c3966e4b3c59755bf98ca328c65095bf158d57066408b9f18ca328456391d9070a4cd2adfc1db0c3e2e22adec6d711a556ee13b8289044a0e6c19b92a6aa9730d463d954b17b5567e01c850524f950ee35e959e98a301bc130943a989b314455e4b8397062adc5c6837f18993146628837f17212e0eadd838506f22e0aaddca9306ee2abaa8bc1db2a2d20b6416881126ad1c3e3d1870f077d56e607b84d6ab6f005c01280acab6b476465055b3a06e13b480f55b18f4a0efa9fdc5f327f556be36b82f2aabf1e943494ab38ee20b9c0d448d991b22acc1bb8a9aaa5b1e94347510f8f0a1e4ca394b898f4a1a3c45e931491b30e141bc8b88905f4b44aaf92a8904754b415943558a76485a17ec467221d021e0e281cd010e048a0d9c3a70dbe0c8414a88d9104620bc17e81b306a91c3ea51870eab5b10cc7d155ab809a086a992c6d305e1162e2c59324ab5315dc45455a78952333a9eed4a327b9569629d8152ab470b3c81955a1a2361c0c88e51b5a22e46d438291b2a16b3fc416190b4a75314fc9d4559f81fa136aabbc2a52aee0db2a8bc6df064a545a200c04d080156760dd85b4aa8f1e343c99546a6a74d4c0ff559b86fa3132a96c79b0f3203d4a965599857a4372acbd0c1058a4542acac6110831564e35982aeab2302f424f55178f46545aac7c05b2af556363088410ab1707bc2d955858b925612ac4c32b18751ffe8cd917923521ffc8d8558781e2474aaacc5f52ab156162e5868897df1b745f7557b8f361e343cc87852af5560e03b807503ad560632c8258aa2353dca88557f8102075aabec53f277155ee956822aaaf3178c26d5577838a0c52abac011003602b2ab9c59527e955c6442883caadf1e343c284850ee155b61c1927e90132024217556b8a8e4fcaab4c37515d9559e304863caacb007c20a542d81e250b2153c339054d558e2ea85db0d1122a62d085550e7e22a2ab0d56115160de45b5556187060dd454753a186d64e841b6555f82d20962aaec1f303ee0c4a454c8951151556e304863aaab3182431c55578c9e19b2700c6831c01555600c80270159554e3618105011e3d12aa8c3db07ae147a4c2c1f707b61af42f2497f930626142f2477592fa25fc2f24713831602b2153c2a726751c3e38987750e1d11060498440aa9f058c0d1554d8192075aaa5c2091fa154d629295350a3d552603e8258892315544338490aa8f15cc0e28526aa8b163c9925543811e2a4aaa0c131063154fe0f893728a1f047c287553d867e1ccaa9dc38d05660bbaa9ccfb50e0a3edaa9bc055093d215e42b9494aa6b04ac26d55338ae215ac0b392a4a4ef49dc36655318b1215c2a97c6031ba554b607c81d68803181c200552b82620c5a3f6c7ed292954a601d8202a91b52343f853fb80764feaa4ac6072929549e14a90c0aa2b03e4a8a552581ee136a9fdd3fb2979548e16a850515a1548602d8228aa3f0d24320551380ee544aa8ed2410631546e0b68370aa33017c92e55178776528c388451980ba146420b551586b60ac2a89c1890149215e4008857244954460a881390a49543e29d93b8aa130d7c12d550581e20abaa81c19f0155137607b84dca86b109402a9434aa0301b404b54fd80f202a2a7dc03d015153e60f081a0a9ef015420a54f38d52038c150539fa73e0f8aa74c01b04b14e8604082588f83057407f43cd879a1f02957c5eb27410a663558298a4534abc914400d84760032706c06f1c1953962f58de096c70b145b14d1d806634726e4c0371b9151262f59448a7b30ce49ec51f7a80e47da961c60925853cd607c8f3495a317cc56854e181b64efa688c0371a2147be01a91eea5f317ac97c473b875e1cea911c0312445536e01a94da892302d4248455582b61552929c3ab24a552f62f98108a9770e1498c54b38afa53e298fc58d263d4a8605e92809baf1eb49504c338b4a30ca1ffc3ff1bad520e0228477261551362f9850115a109262788248a88717bc1f254418ab21162a0ec0ed0239506e22480c1093d504e01f85ff083e47caa06c5eb007651029ddc6f327754b2e2fb8725085a4b2aa04c6090c161e7a9d8c6b305b61b6a0a7c60f029d4e962fc944285fb1b7c17e539d8b164e729cdc05d08254d3e0e281bd03454d1e32b845aa587193c2fa85e4a4e7184420a5271859e0af47f542198c0a08625eacbd505860b5486e4bd597aa40ca7f6d27121d20b547f65271858a0b0c8224e55950608bc1168e54801b00346965265a55a47541144f35839607249ac82b09d6b16a405e81d69c5707cc1eb8619015d389e2cf8ce69c0319fc2f24dc38b6a06ec0df85710f1a481a249c0b3095619c42494d4f83e21ee42d94bb78106158422c4ad1807653a2471c07904b5234e3d387309033079c47193e70b4a4ec237cc747054a0e541b681c5062114d60f183ca8983139427e84fb1b863ac2220c1db269d092601b82d51a9d040e0e181cb0b4a187440c8103299e13042208d4d1e0e012c080824903463c6c0bb85350df252e476d46f98a9e11a456845358c3a012c78d88d308ea3b6a220c103299e14d422082491e15110630e8f350c3a041c08185350a121be45e780e508fe18745e784351dfa041c08184c10a6a1be41ee8d530882))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab43cf53dd83ba1e8c9ee83bea5db1d1c1b84e4f83ba0ddc1de4e4d86da03fc3a8874b09a9305e05a92ec982b169c2d285a9182a305c25c8c12906f393c72681d68fcb1f9441b83b6ac5f1b9437185e4ac5b1954471562b8f5e4ba437186d10e651a4e33884ab0d2547860ee91e0a257447c89584ed220158a60ee80b30f4a19c42558694ac4f0d1c32056258682483ab10c40324ae073425153118c6e529a8f0d31101a1383e20193ce9b5319a40f080bd01b60a1495083d70cf6481c2d486a10cc24784a7c81472c421e5c1d883af028a044c08c94a7055658940d3876b1b52383c34b5625833a1da48ed8da90d2d53e60f094f90ede068ab11c02508b1588691793e90bbe4782b0fc7a911be1e7c3a29250ac3b1b44469561ba1720b1489556038dce14922c1d6030b0558661c993d0ac2f2e341978ba2ac2b194c22d56138c2a1e7a72cd4090c71383e58c8e59058a383aafcc4872bbf17f48f955bb8f62151c2d9556589ce13fc8e2536f822e044c1d992e103ae057c99851e9a68647a29a6c1f304f947a62c988d726de0a425fcd34d06312fd602c8412971f4c440674b878d6213525b9cb8f17ea2dcc1ba8b8697eb0e041bb8bf4971f2e3c8f48bf8aa3b57e48c854038bb25592999c67126654f2e4b1896500594c56035804f00aa128a135c4ab280506d602a806a835f0e641a18534826304c49dd9227185e54720d6c37704721e9433981ad04d606bc0da93ca835b2034405882b106a0d5c0d693148207040c25e555f83d6151caacc7b1242d4cce3d2933307710446307805308560104a0a92b100d604940f3815282170444002810aaa8b0d241a186daaa5717d4350863d0c1e174c411866d2a5654c6a8f8290aa5719041d980db01ae037c13e952b0e5a53bca088486aa571e3c3a3825b0102562aa8cc60d084a18f29e0c5f50ba61944396863a9b7336e40fe511b87ae446a887c123103131b60f3811927d20682124c5f1049131463a29530989b1a64aac42a78dda0a9a61fc7452a8930ee379952a985f1864a8c4b1d872e4f0258dcb1d185e2c6c6364c2f86460cbc61f4b1b864e30ba36ccb1b18760c9c1978c2c85531e1436c93e30db20aa40348823221e07b4065879301b61a6c1448c4d2b761a1434394f7241e4ee4b048c512bbe570caaf8c3aabbf422458d4c51856a3144aedd55f1945314688b91011ef211b462855cfa25208bc8304c3b98760c8c63346d980d2208c36c55cb99460cbc63255bf85d61dac17748238d32573a36cc64f00d20aa40f6879b0f321e143c9910f01b6079c09d814700c256f406b869b0512576498381d70d0a1a1c90794f70db2208c33683ef090d4d1e30f8ca090471e4c04193470aca572236cc5cd0db20bcc1778395104556f63b7876905e54226119822d2111446e30885e4a0bf446c117905ea34f46247de8467234d31468308f792252426c019822f18a1419e1179066a25b11c42358f74a0c7418c117912c85531a6c154555fab96324a985c6090bf218f291cc39b0511472623d930a9453288451484b9142d2ace1178fb48553375c154466f845e57e2154d5db24722acc9a1879302a201a4ae795bd24e6375c9dc91c905522e0c33742a9a4724d0c03489e92abe05146eb866b0c9e56fc17881f70552577aadfc78d0da60b6c417836b03ea4a4a8e4d2390cd601a4aaf83ef0f1a1e143cc833923ee1e4c9398151277205146eb8ab32686573c3c995bd166632848368b832b7e0bc426c8ca30c3e324c8e492d9207d56fe3c682db189a0daa337c66f2b7e570aaafc37300d2375c91c8ab32686557c5994ab38b2e0284559527380aa49ca91ccdd72471570683f822f236548e6aab92392bb607842e885cf0f361e64ac280bb27d2562e09c81d6a473576caab86d90b9e17343cd878d0f32561405d958b03ce01940a281390672018491c81d6ab1701a40a887850cde1dbcac595c0ac233ec48cd846722f1583e5c5907709f6138481d560d9f1a0984853506da2b608bc836560ba52e121a835d06b045e453ab04c5fd07dd581e02995dcac0b15fcb01c89b108d58062328fa2abff15ec66c55fd810615940b750a184c24282a3dc5f3007651eaafdc26504be57a41178f62abf347142779044a84300eca1055f789da141411790389f9f3f3c11792d9232141ce8b1822f20e53f3e7e7822f204157d683a822f22f93d3e7a7822f1f354bce2f780390a0a4bcc3674b2984c22ca2625c07b08fa02b2618cc3106460cbc6254b1b96462cdc1928b1aabe71c245a555f1854a4b4258ecb41164a0c9458e4c4d84e60a22559c39f0f1a1e1455948d991b2313263bcb2315e20e1454248bd917a4c52618cc77064e30c2af7cb27163e0c945ab55ed89fe0f9aaafc3470cde56fa45ec8bd2abd3cc60398f30abd7139427b91c2a06f13f427a84e3206d2a3e1a78a8e952f2e3c54b8379170d57a6132825f1e8d428e7c4826121450a661a78298abcf4b9c6855239a4720bc20f6c1ed07364a9aaf2c5fd2aad56ee30995bb04ee07b4144536b8fde17cc01d936aa5ef17bc97b55e39fe6400c2768ffaabc30cbc1938b78956b03942778ab4abbf4a4c14455dd8c264972aedc68705115766309827724b9575e1178dd2843308bc10c55d5abaa14142779124abab441c27890feaba71a9c36655d1a47a10faae7c6092b9b) (ReplayFast.packedGroup 6 0x47f442183cd07ca08cc27c8e5102a23c6210cc5cb0b421674a5e8843108a47f43fe920110d6216425788470862342421e843b0006002403680730b86359c69a8deb04b2225c13382191b69359e2f38f131c0e172c7738d671a8a37e412c889704ce08646e24ee79a9637fc12c889704ce08646e54d678b9a172ca0c851109aa4c5c12d8e031ace13fc16a947b0c3e49f2423c59d108e494476148478bce381c796926126163b9c01d8f131a8a11f42ce803b297a211c789884901963c2444e84ff25ad4c2e2ce8f191a9652f442384ff08fa2124065889d25af16040b880aa995f167c65752618b3a3b74928d4bd249b13fcb024f2d8bce381c01a8f1307c6212444e8f331dce16747968f089e67167478c8f2d89fe15fa773c5110b9a1724952801d0846105a73ec5590a221352732c85323fa217c421843d00060f8a703c59f09f21c0c1ef8d13a9a214b265ac4ed1a0d32a604585f9196a32a422f845d0ede344c2f3803b1e26173470380db1a8a34a42ac82d1256e30ac6868d190a0a097c9b54e0781b634ea689c5e700763c4c2e68d131a763b4c05594790b1e136a689c5e700763c4c2e685cb1a263514694855905a24adc6158d0d1a32097c28294209a27513c9288c33015532a62f3803b1e26172c1f188471086213406591fd0ffa48043fd88591c0e39943b78e2f195202ac4508d19010a344a738c53724cd39963b78e2f015634ec2d0859d087a01b40398d129c5f16742c793051971344e6948d1905a20964137947b045e344a703c5cb0b42167424284791a7610f4004806d00e6346412c826f04ce08646894cb58bce00ec789846d07c6210c42691fd24021fec42c8cf11a1232a43b78e68995311e43b785a10b3a167c7388e650ab231fc6548403196934262d0859d1a11341e6a28d0d1a6a50646a5408b811617e2660c5a10b3a167c6488cc119a63364590c4030a6e10ba44fc2670515022e2f3803b1e263b9c42396310bea52f442191fd109a1fec3f092010b42167c0458d93113e012402a83fb1d8d227e2f3803b1e263c34079803f1a0e52f442192010ba2173c2d0859d0b3600b4036843d1dc2020c03f922e81171df42d0859d036206dc3bc88b90d1e22ec3eb80cd164209840458265113e381c21e8e7d1c5e0d6494b8ee09dcf11ac7734f1389da3c4a773c46d08be3b9a789c3e525ae3aba773c5cb0bea355c7948ee1289e3c32757c59d0b3e1a9c2624e5b80a6053a6edc1471ae921fe27882d501ca473c01b887e9b3338649308dae9abb01dc91745f98bf2376c6cc859d0b3e396c757803908da11ac22f8d5d1e5a3b9c329944f1e26039427784c710f621249f04f25a3fa0fea765c875110d396e2fc845d108301045e545f9908217e47994841908259522fcc5f91cb62104757859f249a10a420f8f251d961c2442c8533111a2152926c8412c123aba740c07500f6481a2fcc8411d5e17e4a088f328bf317e443491fd10823abc02088591d9631f620f95de90b316842cf924c8bf3210475780410b42167c25784b10d16032c42c8f330bf210ac0a8863d0c824c2ca8c81392abe58e498a8cc890b3168425880cb095e1a2c4208eaf0082376c6cc859f2bbe10a420f8f251d96180c1fc885910aa1fec4468c7d0c3e14b427b91f51e5931f601b8e81246121066ed8d990b3e31f44208f2498fb52f463e884323fa59742168f32acbb16842cf84232cb9599e42194bc98fb599c7928c7d2cd617d4799566b9bb6366401c96671e4a31f42f383e3109a1fecb3481511cb53a061678ca71d0159a61198d10accf376c6cc859f108313eca698840accb22342974c7d9bb6366401c859d18fa3cb4280960507c1598e44e857eacc314446474c7d98fa210c900859d2cc231fc2c48c80acc316842ce8479090a3b9c6ae8d0980e210f263ecddb1b32598478980391a1216842ce859f07c616ec2dc85eb1e6631f423c8ee70876217442883f91d961834a334c7d8b3a166c2cf8c7f190231f42ad85ab0a72144c34f8e58acc300e427783e125ae473ab2fc1770b01473e2ce859f01ca131a6edd1cf1e66376cb2ad4111d5d473e6ed8eaf239e595477385a10b3a167c2fe8d951aba01c421e885d1b9e2144b2ed24d1d95596e24180aaacb303cc01656578f6a16bab2acddb1d5e594e02385fd2ca311d48ff51cf88ba376ca6b8eae908f168442351c9808647226edcddb08da59446ae4ddb807e34242d0859b0b3e52f44218849108a47f4446886b0962032cb2981450266051c09f8e5b1e4a14cc297870909c213cc7998f131e5a0f6c079806b084a3b2c2ae922507f2075c6ed8601239d594e2d0859f009201541fd8eca908f52f442384b0aca300fc684859b08ba11ac22f8f2d1dce066ca48865300f6496c2b080a7017a48bab18c5a12c6147260cd91c88abb157426d84d70dd64ee2b27c4e715a159362a09602a56719ec95993c2ac9712ac60c4db39b663202b24c58911ad591e36886d51c0159161d886e90f3d30ae0428c2aac77017cb1d564383d616c2316c6330c5a1792b20c6e70e6558fe3da867b0b6a06fc251563d802e009405451d5a3aa08aa7f2c2d5058a3f92aa1c0912a853dae1628f6aac77186420a56398dde1492b1bd3590559503e2f8940eac6b1ae435a879eac671bac3cf86b90a4d58c6a5e84af108f21b442346af8d5e)) (q (ReplayFast.packedGroup 6 0xbe01784b4853300d4684923d07c500be2fc85e90116166c257846d08d6117c14c802f1dba33fc1e685db0ca2193c32a876f1cd221bc3658ed309f214143b18ed91af61e7c28992aa8d9717a44378ed30d9600ec68983e51db2210c8fe84d910b2144475946cb86e637bc2f48e1f24221aa4160834f0d9a3b64381888f0d96222446046cd8b3e317462b853718b50f3667f85e90b3619b43d487590ede39a41e686a50d3658d49ac8ed30d9a387a1e6c66d0d3619b43d48cff0bd218742cd879f079a3b4c437c03b1e250f362d083db079a21bc28e85130dde10bc4ed85e490df16842cf8cc91b3232221e6c3db0b3a167c24e92070c2a14740e385e5143a314450d402f8bd2166c1ec86532922496c336867b0f52312c00b802f00863c4c107961f1a4621bca2796350bca18541e6486f8b3e3c246c285890a0a335214cc59b1a7633bc6a886530cda1ea43b787591a5221bc14c887110fb1a6c3cf48718d4a1ad435b8d451a3e1b3627682c11d5e1b3443e88c490df1ea4677859b0b3e19e43cf86150dde21bc251807f08b251042c48d4509da3352437c5a10b3e114c434c58919910a661ec8c530bca346401281f72882347c6a2803b04be0a62257c61d011617e42d0859f164221a425884af01961a2c33695570c8a176c3298871015621bc046928f15964e5c56748718b3a4c1461f8cb890df17a470385a10b3a34ec21d885d240221444218859245a32d41ef48698bd2381c2d0859d10d221ac8fe9201108a21641f1922d07be00bc001803509da10f4437866d10e2312c43f8d449897312c03d925b1b5202a243fcd071a6a17546a588738846519a438cf2d1db121be2ed86531da63acc76c94191af512d643f84b51a5e21c443491fd10b23a141eb886f113a21cc3fd8cfb011617e42ce859b1bf233c41308e611bce07d432a8d550ede1a6c351875b1d461e7c23786150afe179427496351d2d21c667d861d011617e42ce859b0b3e4c2c3f888751bb639841328b2108c611bc7458ea30ca619b434d86a310e21a949ac96351c323a5c07584cc9bb748d46f382611bb548d62d09234a617022c2fc85a11bf233c41308e611bce48d66aa876f0d163a8c23784ae9bf333c4730861d1bb72c843b7846f1d4512d60458ddb246a19b425a930b0cf637e461f8e3f09394c2e2d0859d24b630fc66544b58d16168405580cb096a21a49008283278a379c96b8e8b007a312a96bc5a10b3a01cc3268442a46b16842ce86450ca619547458de700e6110c42e885110b23a142d68c3f1c7f16842ce859f19c2100c6654ddb811616842ce8d990c8a174c32786530caa3a2c6f380730886217442888591d0a4c1405595750942106429b8dbd8f564f8a6ccc5a10b3a167c33687b5260a02ac9f193f50a6e162466394910cf61282691c66d0cf61ea43a2879f0dd6348a43fc5f910fe3a74381861d1b3238fc39b8233166d366644881451ae922462f484fd006e0b544478887112222248fe87fb11822164b3482031b7a3a1471f822f1b3121fe2fc887f1d2e051c6ba8ddb0fe247f442c8b631d09376e2f49669246921fe2fc887f1bb549862788dda96c7519c28885d50c32136495592a51b5e38646ba80e1045e00dc5b182f7246b054471f408b8bfa022a796c1471af53afe435885c9cfb1ebc37387309c5f216475f4ba5911a14ca423c59d108d223e2cf9286908f13d42c045198082107c0da408b8bf2022c42385190b9a17d47548ba51a5e118c745876f1cc233c43f887f923fa223c42c8f2d1d0a3a7473e8e970bea3aa47308cf10ff21f7c3fb88b305a2179c35392230d8e35d438281491c7d21c634584631d1616842ce87f10ff247f4438888f10b212d47968e8501223a742119543173e4e745ce4ba5974a1dbc7304ba588ba036c2d0859d01561f740cd806d00f601e46ba8e8b1bce00dc32688a1246a110a28cc847011617e428c8d2f090a38bc2d6c0db015514663b78e610bea3aa467d85cd0b9216842ce859b19e21fc43fc91fd2402223c42c8d091d0a3a2c23c8f2d1d3a108c63c8c8118fe146424b85ad27192c862d0859f17522e545d68b211749494611994769e5b167c381852d09fa138c6ba823d1d2d211e04588470bea3aa2423c08b1d4617e4423845d08de11846978e8b1bf301ec3ee4db589d2140c74b94191ae9211e751859d0b3e211c74e870309ea14b4657ccaf1115211e751859d0b3e211c74b86a709d2131443c8caf913615fa423cea31ace36d465785cd0b42167c6fc88591d0a144442384d49bf337e4697859d10aa2274773c58102ee376a657c59d195e14447428e5190b2598c42a4df988fa32bc63d8537196536d66b38e8b1b6a34bc2438d09195e21742888deb90a2371642c8e849b6b3a2c6b3861d0b96179c2d0859d1b6a35d46e28de700e62ef421e80cb10ba21ac2584dc591c64c5c6604bbd806e16842ce8073087a218c42e87fb10d659a445084af1c7e2ef47304db59d1617342e585a10b3a03cca0c84db1d0a4c5c42c88e310a6379c42f80730879359e75185031bb532fe03d8043015132a623e821980f602a2045c5f9011632a410c4847888a32fa10cc5e7043211ac01d83cd1a26211c78c4d138b3e13e43818d1307c9211e2f3803b1e263c242e694191b1e14141f2884d0ff659a40a88e50879b00ec761860310b2) (q (ReplayFast.packedGroup 6 0x13646f38e6118be0d3c70c4bbd8006022c794846b08de3aa45d2d1cd1aad1086210841b1e5211ac7544b6390f22c861f8937491c7557c64e488b8a06276c2138f288b0f16842cf8cc90a8a32222afc55f088a161c2cf85a127ca33222c3c55f0116166c44588e30a6e14e42c34a1b89da13c475192fd1b1d238e2d0855f088a238c668853d1919222e471855f088a0fc4001808b0bf216844458a1b0a7a3342445c5a10a6e14e44458cc491c7157c22283f10006022c2fc88e30a7614fc50dc5a11116330a471c53f11c5276e28285031d45238e37b86690c81161e9b987ab0e8a07043348e588abf161c29d855f0b0d224605e84a291173ca427f85031d52364c434c04723e5161e2ce859f27ca33821f8c59d0b3e0fc443485870b2233822c3c5a10b3e161c2228cc890d30fc400185f9111622444ed88690b3e151466a48698ab2238c31b842310d24a849e7859f0a8a339c3618c251bae0a1a434c5a10b3e21a24edc88b0bf2000c44885592492238e21185a10b3e3b1c78684291d5217bc2768f131d5e00046ec83fa913717bc789489191160fc42ce859f0a8a3382447c39b050d222e1f8859d0b3e21e42c48c9890f3167c64d48718b3a167c64c48478a76167464f455f8b3a157a395ce3f193d15fe3c984950a4d0fc61f8859d0a76157e29f8c9e87e314ec2bf85f90116000c32983f108f2157c2ac872b0a0a13b46c28f0d1a020f642cd91c91a8a11b44fb886b0ec61e7c24a93688e5715fc045865307e211e41ee83d90b3632cc509846d1a460ebc6779429047633d467b8c5d0ede0d3c67c463f8b36348a2bfc5f90ca60fc423c85590b42496c2bf846d1a8a13b42c48cc287e311e429d88470c7e0fc42bf463f908e17e404580030ab218fc43c8cfb1d52157c32983d90b36113c43889e711160f6443591eb0a4e183424a872b0c71222e67d808b0b36005c6914879a5fe515478684f11b2521c6001887087e3194c001808b0b42115c667801323b20fc4438c42d1d51211e29f863f0ac2157c2ac86530006022c2fc83eb1d523a5c2788d75108e33ec1ec8541028620a424b95c913ce21aa423ccfb07b216842cd8a0710d61a7a31fc63f108d21ae30586eb0bc9211e29f8c928c7f157c001808b0b3614dc2d5853907d63aa467d94090c7d15fe2d08589195512c628885592882176c26a402f84de30ba001c02f0006121443888470afe3a8c23e8e8b08ba17e42d0859d10f212c432285db087636d46f5885c896321c40178847000615fc2fc84851d4621e42748e970a0635d4079845d08fa3a2c2d088e31bce4b5c42e885110d621642588e85019636d428886b909ae30fc22593aa90f300bc22e88710006211c2bf847d090a17e443c8ea31d1616744718de710ff4b5cb31886090f311f4745845d0bd216842ce86450bb6195421d8de710c2217443d885110d63abc42c84b11d2e3a140659419177a35d22bfc47d090a11742fc85e90b3a21e41ef8849113a21fc2bf8edc90ff16842fc85e910f20f7c424889d108648042ce843b25ae1914471857f1c0521e62f484ff0a0a13b476e8d8f1e1221b442c888b1d8521b62d0859d1cc9000e4238871005e11742fc85e90b4216744368487111e21fc448887910b2214c8fe885f10860f8c0018035087a34ea448c5f90bd2117427688910a2217e42f4845d09da224428289db0532226c68649db8bf214146bd889b81e6163426b48919a8a0a64769487f9a5e3a2c684885d10a22164742887f24c23a5a447c02f10e221b4423845d0bf2223c6978e8b1a12218442e887b10a23abc74b887f1b89223e017887110da121c423845d0bf217a430e859f07be210c8fe887510b23abc43c888f1a8a1444660858919a9223e2cf82991da6108cb3048799a6a0a64759486d908e21c4017845d0bf217a42ce847910da21e41ef8843109247f444e8859111e15fc761488f8bf217a422e83df108621d475784791122223c784489188ba17e42f483df109222742ce857e90f317e40178871108e21b423c845d1a5e3a8c44888791d0922462ce8e5090f311e4751845d0b3a223c74b8eaf10f2226c773488f884616742cf8511296a1114669486d88f221b46b3488ba8321754439487f88462d8a436c4ff0a0a051c6c7484790e200bc22e85f9108e21b423c8a1b10fe3a7427f8f1890ff17a470384f51d4521b622e85e90b3e276c3818e071a5e3a2c6848ba510c1211e22e85e9090a11f44368e071d4613d44238043112235d2436c5e90c3a16842ce8e9d1db23c6427f8cc107be4c5c4219201087a4b5c0368af51bfd211e2f485a11c0e223c7458ea3110e222c900886d11364b5c25888471bce032c43f4a1b90e200bc22e85f90bd211e450d8e9d07be212444e8f32943700bc23c887108ba17e42f4859d1c0e223c6578ea293b73a746a582991db121c6017845d011621c4241847513b6352c76c8d0910ba21446e78e2e93b7022ca0548e38b4216742cf88e31abe4c5c9068cc7191614dc665487190e200ba43fc171243121c622e848308fe11d404585f910e213d46a88edd1a12217442888591b9e3b0a438c08b0bf2223c443888b23fa480444d885910e234246e78eb290e316742bf8d50895f1ec42d7402f895e00ba437cd8f09fa3c62366c4f50a06362a365c6530bc912d64368852895f022c1e6c04123fd) (ReplayFast.packedGroup 6 0x128a1f8c00307e2133c3c9867f0d971ac4945467f8f26554400186cb0bf63802267c3f10006166c90384a3099e103433f46cb8b3a4aec512467f87b2000c33f85af0bf6194c23c8cb48cff000c2ce8a250bf30f642fd86ca87e3000c2cd83f1240e128c1ec844d0806103426984cf0bca279c3b485ae899f1abc35886ad039e148a1f8c0030bf6000c26786b10f26554433f868307e21792269c5fb0005133e3c98cc719810fc61f8844b8b1216ba1f8c7932752279a001ccaf000504be3c287832c41022e2ea85d9081a334a001c3f110f2022c09785f90006112c2128c52825f2c842fc83f1025e112c0458cef10f2127424f87930cf6073492b89da81172c8443c859f0d9a022c59083f10b3e21ba045cb21025e0fc4045859f07b6133c59088790b3e1b32225cb2110f204bc1f8808b0b3e112c26986cd07aa167c267ccd5099e284c66944d3964221e4001844b09a617e2437ccc119a91b362018cd489a716842cf841f08564f3c7638f0d1d5e21dc42883f9244a18049968dd4889721e41f880030bf2112c2158cf0889717e404583f1025e2c843668cff07aa21e4001844b1a02107424e9591093e1e4c43781cd0182031492b8b210cf60f5443c812f0116167c50e8e0119ca134c01684ad07d232da680cf1f09fa364a225c6cd07aa167c02380f323fe16345de8403080e2874016844f089521be2cf88fd14ea100c2678cd28d9b11148ff80470d9a21bc2ac8d0109fa13c47824d019b16138c6c24cff964221e4097808b080a1a0c24e8445079933c678f84e31e19059e0b3802c99df33bc27c84f509c63a8c2ac8e9699df3a7427684ff1e0a156478c4cc58f4e5712590c5f90116000c1f8812f10f233142d08a09140e167c664859b1986314ca1a874519de148428f8b21038a06f40e7812b10d615cc228939898a7314c78f4cef8b42167c66481270bf2022c00183f1025e21e4662842f0b3e16846649603258a1684097859f1992133c5048a0725d24a7a662c5a10856010478f8cc323fe13d42c68f2890f31684646812f07e2022c66283db10f2133c4f38e0119a6147420685e5089a481c0e381d3017a29946778ca1095a4c7c6404cef8b36237a669ce01093a128c22681cd2c721792662c59f193604bc1f88cc1198a1e4c663c78d092a4fc42914cc5824e0fc4660840d07ae04bc04585230f161bac3959207089a279c2f2472b838e125c2b9412f87e216842ce859f025e32bc6708ccb0e563306290851f039a1e4c25145b783d616da1ddd36d077532d6b1185e4995f0fc46454c9d811e0602097c3f1025e322e3d592ba98b71eac90b412f8b3a04bc64f4c5389f23aa2097c59d19b216742d08ccb1c7e4f3c5f183f10b3e33849dd8c49011617e40978cb918a633a42568a772b2202f425187930cae149422c958f002647fc5a882091b9613e46d74c539c7e16842ce8ccb189719ec940849d00fe21c63298458825f16742d08ccb1c7e4f3c5f1859f19c24eec6248a2507b6506c3a681cd23d604bc25183e92af600fc5a882091fa51d36b1c92570f261bac24e84470bc90fc62d0859d0b3e0fc43a6887119c2332c9068c4b0a221274ac8867b0515312e1f8874d0b4216744388ccb0b3e33843958a2c96432c8474b85051b092c862768c4a945b127424f8793039a149a438c3f1164221c45168423093a127c3c681c70ae528b659083f118a612741f88b2118a62ef4ac883db0e9a022c33d858d13b6133c7008a2d11fa12b44fb49db8b3e276c6724c53884621c24edc59f2b222ef453a858d095a32da438cb2107e21d344388c5307b6022c43c89e713b5314e2cf849d0a22326a438cb2107e221c490381c718a31d142b9487196420fc43a6856d0006022c33d858d07d63204ab38870989713c46ba4bbd893a127c3c693a68adb15ac2b6878d27592e960b6933c964316843a6859f199214fc2d08c8c9437167466c49db899e3802465c59f19a91d362a2874c91170e6c1e5463f8f5618fa438cee108be3aa23a6c53b0e9a1624438474d8a7616742cf8c9907e21d349d78dc28e9b14ec3a4c5a10b3e322231fc5892b3a31422c3c49d240e144420681c7089e15ca2afd5470939113e3a4874d0bc9108633d920687e3108429d855f07e2000c2fc844f1e52161c754846b09fe32ca2c3c44f0006022c5d283f10006113c794855f011617e42378cb323fe140c0238d92889f157c04594550abe161c1f885f90c7e222c2d0855f1956167465c844f13ee10841f883d9011617e42cd851109a215942678cb31c02276c27f84a31b1e34140df9398911732cc27684ff1e1118fe1ec855f0842161c2d08cab0b3a32e42268cfb0b4232ac2ce8cb913ee022c31f45878842157c04585f90b36222c235846f1642232c67d86532922161c03d8d0b2922194c67d83d90b363a5c2748a1a96c717c427482d12ba52c86a258d2e9117157c045945507e210842af83d9011617e4751846d1aa2194ca48925b16420fc4210855f0116222c7844b219a0a166c2768a1b9426348a445c653292234142cd85878a26158c34f866c8843157c1f883d90006022c2fc859d0b3e161c5908cb719c22874226844f19aa2d8c4458421279e2ef42138c4b1436363c7518f0908da03cc6a88043005a4df43364c4b8b3e3354235846f0afa13a46ba8d2f15be3a5c9e2819926be)))) (q (q (ReplayFast.packedGroup 6 0xd345a38dd08fb70b5401b85f10fe2080c43787db112e3742437c5f105aa00dc3f882030ba61f6c6e8826f26591f6e117877ba82212f23a4c07905aa00dca778edf07a2158c2f894df06b23c2c12d82550c8a174c1378dd10d9a228c3ed922b02e25382366c5a70b523bf430384bd1d8a1074208468580f215fc752868526c238b2342c5871e5e157c2b1850505aa17c457a834d293119fea648f0a8b0f3cbc2f8857f1b22195433f84bd0bea1a84336858729de07d42b1878f0f2a121c1ea94c925fa3c2c78d84e30d0a07e4ae988bf10ea1b3471686bf01d61794264860d0a123b12366c35905ba32c42ea842b0c791a1632a85f50d4219b4a778587090e532478592fd1e36138c6d5467f9b2218740258d530b0f066403c94e08aff1e3c3c387708ae7097ca35455f81ca038c2af4565897a08cc1178e5302063cbc2b18565086a0b54a0787030adb054478d4565828a36422b1c6a90d4e157e71694df1e15154e3b4876b1f15134e2698fef09da3fa2269c50509de4382268d48d0401130e0f58152893315e42a944518af249fc44988e0889722544404445868a222a14dc3b30d0a1e7a045c60d0821000e001829b0a8a14ec045874885371114b21800282d71eac22540038986167c2d0808b1992157c2058a09140e1674665800300ce059a001c5a10116134c2ce8ccb1412281c2cf8cc90986157c204844f000615bc2c684d3011616842ce8ccb1412281c2cf8cc90986157c204844f000615cc0b580131a15000e2d0808b09a616746658a09140e167c66484c30abe102400186b1088a12620b5c4d3011616842ce8ccb1412281c2cf8cc90986157c204844f0816000c0b586b109a217940168451053505ae2af84c30b3e16840458cc909a616746658a09140e1024227867f0005059e0b581668abf16840458c8c8a2f19a49ff44c38b42022c646808b0b42167c664800309861ab4abe44c3811616842698a09140e167c66484c300824b748ff86630bc9130e04585a10b3e332429f808b0b42134c2cf8cc900061b043bd81b10ef210bc9dd861d1886049cb018b4319a21b6c193870b1bae2344a508c6e8933113c2fc8570889b47f41fc4355898629c2045c08b0ebe000a045c00306aa15942b6808b0d6211343668a2c889b15941aa859d19b2000c04586b1093215b42b28355089a049c2bf444d8d5a1acc2cd86af247e509c67a8cf718ba0d3c3b68cf8811715b42b2835510de157c0458a1309a638042c3844d0bca1bbc28b84ce811715b42b283550006022c2ff85f726f2324a045c56d10de157c2b283550b36284c045455f87b60f641eb855e811738040458cd3089e1794226920703a6158c3cf486f8aca0d5450d44998aca0d542ce8cd90ada15941aa8499177a1b362018c92893315b42b283550006166c36681d309321abc28b86ef142621ba366c7450b36000c2b686cd099e15941aa8a130bf11b36358856f038a07242bf86ae8adb15941aa88ca8acb4c74222c76900050d56222931d088a0d542ce859f0b124b4c64c4495866e49e2222c355092a1bdc00186cd0ed216742cf8ce10e8a287450f859b0ada17ec222844d196e276c56f857d1cf215949f68c5f06fa0de44f38c248acb39e42ce859f19c21d1435884d90aca1b6c1b68c5f06f2279e6eb8c7293b71d142fd816318661ac49b185e51c0206940df81c12c26128a366c76b000515b6a9986b10ad912561aa80030b3a166c2cf849519c2287c50e8e270d9a2b7c4ed8c25020a279c3a296470da21b543b68be32a664d8c2268cf316412f8e3a296470da21b543b6921b2a6607242268b2183561e7a4f3c4950b3e0d543668adf13b630940828e270b3a3384001859b13ce33e46b7936317c604fc5904be38b3a167c6708c4723ca384c14a8c5f16a305b43a8836c96431ba483c81250d6632c40b68ba5247e12640eb4a318692238a4f3c38318e61b4436a954511c5276e24a83551c4e1b5c00148e383d20f2a366c49506aa167c2ce8ce10006077c3664879907e0ef2366c1631866163c9b1876b0349125696983550b3e238a1f8c60d28c90d5600183f1037e073424a83550d9a1d363b485b48d9b16746758c9f09371b9c29e925686ab12541f881cd037e000c360877b0b3a06c43bc86f706aa289c5128c9f0806126c366852924ae1d3466086ad079a505c36d861d02a6375c18d887918e91b362ce83f1092a0d5464f8403018e2f8c0e981bf038e166c29f92dd277647546248dcb04122d421e6c3cd085d126e2ff85f70a7e10ba1aac3f1037e0d5224ac3f1037e0d541f881d30b36000c24a86af0a2e158c24e83d90d9a144c24d89e709a6334a24dc3f1092a126c28b86cd0a26158c24e86ef0dce1bcc0e9859b00061abc00186c10ef606c43bc886f002e174451889b523fe1b6c6eb842f13a618741928879877e528c385486f8bf2000a366c49507e2145c3c58003038e19fe3b4856e8ac71e2c28e872a8a2f074c0e6859b0f3e145c1eb840d0806000c4f385fb089d145e29385630939126e1f881c7263d12561f8849b000612643b48bbc87e3133c1f880030a7e049c3668495093e128c2bf86b10bf11256001867f07e2144428b886f092a1da42b6486f8e8a000c2cd879f0ed207242b746cd8d9a279a423ca4b095a2d52366c53b07e119fe1f8853f108e0fc2267c683081a) (q (ReplayFast.packedGroup 6 0x21be0b18c3f0b1e06940d3847d197d213e06396352a491f8e12a807d2afd0a76354834f05391f6e2ad84d48f9b5754af147c3aa962caa3bdd43b13251d262148c28846b187c11a46cd8bda07fa342cf5308be3d4217ec2fd1ee23dd422f8f7285fb0bf487e846321f50bf623682fc8cff5854243456d89f653922b2c0fb2af24d922b1cfe5219a0b0c811455f89c213e47dd4095806608143e68094883b440488f84ef1ff90f4e2e985cb0c750d4e8a1914b0916452214bc48b0b0d08462eb85cf0c7508362ec85d10c75082e0fa934c83fb489c45b417da6ca0682073c3b10aca05f4073948f1d1200cc1068d7303fa385ca1782d50d0a2da20feca8307620b0c0fe820b16d10836a4780331d1205f4073856515060ebc1d893bd1c2e07f41058b69056e051471e420b852e0a54104821112aa36e20fec3b107662d6c14a8b5c82fb15943c481c107620ecc2b1856d1cbe34b410794290cfe379411c876f0b6a2f5a073c2b50aca33ec54183a307620ecc1d681fd1c2e08345ae8b79041634b41079429020237941a7835304d2397c17182e9033238f47568a8d045a17c435481db03fe05f43f887e310261f0c073829e84170ad41d983ad0066082c102943d28e9082e0fe8e170416038c6b9841d076208340fe8e170aca2a0c1a78e5f05c638f4121c22d15d5082e3f880331d120ec4106895b07662d7454187bb04162baa106c1fd1c2e159454183b3052e0bdc71e82431cbe0b8c1728d73041e3ab401b8e8911721fc4106894f041224c2106ca8307661eec108820d15cd090e2af856483fb0ad42b28a83075e0ec41d983ad288a08ec74a803307a61b346b982d905ba51bc1708e3d1cbe1a942ed8ead045a095c2f881fd1bca1fc43fb88b30e921dec1218b608ef70c94363474987620eb45bc837902322a32366c3b1056a1a145758a8307660eb4366468595060ecc1d686850d9b08bc14486a11d4d1a161d883af288a3a541e98a83047600cc74480e5076607f43f887bb04222b9a2b2ca83075e0ec41d985650d0a35cc10780371d1215b45af895f0412084436682b503fa1fc43dd80e301ca385ca228e948d9b1a14107856d1ae60ebc5b582c31c151a162b28a83075e0ecca4e867f95060ebc1d685630ada397c696823b0332385c1d082f705c638f22b2c3af07622ddc2b6823b041e159470b456d811250c4a43456587620ebc5bb85631cbe2a0c2b282e31c7a08b458b456587620ebc5bb85631cbe2f9c1628b7c8ac7097c20e455f869e1076a188de4822300fca0e8187245d022e36b8cc48093169c2d4841d0115003e0248ea51b2a003a084c48b165901262f9803b001e04242d285a90092159410087f910960f8c22e925f1619012600785a50092524476f40499df216a4a1a86851d89003e08485a30b52354c019800f0aca50d4762855f1d4a3be423680491dbe121c2458caa8093354c0198109001e15940248ef90abe3a942b6842d1e364dac2d494351d8a1694b0a802302223c2c28486a11a5504466f694df1e5e0b1471640499aa600cc084800f0aca157c752856d0b5250d476285f31d4a354c2d285a91df211b408883e5109a585402487d12a01157e2d48d53006604240078565286a3b1421584bb1df2044676f85a909162e5a024c5a30b52032c35093fe801f158c752800f09763b7a007c5631d4a306c76285a70b52003c2f885ed1e5e12f4a67941508563be47858f1b09161424644400f9aa601c42b18ea518363b141e78033021208043fc867f0abe003c02686cd0092044479746cd886a1dea33fcc1b1d8a364402592fd299210ac78d8f0b0a125332088c55f05aa507a024c7f110ea1fe460d8ec5079e533ca0a8f0b1e3614242b981010abe003c2648049009a1aac0818dd11c5a183c5e981108ae7504402545639aa600cc08485f304021fe4425856d23de158c76f456d8b461e542d4856d1e5e533c78584ef09c2012c78d9435085a1c94ae4456d8a0a13b433f8d908ac70f9c22e94b8821315b47628d430ba6042476f94f129de354c1308e04821304242d4856d1d8a50d408184bd045e3be42b18ea50afe0afc3b582cf1cf515b6084856d0ae638122b6c1090ada040c02684bd0ac63a9401d94ef1dbe3be422f848b05462014461456d8ac63a942d2856d1aa63be4a488edf0d0b117c24594bd108647f49008e091ba2183c029925d1e6209bc702456da9ea04222b1c1091b2a53d46a941099e5e158c702825f04c239ec6a98109056a0b541628d91109e38b2084ce050b4a524476f864d00e63cbc2d385a90ada374497281091d89161e22f95d12979042677c85a529223b7c24585f11b2a3a9422f95d1021115b62d294911dbe3be42b6857f1d4a10dc2418f2f0f0e168c3ca85a901b6107c21584291d8a12f478d873109161c0c9ea8cac8aff117ca3d456d845e08b425e8e530d42036c65345639e5e158c2f894ef1dbe15fc2c382d50d0a354c038856d1d4a141492391ee8adb195416a80370abe158c2f881d10f2a1b343f888bf04061d246e888dd04de34e41ac801b029e088c25e8315294a15b23a4c22f045a12f472986a108560f04a9582888d9b53bc76f83d110261eec36688dd1ba20134a6546cd869a0d641508e2c8d0b3cbc2c382d50abe15fca778edf07a2158c2f880790d0a1d2471687db10264bd415086010d9a) (ReplayFast.packedGroup 6 0x121c46449d19ed63f124e7c3d907b63c724e6c4a9141123262e785dd050219b2433d32310ce232248cc027003202a2478c9d511e232344e789d1139a12a448c49d18cd2275a48cc9cd11e2009c00c83d9260a18fc48c80a713a2023cad64cad87ae0f6c653c1270a7e148229cc6e70a7255424ebc9d711e232344e784ab0166329c4e889d5260a07ac9b98919139a076421980d126024c8a653c3d907b61d142b5858913a932661ea83d7042308442174c8d8d0e0f5c1ec80c7094932268de918909da471a63ac5e10b9e043c0d786da98bf058c9db4c53924231269828a14988f173c2ee866c988719ec24e4be7a9521d1c170877093472f9c50789a29837031c9054a0f83be04640d249b39366264c5074be7856a17842e78be70db6306c3a387710f56285260dc2b50b9e17845f386db00560ac40ef81a523b60524a588a1497d34f1c9224be783be56ec50a433fa01240442a7900c825b0cfc37483b1062a0c4c0e8812d2bb21e7a5f1c6b909a914f631b853d1cf92f5e1a0938497a705d45454bbd83be4f4a5bec1df2a9d2dde88e82c922a12dae2fd866c96c71d8c3ac879e96c3400488284ef22452d7e30a86f328c92d76104906496b70cf49644b47a45e068a590c065221d2c5e30a86e728c92c3633d927295cf07bcaac4aa18c9e19443cf4a9fab065532546d041058a3faa528d13708e23e12518c7a70e7128b616584fb071128763c987850e71279e36886d50bc925a60ef936f02a5257e9ca895f200a13e480a495f89f613f489e48c7876602fc04181d6918b43fc27191069173408c27a901e8fbf157c7dc84ed1f811eee30a86e708311b1e236803507c5197e37385228b6711f4a2d44bf80e2025a250c4a918dd12062548b4287db17ac302939e87a31eac2c885ae87470e8c22f84671f610e8e8cd846d1f4d0e262f98de085f719ecaca42f9817a108216fc32717d10b5e34380c704160ecc25093cf00d24c8429d8829024e485c041878327ce03ec29142d3824a548214ec6f32a8109a6201889083fb07f4972425d845e5252124d54314a1090e042865f04b10856b1a84da83830b1416882d51fc506e60dc82c3059e431a0dcd015057a3fba0b9c6e92c49043e3d98a3081d305cc73a876b02e639d45168f230372043c3c481c10aea16cc5ba94311bfa03a407382611b2a35220dcc10f075e0ec44af417381d2039c0e081c906e605cc6c481b9048608540ba81791a92518478b4243834a51840d04215821e08545508a8307662a7c1048a7e842b05cc1678d8883730dcc07480e70f221e243b885fd09021e441b987890ee205cc6c48f2305a6043c07480e7075e07040e48d49034205d455182491e06511c7148da1069e37f20b9c0e901ce05cc2ba80e901ce06e41d7810f07624ef471482bd06e607040e48adb042a069ca5541b986e61e443c4877101d251b40734173a8da3c5a087ca83039e074c0e081c9056a06e471494471e0605cc78b82431cea043c6c482d905c220dc791822d16c617c446387fb042a07fa087c1b91c52511c78181731e2e13ac1218e7502f2039415a8a83039e074c0e081c9006e043c90f87df0fee23145b18f231dca20dc116821527ed090e0e481b91c52511c0b98f1703823c0c15a8a83039e074c16f82dd05ae3c8c6c488370be213a4072822d283d05ce0dc8e29039e07040b98e7505ba28720b9c17304863c8c0dc8e29288e3c0c07480e71a9251b46c480312446487c3fb8896848706e471480e901ce0ebc1d886b3097e0aca11dc07102f611a404c41b995ce06e473a821515060ebc1d883b3069e527a10ac25f15cd06e654181c10392073c0e981b905c620dc11682f713ce50c46fe80e901ce09846a4819901b6596a0dcc0e901ce05cc6a494311bfa09840dc83d11dae11d44b4876f1dde11bc78b41b982e63524a188dfd04c201bc07480e70bfa36240718037056a2a0c02081b905ca3c8c45c85f10fe21eec10a804d0c9a3af476b841f08ea0fb20dcca83039e074c0e081c9076220dc17b824282e703a46ca80e681d305cc3b580e882e739d4074876904ba3c5c11d8e29057a03a401d85f30f2207241328471040a593ca2687f91e0636243e794171c1a15c4a138dfc81d308ec714803b0be6340c54183a31e460b14354825d151a39d413288970fe21fdc8fd8813116620c43638ae70d520d3c14e9291048a0a841c5838905f20bec324864b04d203a40b981b895cf50c46fe4a8d847638a479182c5007617cca188dfd04c208143fc884b143628b63b78f16943713fca6d425da86e352211dc3af0762286c791823b056a0b549de8d888477511c7818a1b1e460f7411d83af07620ecc51693bd055a0aac6c485db004609746ad8dfc945b511c7818a1b1e4613b41ee823b145a0b7473a826515a211b47774a2da88e3c0c50d8f2309da0f7411d85f3039e07046c480e51a3a39d450ec2d702a5286ea238f0307ba08ec2f983af07621b0475586b31b120ab478884ef05be347473a49e787622baa10ac8130d52038c45187bb042a48224edc039292d257e16a82c51b124ef4714495b82061aba4aac5a726b5253e9ac82b29263476c34b48cb81260602461c27524b922fe1ad82b2912f17c49ef4895807e5962449c41f284509ae059826a91170de498c81572791150e2a192669103089411185d329d1))) (q (ReplayFast.packedGroup 6 0x287a491d1d1203e1cf62729182875714a406893eb18be0eac08c8c4901a214a41ea83db144e26a425c89470e7a0d040b992df03820ca48f391208e7b251c06883db136e0c7c39e814522411cf629483d507b605148f343ab8a5203449f58c5f07aa0f6c62491d1144e12e480d84f72305067e06885291a5a067cb218a14833f2784068852b257a28ca0c5c4df2035034664c89e91932348c49180d10a5233ec51783ab004e00644a3806911fe02946a983a50b3e0f641ed819f0316316c08789b711c61b843d281dd06460efc41c8835103e22949da873d05262f641b68a270e7e271267dc52907aa0f5c67d8c991a460eac4914c9999324c9c6918d4f12453266aaf85291932348c49189e193da14ac4f04c5b833606545eb4923943e034429480270032278c03494b10b22029a462c8c509f2138489248bb8d560a82348c1df034214c60e28152858314c428480eb0d563b2c26440d187aa0f6c4918d2f18b6034450a852b0ed21dbc4ea8d3b1a6a34a46a18d1f058224a408c89a88d1f0f541eb8d4a81a3316c4f480d118b634bc29483d507ae10bc31b83ab9a5628ca068cc5b0a520f541eb868f01a210bc4f443a5874a0eac0e089988d1f316c51740d198b6355c4cc89230526034403489e881a3354c30e83d707b223fc05880d10956282424f849d039a1e4c34888b50d1e54b465788e30ede043a348c0b11aa6202c1368207063226dc929894681a31a4445d87d701a207646a44d5798b6187464681c11412355cb1488fe9aaf173c2eb80690c79354e33886731aa32824646899898b714a462d8d2f1a9f2784295955f13d9352e350842e9a8b0a0c47f4d2d943e14a44f18c5ba64e0f542eb83d72abe4a7c21749239a46316c69689230a5252c450f4d2d98b634b46a28d499252165c4fc4d4598b634b469583d90ede316c6968929187e14a450a89e91466289c25c810f11c635145178d490866282462888ff095a07741ec8c3f144e10cc5048c8d133202c433987a50bc2173c2ee85d7250602443ba4d4987aa0f641ed916d1f4a13e43b48d429a8b0f541eb8cfa9a5b14a43d594b125a6246a3d8c7b125a5316e62d8d2f0a5627846968c5b0dee14a4108c3d507ae4c9c1084d2d98b634bc695c52b142934a66948d2b08ce34b2697cd23143e1eac96989e298b734bc0f58c5a9a870f541ec83db234a119c8c34d3b87aa0f5c27084e30a1245a269ac3d507b6157c7ca84e31f39316e2948c5a9a5f05c4691876f005600641ed8a1f1a3e34b450a8d2f09c213e4861900d22ae0b8408e4d1f8bc2173c2ee85d71466043c68f88e29a5f0f541ed84e509f644e2696c3d507ae0f6c89c8509226534ae1eb83db1f0614247c34d2987ae0f641ed913f0a12451a691c5291a31347e1c287749a3b427c1308f7e9a330f5c1ed8bcc9a2702340c04d0d92ae341e132825f1ebd3416141806a9a07072c3cf4213807617cc1094d018fbe3e5a109c46504263c3a660ccc1090d201e2f99528854303ac1a782a1100e4a2267fc2c90fdd13362cf859d099933e63e59201291527ce14192de92af255c2f085cf0bba175c68043a3874658448b784631f2d255e4ab8cff13e5255e4ab83d507b233843b48c5299c31174aaa4c53a34e33e48b784691f2d255e2f085cf0bba175c4ab94b10ee927ce00c802b023a27ca4abccff003200ac08e895713e733844b949578ed633fc4ab89f318a60f6c8a983d5227600ac00c811d201e13bc4b94c5387b6454c1ea913b02e2165c8ac84e718a527ce1ea913b07b6454c4f9915d09da27c24f9c3db22a60f648a4876922b2273c8ef495799fe27cc681895705a20b3c0158019023a1da48204d0399fe255c4f985e10b9e17742eb89090706238c6a7877493e70f541ec8d0313e645bca5e884d0ff61fbc16482cf222205148134d0387aa0f6c8c094bd109a1fec3f782c9059e447c0a2903493e7340c2cb89d90b2e0f6465689f113e612e461f89f49a07317c681854f12f5340e1ea9189297a21343fd87ef05920b3c8938145207933fe67f82b50bc2173c2ee85d707b21fbc3fc884b297a11741d195551a034c143ba4cff87aa0f648b783d722ce45e4245896f191a3144478828a99f718dc2174cf988ca11c47d34cf7900a0f9267ac78b0f021cd2679c29105160ed40e04cf18c0e56aa677c3b5052133861ea83db20ee462c669d04109de46fa668c0270bba09649af4cbf8b1a009c1ea8597014219fa2c6c58d139d31461eb83d92b2127961ec83db18a12756294960e9397049c4f248f187ae0f6462141c1838209fc471c9d50f564b4c4e548c98b12273a0e0c8f11192238c1408cbf19a106e60e081b8997f173c2ee8cbe99a30a04623859112511a563d080b3095619c430f8694998f0c241144cc18ede4a9a65fc5970cd927961eb83db0a7614824dfc3d907b626fc5d289e491c723c44648cbf19820a0447185e10b9e17742eb8775145e32341a48caf141202cc25586712765238e3d6876f11c533164db8993143d33061408591188d32fe2e785dd11fe0a042c8866c93af06ec1e548c991e2275c4644caf94661e8451749d793ae31d60f1839d254d275e1e083c90042175c4eb81e3004e177400c81450352069405481c702c2096c13e8c752add275e19e8228919323c40138019014a2322489c9131326248a464c3d907aa) (q (ReplayFast.packedGroup 6 0x26a436193dc805705540ab89c5033e238c015839506ad00ae0ab89030bc200ac2e783d500320f6c36d811d13520cac3e6435782aa055c4e286f92be209bc96f421182ae28520cfc1e9067a1eb41c883ca814f055c05389f8830327a40abc553014e27642a28210814f06041ab88f108ba05541ec83db014e055c4e28ba50b324d7c0cf80270bba0a0c12c415b88da11020abc0a706ae055c1ec83db074e056c23683bd1f4a1da4220c4ed1f590ef624780a682b70f641ea83a707b645b498280a70302055c0aa89030056008401380190ed245d42789017023a4c9c6eb88e30f464f2c4df815b12350e9e1ab88c9014e0604478815707aa0f5c1ed845f08c6123c7c78f950916281425c89cb1405029e1d383570302117401383d500320f648b883bd260a4fd40538fa908be3e621dec18111e227a44e78157144e282462d83ab995a287a1d3c1570aea15dc1d589cf144d0d5e1ab815707aa0f641ed916b23320e9c27391a10ed246721d3c3d507b20f6c8b584ed23310d5e1d388c9074e055c1de8595091e11043b48433124a0d5c4bd448f8b2a3382220c18111e2165448f81570ed225bc1abc09306ad0ef69c78180875706042ba938e874f05541ec83db074e2e944e243a7830223c4513843314110d5e1ea83db0f910c2e3c5877082af055c0c0c45d188d055e4b9890302ae1e8c1ed83d902aa27045d28a1102b624840b083971346165450a415b82b215ec1c288ca82af05544e083db07b22e94508845d11c60a1447c891902ae248404788f1140210cc2548fa282af070466841559206055c464858d13ca05544e7857502b60c2c62385e10b9e17742eb828511c61e8c1bc818113f2024c3ba430b82b6055c1ed8c3300d2246a0adc15707b630cc464892902ae1634464815b13f1067e4e688fe82b7055c46489030bc2173c2ee85d702b61e8c4718dd70eea251c0fc89a882b7056c471837902ae273c2ba89e502aa232447f85e10b9e17742eb8d130ee9056e0ad802702ae163400c83db1866029c46489030bc200ac2e78dd70db6047447f8dd72aa626a20adc157119228520abc19f0f564c740cf93050aa6055c0ad873f120615d43bf830b13fa247447889ef074e263c4b5837f047220b41ab43a7a60a154c48e81c105061e8c1bc88f71a2625aa185c77f0aea067c0ab873f0b3a0e9c48183d707b20f6c1858c8d03821e8c1d58a0b139610cc2aa8a21145220cc36e91932332123c45343ab92060c2c0e087a3191a20442ba819f260a055c141876f0ed20eac48f88e7121212a405993448757240c0e087a303b60de424c883d07790c2e3bf8575004e0d34015819f260a05bc0ab83ab1336243447889910aaa22643f4830b11c611044a8430b8616499a1d5c77f0aea009c1a6802b033e4c140b78157074e240c28d892b075623c448f8675092222a425487a311ce238c18593f28a3720443bf8575004e0d34015819f260a05bc0ab87ab1206146c47181db06f222144e58879264e278a43cc7a311c221e444c488591c60de43d1815b074e0f5c1ec888527c65644505867511521b744f58537144122164718c9d1201146e2a985cf0bba499c336830b8ede49e40f883ad0b46178401080270bae23c4142869b01922d8c0eb830b0a361bd2408c77f0aea067c2a9930502ae1cfc2ce83a71206285c4f88921102223c45008555113220cc3f48885132a19d424888a709521e8c49188f8910b070422089729023240c1eb83db12591dfe345877e8f933e4c5118fae89330de439f83d507b61f9c419817f0932040427892c082af055c3bfc19f188e154e1ea83d90b2232620abca11033e240c4bd88f1140a0f5c1ec9305124a055c1bf866913ea55542be80930aa63e8436189a50efe0e6c3b788e327ea1e8c68988fa8eff0f541ed8f8109da3e1a0cfca270f921dfc4fc819f12061e8c50a85770bc2173c2ee85d711e228242aa89ed113219d441f89990eea393c6a2419f93f228542bb81c111c626644788a090922244c0cf47c98cd21dfe51787c9144e32bc1d3890307ae0f6c2ce873f095e28546a988a5114e1dfc45a8833102226cc44289b71326287c25c89fe910b16746578d53120612bc4538885142a03442878a1f195a27a24ffc4991252282465f869311fd143e25c850e936717842e785dd0bae3234628899911fe49d411c8774925b1b7436f89b28f9324b44fc8a2f195e0e9c4818a270b3a1cfc2578d5311fe1dfc25687c8925b27e46288a09195e24b451389ed874e240c25795a9142924b63388a2e920728cc481932713d9240e50c802707aa00641ed8a3518be33144ff9305125a283448180a7095a023c7d78f930ed2288e2768fb6941b232451587ab198a27fc51a8a1907ae0f641ed959127c628342538433233212e44f68537144533162c88c5f87aa0f6462f8c99890e009c00c93052686029262fca351432009c00c89ff0f5623249829307145624b405389030aee023c2568fb298b70f641ed91a297b3343485149e187824052491c28511c5244e47889cc895f0f5c1ed86dd0dbe3312058c0b3016235421d5c3d707b61b7436f891281a314a468c80d0833f0a1447f40d18a5203440cf84af142a0eac4948d2d00560f5400c83db139e289c25c85792306248c27c811d0dae470a491c0d107aa0f6c49143ab81a214a40cf93eb0756) (ReplayFast.packedGroup 6 0x25744b388f5092a22649fa897123fe15d42c48cb512f2136c17c815b12d912569a184918ba2177c4754433919623249a195b711ca07dc0fa92d1041607cc219849106d61be4af489bb041212544d644918ba2177c33686a10c5910ce10585d10bbe08e41bf88e10cd9056e3b48433092244d40ad914691cb23bc47d88cb03ee07d4968820b127624e449788e90df208e49a188e491df232c2e885df11924d0c475c2850cd9232647d81f703ea4b441058025002e23ac47780a5119123ee065801f91961eac00f48c98472232247cc0031be923de0018e2291eb07dc0fa92d106d61be46eb89609197232c4be48f3913e082a465c8cb03ee07d4968820b0472270a473c8e70c5923c64428958919725f40fb81f525a2270c493837f0416099c465828911c22512472d5b71282024c7ad48e183ea07cc825822f0d42429a465c92706fe232c14288e103ea07cc82585d10bb22394476c22f214e239e087863a91cb221449b48e385863f6a470c1f506fe07dc84881f32096082c10482951bae24d2465c025002e029449388c98416099c0fa837f1eb6023404988f50cd20a2a45ac0031cd922a610588a784ce0a1a451c125063120b60fb81f307720c6c41689449133082c1338288912b06f41e5488583ee07cc5ad4879847224e2433c1f9133d20b619192c91369209684495ce8fd34b2449b436b86d61fa44ae838712291fa61bd837d120d0dae4a9899f06fe243a1b4c33903ee07cc964423f824e5932105c20b06d62512105c36b047e16340fb81f303ea082c33e827d0502071c0e683690fd2281c4be89d303ba49543ea883b25da270c1bb83b706360c8c18889b4902302443f5cab31ea51fa611f820b05060dac47e4369847e082c141836b06d223f23e4c39f141d1dfe97683a086d308fc2c6820b06d6281c254866913ed083605991e0841708fc105877f0f921fac3f48369101e2044087820c902307dc0fa814506860d2419e88110c3e453c86d90b120620b0c12f89529023178c0fb85d10bbe17644dc897f0d2e271c1bd9526901f07a495347e98fd21dfa3f5c36b11fa0dac11f858d0956281a3f4c36b12fa0e6c0fc836b134d1f263bf898103f2375c4d5477f8522082e1b5897d06d608fc05d820b055207e44d3477586ee270a33aca25124e15e4509436b8cea4d0c1b546f98df2241c1bc895c8df30ddc1c289148dcb02cc28d468f83ba56c21b5c01f047e1ee4347436983ee07d41b4836b038e1e34105468f8cea0a440f981f50cfa09f40df9372803f007c00b868e8ceb08fc33a85cf264e007c00b806a8d1f4b4c03546758bbe1744141866c8b9f17442ef866c8b1b031c343820a8897112c47045558866219a11fc5cf0512265c11f876f271d08fe01280170cea08fc052858d2b6d08fe4a686751216155434788ed011a173c14686a11f1a17b40f98f4d0c0a07dc7b381f51eb618b434588e50bbe20bc3128989115608fc3fe928511451a3e2aa894d0ba2177c2c6866d0d4224cc316c1f30c5a3d341178f8c8ceb4c144cb462d83e607d4130904b045e429a2f0d0a11f0915564a685cf13160ddc1c089890aaa261a2eec2611fb1175e1308f6c873307dc08c839905d5173e6eb8987126607e44a640b582da02d22c6d343132d15560fb81f5072a4b422a9c68104f914e62a9853909c213947f945538b8a47fc20e4539a23e3fec27d90fe8a371e8c8f0450f8f161e0c1c689d706d912be00c80db18d912661b683690cba357a247c26f0511110638b87210f3d0f6e0cd807b26710f669678b4887af18142f6822f0c4d0f561178dc8877b1e4c3c28730874f1b9430d4357a0ee2e2c4ea8cd286a70104035434580321d2c3a7862c838313e42719182833f13d427984df230d03467c2914d02ee402a05ac1f703ea1d441b8402b818e0d2405e8286804f00640e680c1018a22540a94021868a07b200cc02100322592010c0d1004200661de80190d16009c2ee802b04b633cc2e780190d16177433680d107aa0f6406d8d0d090e1dbc851402b81a2006434580270bba00ac12c828905160e4406d8bd88057173c00c868b0bba19b406883d507ae0f6464681c1076a0a4406d929d2686121c3b7892914120e141a9402192ae1524015401980420d5c010801907b60e9c0cf802b07ae26c447992a1050627744c680b50cea0824136880f103e0bfc4f1853913d100864f5801900d2240200cc01900560d5caaf8a2e8033006401080cb00d50f6e49f894906af0d5c01543ab8f5e36721d3c02b0dd2008400c834102e60eac1d383bd262227cc03543bd805615242a389e88757070496f43a7876a52bc4f543a58dc2143a108c76f090d067e015955f033e27a4015821106af15243474211851607041da94ae833f01a40cf893f13620c8c18f88e31bae26820cfc19f00561ba418d85cf0bae01a449f817306524b7c4d082830c7a06020cfc02b03824b7c0b941818f4e51ca0abc8250fe505563c68770823f1ecc3d7828c81631ba418b40a7871e14d2015c18100d2055c0aa89c50056029c2cb8c490302055c48180d1004e17741cb935f02c209640e088ff0756283c4d486c306564f72015c0a70b1a06040ab890301a208441d284af11fe24a451380b1075605640ec859d005626dc287811f0fd500ae0ab88ff02aa271448180d1033e238c015831b0672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8400b80ad1269005e479801700420c6c48d87e90642252c35087370a9224f200bc017004223cc48d801f04161ea445483c1014e24bc43c891e802f009400b80a50042246c1058267003e07dc474892f120a0a1c04683c112473dfc1628f6492430b547f047e983ee07cc3f4491f83ee07d484782c5213d247681e91d1203d246e3b5801e923300844a14917804224ba48ac6350c62056a489c8d5034522f633888bc9223081c956860f0205243e062802c921b0ce49c2490b8136027c0914909985e4834b1d49078956292a481c51f27761bac157447788ee496c2e591cc920301ec02284770152520c2fe86531b5219b2000c0010016043247fc7930f0a1cca315c2c903fd18a631585b90c51184630896128897112c1d2401980322c8247ec01912d123ee00c89e68acb00642b242d780320b5a478c0191969113e00c844e90d7006443541678032059a0bec01902f9235600c9364911f0064b15481f803258ba40cc01926dd1f9e00c933e810f00640434677803238022f2c019103116c600c92c2877300649f3439980324fa205cc01901710bfe00c933085c70064949429580324e62134c01925d108e600c867683f7006446a41af803249b20d5c019035502be00c80ae8253006409441238032048a016c0190059056e00c85e4825f04bc96940b588f252da010c021016a02b600f820b04ce223a010c0b5015a00a40ad83270646260c010896082b7056c6eb80b482b700a40ad80b5015a007c1b9820b04ce0a244b081af120e0aa40ed83b7107220d440f880b05fe305c4ba896d04d2258a05ac0ad0052007c1b9820b04ce254c18f8239051225840d783a1120e02d40ed8979076e07ec41e4239815a00a44a9831f02b6007c0fb81f30782415414a839112b902b601481f703e62564056823882b7056c17140ad805202b21b4c22f20010b8e1058209005207dc0f9895904734b240148953003e0dcc105826706360f041a0828912c2260c0d787a30742241c1dc80b5107a25e40fdc7e706d625c20adc02904160824056c36912b100a61058267003e056c1e08289035e009400b80290cd202b2014c20b02b600a419c839903f6082403489ae83f7082c00f815b005223ec1cc82e505c605440fd88f104721dbc2d848f183ee07cc0fa88fd04c2411c7e4905311e2413247ec1f703e63cdc7a48f591eaa23c627e926e8733009400b80290416099c1438399014a007c1e088fb11e100a61058267003e178c01485d102b60f041448287035e0e8405a876b0cd201a40a2815107d6136c1ab89de82b7082c13388fd05161a840ad88f091fb17442ec80db00d223f431e88f091fb036c35088f091f7082c133801f0d4248e22d8c0df01b6082c133801f03e607d42d888fb11e20f041718289035e23f47a38fc902ee249a47ec20b03ea08241178fdd1ec60da40bb891091f707cc0fa90b3045e413a478c1f303ea23c411988f5845a3d5c130905091e307cc0fa88ef04c24124117909c91df3d2c1178f7c91db072468141c189ea0702109c4e7042504b63d9812c91d72a0c4ad429988ce0a623edc5ed24a10e661a183988d731ae43ed48bf81f222fa44bc033112d239e2f78a1a91cb17b4b3444458f661112471c4852a052386371961c9197000c6bf48c980063a42453c0031df522660018ef6910b000c6df48678006391a416c0031a7d20ae0018ece901b000c775477580063bfa316c0031d6d173e0018ef0892b0064133820b25c112462be95fe886713f4af5436b83b655b20d7c20b035e0dacab98433047225f2219c36b2ae607dc58e89c286d7007c1ce88a8835f007c1ce820b04ce0a1c0fb8b1d003e0e7c1ce95731b52269c00f83730416270c4e98a0706524d5c406880b105620d441683b70ee64ca200fc20b06d606bc00f84330472238424a401f913206bc1b5801f041607dc0f981f50f5a12442e782392096424410482950c59173e24881af06d6082c0fb81f3125e082482b82951bae254a248c885035e0dac10585d103e617640fa8959126e08e4476904a835f06bc24888f2835f07dc0fa92d1003e173c49c87a912ba06bc43345cf91521246248801f0b9e02840fb81f525a20dac2e885d912722264473895c8b9f173c248c1f703ea4b4400f957313850dae00f81f703ea4b4498284330eea0dac00f930513a50dae1b5801f114e028424848a7803e229c46485970352238c465814518e9238e0fb81f525a226f2465c8a708660ddc4e448c9914e10cc0fa801f260a0dac0fb92d10b9e0a143ba89c8914f01a41b544338866007a37cc26504be3d7205ec0bd240d125624a801e86d7082c1b588a688674c144be436b803e23cc3d4843306d624bc1bd862d835e24d224ad30512890dae00f88f30f5210cc10581f303ea043c24a820906d6082c10485e303ee17440f981af12a60a5416886db20b11256478837b035e22144ce4433915223cc0fb81f525a2082c0f9888512ba24e44d6820906d757a40adc6692c79007e00f862d02b607dc48781f525a224541b58433092a082c11c8906892b07dc0fa88e321210dae0fb81f525a212541b5462d91961eac0fb862d05d6051c9f1462d91961eac0a893e2892b07dc0fa92d102b6375c37c8916886700a400b811c82b7006446581f703ea4b4410585e3005217442ef85d9002e23249a195b70866) (ReplayFast.packedGroup 6 0x1c9c08686db056a0b9c33492c71aca00dc07042a18cd24b1a135c6690f91043606687c90baa19a492c40e1819a17dc39393b101c2079402487c908ba043490f88490cd20f849638db083cb0334a0884bd020608bc0d6c0491b5505662908cc280973884712848b1c3901260128159019a533c3e485fb0092012c74c84751daa3bb42458dcf1d75012e066876b299e012473985fb004a15d43c787870386072c28084f31b0e3c1c0a483cb009606b45f3836d23a609044958d46835b168c46c404b8f0e070c066876b299e01242808d8709e63c1c0a483cb1ce600943c785a3039603c41b688d880931f2433180cd0ed600940ac878f039613ac26f84e7035a079400a8023126e03c41b6825b0092398c7468e9f1c3637a40a488150d560a82024c48304d6012c02492131db63bcc2458ec083cb13ac26f87c9019a0794241857304d7353468792fd057d079627584e7035a137c066876b004a15d43c385a30386072c2d28e631d1a35dc74f854f02920f2c0f28d3123a62f9c46c41e584ca05ec54c41ad819a1dac012878f039616a4a7785b309760dbc6f48e631aee34c4755826302f62a3c70d40cd8b4e16942d480cd2c2a12ec01184d7035a079478a84e71d6107962748902835b1f2433480cd29de16a42d985a319862ee40d6852114e601a464941ad9bee09846a0415984d615e42d185a50b52332a066c159035a168c2d285a903ca15e46658c9f019a122c1db84e909be139c7668f2708363ac2066c7c91dd2033427f858283cb05640d680250b46169c2d2826b15be2b8456384b9076e122c7748ed5299207921dbc3b709ea13fc0f294c91e0e3aec20d8e98876f3c546ac8ecc84d7168c2d48ad8835b06b477694c91e0207962818426835b13a47804159804a168c0ac8add0f1e1e1c2ba87710b461f243348cdd1772169466c8551035a02842d1892d177106b62d485a3198619c41b9879903aa0e6c1ca8c7118ba076c0d6933511162e245f0848b046e24920acc78f0f0e15d4012877106e61f24334879903aa168c2d3859b0b4a16a467e81e517720e6c1ca8add1986336466a8cdd18e231740ac86712976076c3d2873f11162e2441e8835035a08dc41988a517c2155c285892483cb009477480a103ca34f43e485750b4619ac56e8bb9011a29cc24380cd00ca47ca0f2c2d5058a35f4ac38e20819b1f242ba8d3d090e05dc215804a8143168c6104025879e24bc3e485750396070c48f81a30142022439781e5004a168c1ce8bfb03f22c9a012c7c90b4600941fa83730b46077406680b304d6033c3ea883b076e0b2c3348c26819b0dcc2d185a50b520332012c3730b4616942d4843903ba0094066cccb18320e5c16582c318b22fa41db402581661f242d180cd0cd20092066c1dd05960edc41e87d7019910e62d183f594be07e452543cf923e0f3c6c389330b4616941fa94ff1af90fd648f85750396070c47981a2879f24cc49785750396070c48f81a30b4e16942d494df170e13546ac8d9b0d4a176c6bc94f1079e35f448d8c1d183e304c2f883f5087249da499c7c90aea072c0e1891f0346028c2d385a5126e361c5c38d9b084f109c4994937979e13a426f84e71b3636349098d76926b00dcaeb481b8e4a10b49664427979e366c27484ff1b0e35dc213881a926713d46c6492f873e0792070c5a70b4a038426b8e7e923f168c48f81e50e5e0e7c61085a3125b07e45a4491fa99207940cc8101123e012c6a384e9297d247e0f2891f09be13a4273892d25fa1dac758492d8ed63c9a48fd4c903ca24b478384f5123d24b6a6492fd1d3213fc48fc76b1e29240e27f8e988e5f0794481839f0e5d240e0f283730f9215d42d181c3039616a40d180890142295c5d9839d172209ac3348bc68e5f247c0f285a302020664a64839d12062dd45c88d4700961cbc725832915f91cbe2d185a7177e24b45e487270e5e3c5427a8f06925b14ac0a48f0692571c94025491f8b462ee2481c5a30b4e16945df8bc309722ee2479c5a90b65160e2418e8c83cb1f240e585750386069c241847d034a53242d185a503ca3b447498eed0a9e139c66c41e582e2072c2ba87c927de070c0d294c9034e11f433484830b06168c2d493ff125623cc4818e9f09ce0792481c7c90aea070c0e581a5034e120c9f786690b52168c9ff842d12550a8612f82a091e753242168f068b0715d4294858303ca137c2798e9883cb1e1c2d185a919ba07942558cc28b071f2422e8ed11d263bb42f9803b09e6153c2c183e68f93168c481891f182215d40e587c911e5247e2d18903123e2eb2495c78f0f0e040402582bf1ac24e8a494c0db124f00f4a1f806a924b09f41038106923f07e459e491b9236366c1628d6a92370b541618e38920b176c2e6866c920752e4481846108ca3a4ca5c890308d211846ca8d409207240c746846b1da1240e768846f1b2a34f2479c5a30b4a23cc56e8ad30aee2b82479c5a30b4a52cc2488cb283cb29cc0f28a3e91d30d043748173265e1ce244ac4db0d621d043b8484f8d0e16a41d9884e8b131624983450fabd2412c1308f4c866f0cdc2879577062a1e0444a48a9894e4cca43ec6a310f921e6331866b103d1fa6040814b2b1514862558cdc8477193467c823a8993039427784c8825717cc01d84ed298d02b6481812b0a4100962558c26802f)) (q (ReplayFast.packedGroup 6 0x345472d8d1a8003160c070803109de012c2d48001286a022c21c8ee91d9a117c24580391e4e10b4643403980620384277803907c2210c43a920123fa022c284848b04821322070c04b004a003c07194d501c1038e0258107006210e478a94df1c72599c071808b009616a400094351d9a122c0d691fd102648044bb82411bba043414f42418b861704151410d85ea1f62083c08b0062117c2c180e18712533c76a404b811600c4083804b08be160c12080e0809700c42f780390a0a0f94421920123fa16a400094350116009400785a50526090470e80b501c2012c4bb810d1cb6368a149d20123fa16a400094350116009400785a70b4a0a4ca628ebb016a03840258977021a396c6e3404b8116169c2d280e11e62012c24582be854710fc00483fc84830b1c0184107806217bc083410d848237ea000c025001e53540004107835a2ad2000c3ff011600c401c84bd079e0a8c42687e1108647f477e810d035a08bc0838435091600041fe43ff897a04341178103071212f421a83ff006200e41e782a31086204c08683dd035a08cc5688e45096e4e8c13282611cd637c432a8d2111ba38841a694f2896f12f408383f3011600c41ee8025001e168c2d4848502a2036c2178db2879f00c425e810d01160f742d185a908ba11b422f85831a7a08bc08383f301b636cc217823302a2137a1c4c025001e16942d480b51dd104362d485a5004a003c05a81ad0062022c1c4947b0a0a117c3b48ee8811704347798031011610b425e85eb028e1482045c10d0b46169c045854b1de5022e086808b02a23bca045c03107ba1e1c3ca808b0e6a051c28584b71b0213bc1e7450b8f2a1e1c0458735028e1bdc2d385a50a1613543528d81006206b4acf8f008a1700c40d68f1525e6361a045c10d00621e1c3ca808b097a1ce42f581470a162f3a045d4cf035a169c2d287251e0e022c6018c0509723002086c54f021a14247768031299e5324a6f8f011c4a0b1c6c0454f8aa212f4083854f006206b411783888aa316a4a1a8eb889bf39144798d24821b542c086803109be14a40e885a30b4e070c6738c9b00d229d45a6855102a6532466a84e11bae392c1978c728aa3168c2d3831b06861b94639454f80620f7421384e1299e3bb226fc1ad0b4e1a5c26f8c1c821b14a40d685a30b4e3094045c795011500c6012800f28ba00c204ad3d5197900c6012800f0a9e1214698810d08ba166c2ab8e9f29b23a1c74985831d1a122c2a884391d6206b42e384bd181e17a401886ff01960254731872f04c237a432a867504ae0e34144472fa8723c8204ac17504ca025233ac5a30b5219d237fc025001e153c2428d310b8e12f47498c0f0b36155c74f94d91d0e160c746848b08723ac42d185a90516099c5948de90ceb09bc6d8822f1685171e2cd85571d3e53647438e930b063a3424585a902a210b42fa8e41165a18f4116860f1b61153e2ab8e9f29b23a1c74985831d1a122c2a884390b8e153c69845c78b520094007808908c631e42168c0f02021bfa2cdc025001e166c3508c0f020219a437f459b8aa2155c74f84390a9f009400784850a9e036ca81815105e5160e01294d5001d15462ab8e9f29b23a1c0d68025001e16a42c1842d17fe154474945838b063a4c2ab8e9f29b23a1c0128551001d160e25e85571d3e10e475885830e0a171a2c1c1ad0b5212f477e8c13182a3a64a648d77126a10d22bac5d50b9a18f22b9cc3904122f7a2abc439084e14a475887870b461e542ab8ec90979155e74985a9286a10e4012800f1d0e109c6dd855189165354746410d80e201bc086412b8d4e04aa2a7c025001e168c2d2950c8a433604285c1ad156a3bb4a6794df1e020b1c71244df835a168c2d384c18a56309225dc5cd0c75109e26084271d62366c27094c91e29109e26084f909c6541c6bb42c78bde0b1a1e7c1ad1b023c0477692f71d250ede2ea86da8483537c6ef41ad87ce10e40d682411d060b3c0a28d9a84830b4416a8d71028a06b621381ad1cba0f9c1688e3a835b109c0d68e11004a003c0e887950482040c103831723ca0f3a120c24103a2070c1db42418bee109c0d68e110d6607dc012800f0f3a1e3c0e8878703961e543b691e51d56090418b41ad85260f9c21c81ac87b30f645ab4241848224440ad836f0e4a093c47444278872109a1e7c76d079d10e60128769001d109e012800f059a0b246c143f5807e04721f3c0250ede003a163c2c720f90f3e1e78d6d059235c21e7c2cb059e38ea15fd4c51d7506b60d68e83057a38e2150c39d052109ae307863c83cb1a8494f41ad858a0b4470a410d9d1a53bc6f440e18b4e169471094c51da903362f5803907cd02864ed922c804b06b40668025020608bc25e4025804a06b2024c8070be64d041ef402584d603342fb80250e4e043432086db1bae52ba012c5a9286a0094103879503a20c5c0f28049019a1f2422e87870b46070c3b583cb18e20384194832f0646028436b8c4481c3081c3cc81d51c82392472185f307be210c8fe828912ee09f4a778e44804b033402485a30b4a009433a87c90f3a1e3c3c381c301c20a8436b80a10ed6198c1e588fb18e224441948da6854303342fb87c905421f2433482be876f206c0a942bf819a533c6e385a9286a36dc02485a30b4e19042168e311b99038606685f70f92) (q (ReplayFast.packedGroup 6 0x96a3a7c74f0e9624524e3c5f50cd9237646e929e938b0a8c92c47118f421c424e1c3e70db527064b59042937f19543b5881f0eca1cd24b3c7930f0a1cd206cc0d301b200f41cc809b12cd25764ae84c8937b43f4382917e9377207c39849b98f5226a408349b788be3ea24dad2eb0e661ba411543618cba0d824d9c103136303d441e49af8ea2546a4d6d3c30caa55242d149ab8cd6198c37649a98002105c375826886c30d8412b49a787fa4a924d2c449240d268e7df87051f81169e3d985a693430f9c36d85c90de9267e02d822283c307840d147678eba1d9a4cec7a9133a1d6c0e5499d8cfa099c10583b3133719843d489998cca1d6c4cbc6ed020d0cee15483a083031ba419d8180932b1e9c1dd49918cfa099c10583b30f5e207c083498f83a208a24c6c10703a21bb411443098612041a056d23b0159262e2808674931319d42828abe930f19443a5815a93072554377815a9303102430d497f8cfa099c10583b30cca24ca4bec3b30002498a4bdcf9d0e0a3e6a4bcc3fd12eb03dc95247678ece041a4b9cf790e063df24b8c9710a02140c8834971a2061414897496f89fe3ffa4b6c5050a0646224b5c4fb09fa13dc8c746ed8de21bb40ad496984ce082c1d9824d06be259e09181028eaf1d5c083457182ce15c232dc65b020d259638c8723020d153e0ef854e92c719540ad496186be020457a495d86be040a4adc75b0eca041a4accc2d0642319a4abc07d019125264a4895722c61c1c8ad49578e0a1c248ae495383be06824a8c81f0e65253e04980911475253609b81430205252ea9c8f74929343e487b870321e5251e3b8878b0c3602ba12ac079093209524a2c0831a15250e03b80a49283185c663493f840e2a0c14a830d0a42056a389c0770e25240648085b2927708a446a8129020524e60e381bf034924de3c587810e6512d625a84b2926b43e416a8ff090e721cc8a84933903e06ba497c03d277e048c285492d8ebe0f9a022c045090602a2495c5eb273d24960a5813907fd247e0a581390205246e09d814d020519e61ff80a8800f17ac22f848b000e0f8a0bfc7af0e8e199440f810702fe19e44474911a94e1cdc481c5fb103d23f646a810281bb03c401640d581ba035408148f3809e54da474c1c7039a03fa46fc123249d23763ad82a2889f113c2b548d98f2215c2463c5f1006e530225fc033097d2296446852c91171e5c3c4873490fb020c03f836a90e70b54805483d852a0aba41dc69d2acd20de2b388ec906b46a486b90ad229622ec8cd4833875e0d14083481d82d200b240dc0d7020520662f2808a902b2a3416a82c321c9201e16182cb21711fa67a9822d1ee91f960b487e382ca00b23f0c7350dc60aba3ebc08308b115960b185648fab0ec409281028f930d0437485490f4e28c439a86310c6a23ec0d7868111d11e7ea56943a8f3b079c05d81028033035c042801929d90cde152838d066d1e660b381028f2b13cc297478f83d6049cad243df8be60f7a3c3c49504f91cee137824280b7016c02b81028e5f17cc733472da5921c2e61d84d88dff129c5d946e58712060e0c181028d5f1494b0193128ae70ecc1d8857315051a7e3d083270c3e4ed440e870a8ceb19d434f903b09fe406a34fc4e709d2408a33ad5b3208518463a383910ee1171e06392808b53020408145a78dd254f220ac7930c2a02f420a45a596322c0c34b8325160d000600086108b4700043f4459b800221f2220c0010881160e00096368aaf0004463455180022a7a2a7c001168d14860008aa0842b000410a450b80022ef226fc00116c5137600088fc827b000409e44c980021f8a25ec001129d0a6e000829a896f00046ae41118002044221fc0012b7110e60009632886b000472c4427800220621ffc0012b050ff6000963487cf000435743e180024c0a1e7c00127810eee000964487130004a0e436b800248ba15fc00124c90a8e0009408853f000439d429580024d62149c00127a503de00080f68483000414a41d780024a8a0eac00111bd074600092ac839700048fb41c380021cb20d7c001035d06b6000921c82ff000434f410d80024852076c00101d9041e000879e820700040eb40e383b60de41dd817e81c3076c1c187e506d502d60ef934f02a5022e000963509b9012e40f8734807348349c84031800207cc3a9875f0cc64ab40ad40258c1a21ca007c65504ae090c98b4001800200e4018808b08da00d40d68025001e17cc02583e3109a1fec3f782650ede35c2025c3e70062022c01c846d035a012c568826508725324739812b1d05012e012800f299200c42f9808b007211b401a81ad028e0f8c42687fb0fde0994025876d1cee1384739404b828e0094007803107ba109c3b78e76807300040188039016a343ca61804a816b000404580310b5223cc05a943501c235f46bc845f091652f442191fd240225dc7988d65099635a205ac001004a003c2d185a5179e066c2cc845d00022f3ca648031097a0f740d681d503a2070c0e58145028e51ec11782330206231441b4039807223cc05a80e1804a3a8400740b5806217cc000808b0b522f3c6be943508be35e41ef848b108647f490089771e62359472d8d688097051c6a640398002022c0188025001e16942d485f3016a303c69e943508be34dc1ef848b108647f490089771e62) (ReplayFast.packedGroup 6 0xa0c142809706e620845778325074a29f41bc838315da2ba433082a4874b0dcc48b84af14322ba40b09568864b0034142882115de2bac3d48afd27ea4fccab585890b2a14a429d8aff15ee2bec53e8af90f460c940ed83a52ae20efa410c00d050a279c9f98545171a279c9f98545012e0dcc0068917107228044f3800d122e27944f393f30a7614a4ab585450f6a00341428283140e55cc410483983ce036c0308065028e05f2410c58910421e8c54981db077e20e44418b9916f62e6c1d28b9c90432d9c5dd8bc116fe2f141048821074928660f380d70fa9285e1f39376854b0a944174a1586520cbc34b4a0196de0e0c54949eb8e8a041a4f2c7b527ea0ec415489d70de2137a04bc097001a2bc404b800d14022bf204bc6a1012d234e3ea80f92591025e03488d3001a0a14b0b806901b627944f5800d0506032c8778f6f21ee025c8758685265a17241f7409788da00d42f586c7109a1f4404b943300e2425c12190ec94271c9417946858d0a08cc116907094232ee45e4852b177d046e08d81150059283e07b84da91a701a4ab588d2877305941dc4a0d8faa54549644a0b8ea624da504c7d501060ee2503d5e117260c8c5bf45a5875e1692500c54527e527fe214960893d7279c3b793f493cf01a446949afa7da13644d74225840e08940e8ca8303a127960a8800d27e623660348b9e91a700345cf4895989e0dfc55d485ba2f645c47cc47e392664b52006c66900191a1682d822f21ed16963f2891a8a73007c0d381a9007e235220ac1c911b10be6132825f1ec1095e87982651ef104c61bf8aa481cf07e460340df85e2021e26c835680330ddc1c28aa2801f42941308f8a801b1a8c34d8283001e007c06f80db01ae01840328069001a1984332808700320ec409287d513ae1bb44e785e50baa216c14f859b241e3cd43a98c2f05e6051ca9a8a0a803301a461480db0506003c00c943101ce234c693825f1a2d00660438661001a01a4614806501ae036c06f86a30d360a0c0078285003e04c4959801913ca095c4f5882f06c616941b595bd13ce4c5c17e808b0a7231ea098c283280a021c330800d00d230a4032806113fe036c350800f050a007c3458131140e279c17e8a00826301a406b80df0d461a6c007828502064a6c48d836b02424fcc25e82eb180e2c645c190b4810f1994330800d00d2035c06d80df0d360a0c007801f02a24fcc17c89f5010e1bb419c829f0262576a17cc06528621f8a043c14500d230a41418a0d02a2036c00789f505065014287801f0d42037c06b806100ca01a46148661028a04e4507800d050a0d2c9f982f9010e1054b1c95c30d0a282220ac6650d461a6c00f80af04d2041c35b932485f3007c06b81390bca037c08182f902a201a403086a30d361054a5a84df251603ec44a4a0f8486281c0818a0d81ce234c1074a0b801e4fccaed89f4801b01a461480db0d461a6c3508283001e007c3308665103e206414f875326920eec08380e711a600341074129876204a4016810301f20c62500c50f140227a44f949f59a0e428a469c8d315051a164fa8684941308bcb064a0782ce1f5a4ffc0d701b6037c351869b0d42003c00f806100ca01a4257839902fa1f540d3814506d61da472a89ff161128160118d0a93ff4f348ed83af13620a4a342c2650d0a3d3a4fac22f04ca3ed411782651f36277e22f8faa933311bc230846b1f21234e469846d010d234e1308df2801f1994330876b001e1ebc3508069103200a440f48198e661f0e0a888d28ae732e4659857915a503a613090ae801f003c03480291331003e334806900520a0c0348c29001e018406b80db01be1a8c34d82850ede1d6c07489b92542342ca5b802301064b9c41489a681d330a40738a830db2021c07489f7028a083a074c47108da3bd2043cb2b13be2f6a007c0db00ca1a8414182850d361a8c06f80d7001e021c030822300d21dbc3ad93f501d205443e185730a951f0e72a8b328ae7199433089b90872186c0ad40e98ede4fd43ad876b01b6019414182850d361a8c06f80d705f2003c0438061044601a434580cb0ae6104c36c87c31032576c07447c3abb6314c4ff81450f8515ce04389f5105215cc59949f58cca1984351869b039227d4501c4392c72056a007c061044601a403294310caa27243f189eb06d61dac3b7800f01161b6417e87c2940342741308f7c93ff426c888910b0966445a30dc6ef0c352606377898093fb4174117910493f308b484649f7a25a44642368f7a93eb1a8c34d81c911da000413486eb083127ce84c82611ee126661d886a30d3619844cc49f18cfa581a4f7c81f106527b61d7810285bf2c6416f405d80ba049c20c49eb84b2020441449e980761814117892a8fc707d403081390206132404087e293cf01a436c49e584b2020448d44b3891612cc75f8f30896b25dc24584b493c7117c3268073091651fc4bb49df841230d2014c02912792776091802d01da054a4d9cb2b18c20c8c0b98c348b4b0ebc1b189b28acf0714293856709b50b7e2d28697065e0b7a12bc2570ba6197408382570992176c09386f486cf0d9c47649db843a00b24ecc3e7052a0bc24ebc6610cca02bc4cb49d585960b3481949d38dda0c524e7c6ed267527360e681bf085a054a4e5c0472bbd272604095088143141405049158102)))) (q (q (ReplayFast.packedGroup 6 0x295c0478a9a97d31c1c3848fc697cf25c45794bc5978a2bc221cc12708712f8603e894c86572bbc57f832b15d1038e56080e318a916a603e85a897bf55244ae4bdb865a0c7c6224bd9814602740914bcf826e29261ff93aa84930924947494f802a269a124c94f049128de95287cc92e328dc543808d149125be4b88ff312de400a5d5c67b1d012ea603f8458964b2c94543838515e52e1649687530002284a240c48116792316462912a952b1a5c2958b1094eb0ff426a4a6994e629d42958a7a8943128463544c18d2e130461044818902292a228c4e122290cd65298ba9152a2eac5d38b71170a07642284157866a055c1014a3f94d2024c0488a3e94d32b340468a688b5f1eac3b785ae978b291c0468a84812f074404b4bc3833602aa18bd63b062d280e44182ae8d97049c22a8a030f261b2c88d4b21964242da5e0ca13052126864d08106977f07a43db83ca977b049c9dd96390451242e0cc801f121528560fa81ae8fdf0a240f487ee857f1e9c15f49d78d46275a192ca15064a2db25ddc6a105210946128827c8fdf1fbc9534baf8f4e2a0c5bd45898b12040a5d2d3cf120d2e76151815a882306640554317987610449cd8615062d2e6e9e189f497273554aab827c946f024c0488a36971b1a1c5c547ff9b661ffa5c5c0c704f90cde1378881050e0cdc61e488184de22025c4c10700021bd25bfc27102052dee1438291017609f2500d3cf0515154e0df8552937f13e427d9002858f40048829131058e42f2452c1f5137d0d8e44182b282df0d8c0b746cf90921c0c45246c98d9e16f4364469394024b92249c6932406124a4b9c9731efd2d8e16890ee96b70a4463a80aa837b06f4953829096ab31d41484b4d8bf6241436d4b4787a6271a127c24f050d2d0e15b82cd21c92cfe03c8b2984e65602590c2c522392c6612f90f2835f1c540d74289875a0a221aec5f70e3e1c54ab3835c960f1ecc3d7829093ef1edc29a42b191060ac23d1c7a313ee43f248ec4ad14bd23c633b849c876751a4afa428987660a1e14482868e7b1ba4478418ba3a21cf427b818a8e7b474439e891c95f7407481a84e7207925ae4b588b895f34a5c90648f185c623c254cc16115e92986971877086334f7465b4129863204a2467d0c10586402a337cfd10cde233a4c4c2d12b4512be25695a6894312845304197895e26240cb8a9895bb2b748e284e520892b7627184fd2071233e7e78fd0900708bc7ac449189222b7211ac2350c3e200c467871095ef174c95885528cdf57dc3374adf8bea18c44994ad18bfa0f32552c22f22bd23c655281ae8caf195c4788405106d0a2600682888633008c18c8102957f138c7ca49df88da277a45dd0cb230245bc45d90aa93071d7c3a9899693031a1caca48dd985648320cbc4712c0106360cb818d02051fbe3b288dc8f130b3c3f747318f2e1e24398488381ea220a33ac981015d16562ca86750a06260a55dcaf11746187c5d04ab3a0020b0c85e4aa5843e0e9a18cc31902d253aa41bc65708a5162641b85889547564c35989ed81f203d44f682ac95431a5c584861f18111cce3d3873293d754649e7465b8f5a27aa32bc6570cb52a7e043881489af156426b46b98d7203fa54ccf9308d245aa547cb39167e12ac5244a8d984e592c52f4467a2fa119c8cf4a838776263a32ec65d0cb22592501cc0b140528a601d8a2892a31e9c4a84a2b9456271a528c7a70ee1265e1d88996947745347d98175205d119e2338fb4946b3ef40ba903c94670f3c4e34a2f8de24cb2515c5d30b9618f2514c033006e3cf2513ca6b195612ac65d464f803e021432792968f031e2c3c08730944b1e4c3c686bf0ced12ee2ea84ba9447139c8df4a21a8d244ea327c64f00590e963d383a4943f0984a34490796aa241c5a14a1b8cee128a268c04d09a128665958c850c3e320a4d8cad50c3e2b5a4bfc5fb0ebe148433648bda2ba403c281915890672ebc579861f17611f263d788328dc30ec43e4469f8dc21a7a018c66b0061098e25388bc8477098c11d4027837e009a25bc075096d05f600f817c884f077c2134019803255821dfc783077d00661c0801892db13f44b6479d8cc225fa16bc1cf136107be0f782d6854b1aec152461187661e7229bc7ad0c2111ee01d93e087b711ec1ed412f8a6e04ba1f8c42507e1284e3328661001a005c0ad41d1840e0742503c00d050d193e0b28e4c88a30df4228455d81f615721e7c64f079d28069068c2e8f7b44043de911093cf445c7bc84632221270616782d1200525ae27989c09173279c4b588b893cf46248c58503203927964f28ff309ca43fa2d1c07d0b45270627c89c093cb138427d8ffa93ab27549fc49d385de22fc17949b7803e0bfc4a9499993a607cc188498b94a211bc2358f80931312bc8ce8fb308ce45ea257c999095d260e275898b230d1f9eaae87e692b3256418e95888f4727dc3d1846f1ee1222e49988fb1115255647d8734910703e4081485b803e02e241cc7af0e651e8e4fb910281c71e8c0714821a4e2403c16190c4889f0ff42274595957e262496d86748b1303dc10a44af90b645c44db42698cca1ea413480af12a911564c18106877f07cc3c586ed03950e9640f89bb06bb1d4c0834325865a28545c942a586ba0ab2142c08308a90a0e5098152812f016c92e400d801a) (q (ReplayFast.packedGroup 6 0xbee35082890cca014c4a0859b1c563caa06fc6a102a2199433087a9002e10bc19c832b01be0e541cd875b039e1a6c159c28908a9073e02a82fb05120a1c64f897d04f9037e0a883390656051433286610f52005c17880df0d36073a06fc151028a0bc419c842f00aa19a43d482fb01be2fdc14f8289193e276426f859b05664af40d48745177212440074c9f8b462bd25c5c0230b461e1a540c3fd1711083e0a58089041e2e2a4efc4c111751bc6378829a86f70e1c1bd8a8088cf277c2334c0ba65a302ca0243d5a05e46dc84083d521b1327647d881f0535326e38492ae98e729cc2548cc296c7319c5b186969073207c41c423b8476452a552caa520dd15ce8ae915309e2403a0e0c1c10ae5305617e8c730466277e4ef8c1498e70bf4119846691d309f4474878692231a84488496b92d631cc8ed83af052932662028a1a991b01fc50d4c898bda4d4c31349ef91aa03fa319c63313dd275e1d889d692d74f3449a465b8a5225aa0c5c52903151966006866c8c3703149c5427b8d06186a128c3ad0cb502fe05f825083ef196413d40dd83ee03724b1c1f512c527ee00b800d13f51f8e41187e293531e0c4d4493b83e624ea141c347050524be00b892e93df1ebc4f745678f16159a504c1e7141126b6a1889ac927f07dc49f46e580861b92618cc312bdd20663d3881882ff0ebc0bf46c398e205645208ced151a1b0c1c3810520292696407829082b3056453944078d0e101c4d24c7f8e121c1c1328fc6917727d445d4c73926a54148ed4407880e3122638cbc7156339bc52b437786ee2ac25f8cabd02f605e479c4b918f3e19544c24aed86fa2bb2582c8d5034d2ab61c3801906f62ab251dc3ad0cc605543d6857c81a3034451d4abd9fe243d40bb8f6e87030e041c3838317210e0654d838115792956078950516220aaa2c9c593035106f60de89c19bae0a4246ecc2b138120be0478a548f37195441793488df3023c57942b3a8f202ac9af82b289ab23745c642f985f22eb20dec1bd05220ab60a2880e837b0a7415681bd05220cf464584d489b729fc574837f1609135626a85fd00ce47fa26ac91d0d2e2d1ca3892b1162a5704afa879b09f63082156c905037224d414883ad03d20cf414580f904e2280a14ec29102a2203a0dec1bd02a607a414840f7a876135426d829d04ea03da07cc2af055a03e494d45e18df21782098c01917e204c45b64b71811a2dc251cc091147109ee13d9548971704e4033867885f3295c2568bc6801f0be400749c1a96e21c43438b8b003608a249acc5d138224d2636c067183b018c0164b778f0630725b1cb63059a2dda572cae50af633aa633d1b518ce56825b1cb6316ed319e38387092375261e4c3836e98bf129c4ea4c5d85960b241669014937b26f48be4a958f261e1a225ca950895316e44182aa98b30764256808f25051e6e81690330e0640c20e9c1d30f36481a62ad20d051d113e2028683093910562ea8415089d314e2958cb6839f15f40e794470a453146903849f0d06105a5e8cbd10a0613a48154c4f80a60d4a562d14b229e1c0c8a844afa41a30bc25744e589ca13f48ab40d1958a03425f5cbd1235613c48174bd1a06646bc27591b8927b40f48e384f12379228e010893c8b13228c1a5420997a22c241048bea8a2b1454289858881f703ec01641e383c614e2624c90f0945311e1d782aa934b00b448789a497ef18549b3461f992a187c64b41ffa8be07fa088c11103412fbe3ac876308aa00044044ae18dbe2fba435c86b27712b160bc817b1e7d27163a9875f1389233e46782cf057a3f9a53cc1e302f919d66408ca1095a29922bec67508a915de2bb8ac118f615e463f45778aee32442bd8ac28aef15dc2be8ac4843b08741a54a2792be06e4600437997e62fdc1bc8aa689232b8424848a38dda228a257c49f093a0314aee44a7894e289a182c07f1a150c0e181830506ca23b4081426b8bea09aa253c4af14e2129c53c4847908e2cf2344c689020d243e060890e955f015c251437586ea2aba0c8c87319620642622c4a3018221c20aac78502a9288644184bc86171e0c18548bb944251a445d48a391460d2a60fd5e7296d186e206861a940b13549528a052a65148e60e85228323307cacb41878322061c0814c099812296c2568bfc987b06e4603468983a21a2261cc60b09bd30d645b8227132d30568b984631f352c4e151929e96231aec9e8436582060d941584b0382ea3f0a3c6c5f30be217b48c846758f1a19d2225cb0316162c145888b130aee112a511c3fd25550706ab28a22833f067c0e04a23a30a13a48c84573a396463427691c0833f067c2b984ff182915ce0cf8a232315124624885729867049c2918c2d8f0630b20e0cc890382463c27091c295c315cc2bb857d15c130b63c5879308a9309e07d95fc984b4514117906884770af47b4909321a6438c86f80330475307e168959895c72b8c16882bd21c92b8e8ae82c5218929065718a4109562b6260ec78b0f261e5c22a47d78ca61f5a4f6c9ed055d30669e788b71719305627491808f3f1e7ca224c138002056a48ec91d1821262622e88710b32065a439c98910e5247648e8c26981f4dec2cc432b8fb222dc2174325864a0caa605c5c90ba6175465889ce980b547496c903909da40820bfc66102fd300e24a828697ff) (ReplayFast.packedGroup 6 0x1c6c0f6828309b507b619d895a830301a4014806500c216940c041db8512246c0b785410276019403081e70b4a179421f81ed03b507be47f8a2105dd07b6032806902a205bc2a3827f2bbe051c39081ed0f66043c30e806900c2003447f8819136a3cd458b88910ede165443c84912b6a0f520edc06500c2169430e81818512246c0b7814702a201a40c095af0a8e051c0a8872109b506063d3828903ce15ac19d86d705de0604510416f83b60034034813b02a201940f380d70512098c48b85e502de49e446b8b990a7610fc55d8641028e577c3b68c0482df076c13180d7050e0a2448d80db02de07bc034800d157619049f293930e920a142338b9484c7076c0a8861f04c609fc93c87b911ae4cb43ae81d084c70034034806100ca05440a3864103b6036c14480d71236187c0f985a5091e19bc29d93212bb222449f293930e9228641428c1504c519be9c9876f2b7a1c64b06461f83b605bc46b81510ede49e2293c61f165d05be14480d70276054403281e7050e099c10585e50a4e0c44469816f11d1149e006852900d20544032806101ae0a1c133820b0b4a076c29d8a7d0a4e079c144813b0bca10fc0a3866f0ed24e4a337c7cd0b2a0b7c2d582f305de0cec5104527965e2e0c30f88a883b701a40a8813b0a96076c06b940703e601842f2866f045222dc2ea8617141e149a337d40703e601a40f392430ef6220c504890883b701a445180db03b6035c144891b02a201a44c481470276019403081e70b4a1afc37581e7001a01a432080650e1a577c3378a0f184e3304482470d80d22cca35fc28903ce036c032806100d2035c2d2891b0a96051c0a895df0d7e1bae3b592a68d7f003432081e7165e187c38685d50b9a1bac48280af03da4a9c3b78c5b090e309c35f470d93a627b47f68c0083b7054403489890a5200344b486c11946319456381db18621c3c38693470dbe2c7a4b4c28700ca018403480d704ce082c2d28a850512246c2a5814702a2003451d85d50dd653dcae486bd05de15ac4b44a8595f2306251dc0d700d2079c0068a3a94fb0194030806901ae0a1c133820b0b4a0a2448d814702a2079c006941523e6173451dc9d30ad627b44b44a0f83ce1794507477b8ef6490a131ca85165a2cd45918c7704c62caa12acd5f04aa176c4f648a998c630dc5619517192d03860708b08907b1b6415a82f305de0dcc26c87cd107a318c64a88a9190d03865918a85165e03845984a0daa760bca502cb9f18ca0e1456344db926a301a225c44b161d0dee26d837b15da29f2501c5ff10d127be4678c0693bf49e43b788d6930f007c4c3480990120aba4edd5852acd207609b81f501da253440e84c893b3020c22b47218bf60a2439087170ed61d4c290801f021e327414345698ad21162344c7650eb6256c13b868893a3043c55d4989987605cc2a5432986520c7c5bc42a9801a375c1548b7a93030a246eb8bae876f17241db416584ce082c0b246b78bc203444398a8a861309dc18443cb867a4b2490787830d6e28341e5497dab362ada4b4c64105be25a455990b50e322aea4b4c641154204c487b48e9952a483a41ec64114322c6c0504809aac6073a3ccc0d712351e063b781968e8331440428c188caf195c59940a1a20a44c489180a120011cc6116907a81430394050456b87420a1c1dc8267041515863ad856a850b1584142472b97020df4548416582ca0d2a1afc38515550d6e990827d171a56320b4c5ef248d05961d0835f02ca05a41ad89db17f11c66556813082df0ec43ea888302dd1bfe39b86ff01cf570c0738b9e8dff301c371cb432c35160e2c190628d870f04143416f810205ba32bd3471945193e2fe8d548b132eb437f8bc68b0708b484543b982d20ee2094c3b10251098e0ed826281ff073407f890e8a7b023452e40ada77602b20cac0ab032a19e21dec46d08d627421d9ca05183d0e567db82d51e7d0bee00b802d13de02920e7cc471079037e06f81cf0c6e0a441a480de839f037c00b81cf0bf61ca439187190ea6238421782890a42304a0e7c0df0a921cc41de878106820d241a38145085e0cac0a5813900c6019c14882870f5e14f41d581cf12fa09f437187bb1406481c4b4864e81bf0bec06f875f0ea60e546d28b12872b0bec2fd87530ebe037c00b829105120a2c0318151068610bc36d85db07ce1b2c4c042fb81be0bec0338145076617d494f926909761094aad860b05120a4414584df07920cf4128853724520e521d9c0df02a20514645806700c60bec00b842f05120a4414583c107920cf40de88b708ba198c335858325ba100c51d8c330afa165c2428b9104e61b0c2f081b907662c522c1c66b085e005c4c08583015e20249b887708b0722dc30a800104a21d1c5f183958b06327c47442fb81be083e1a1829081bf1a6c35086a30512037c2fd8669170a05441e640df8d36037c00b8289041e0f044cd834a841f1a8414480df0cd2199433087a9002e0bec2be8f2b084601540a293270296019c107817d072a0d2c14385890dda265c5c58087053e137c3a2898916e612445528b3a872b19a400b87a90cc2199406f86a105f63cac2118145041e052c02a806702fa04e499382890afa0a0419e89ad072a1dc418585370e821d142c1865714ea06e40cb89de872b1d6426f8bef0b322e2435a872b0f31))) (q (ReplayFast.packedGroup 6 0xb446a8be083c304dc08b811303be07d40e1801b00fa109c40e41c384b6096424a850a831b299c0468ac88317552490341898e161e7a0c0c029041d04c66d68aaf045504a66418a63095631e200ac015003a01aa080ca6105e103fe02780c881b3071c07f40d784f609a2069c55f063e3e7205dcae316dd02e605c8f41146902e68078f8902ee456204fc381013e2dd205bcc5b13da05843a5825506dd027e1af8bfa8137318c1c28ac280d32f445f5401980321c64395813080cb181410d40618a3a185435a86f480530a2401481e700c2027c032811901750196014806100d202dc0324069820201a401480610136027c06b800d0302237a05bc06100520624069891a80cb007c06c40618052035c006806903020e64030812900ca02dc1b594f8816f00a40f381cd016e028617f815280cb00a400680d700d206041cc80650c82079c0a281392c4e0d044a981e10206184475a80b913b650d40e1823f014104a6014800d01ae01a40c083990f31038e25d937681af036c03280610052079c09481330226038c29c818501ae0daa094c06500c200a40f3817d073e079c014810100d204a41f79423185217342e891e90732035c48d87d5105227b437f412980c2079c014806502fa0404094818b0eda244a0c5c20b04ce31d4143412981ae01840f3802900ca05f40808069001a062c63a8153024a1cdc14382df04ce082c09489dc8317019403080290276246c0c683990aca165448c410183ce00a409c806901ae040c45183988177044c05d40f7843a0a1a071c19d10b6061a05dc90b0dca1f1442d40a1854a1ae2014c28903ce003405080e301760194034864101ee0e2436b80e30176079c03280610052099c10580f7028a27741b583890102028400680690c82259c67a898081ef038c05080290176099c105800d00d219042ba833b03ce25d4573941106ba03da071c0a103ce00340328069265e19040718133050e043c06b895d05520e22071c0a101c600a40f38153024e003403481cd0c822b9c143810f0aea25d4a08828501ef0d5c64940e381420034034951f050d038650884c103f20f62050c06500d2577c01480e1049a0ac401480a10266062c05d81e700c201940708267041627742ab920d06f201a425b836b01020ee42f28101049a09fc15a800d01c60a9c07b899303da0ba4170933b0f06485caed83a3117507b603480291b7a324c59995cb1189038e18486d905fa038c243855d0ed22312050c18b049a09fc0f380610176019401480e104ce082c4ee802300d200340a9890d024e1d0415886d901421b04a3e82c70a4e2cbc64a8c97186e323c88290010e5e1a7a050c6d9056a0bbc0f6883d09b2149c22e80a0849b079c030818b0176019401480e104ce082c4ee80690712054c0e2812504fe0934573928d0e6e2ccc551825304c60afc342424d8052079c0a98125024e008c05d800d05be04a4a3e8dbd05c904a60a98125024e0714011812913da0aac26c86bb049a0b942d7836e8317062c6eb828685631b5c39b41ed810e0bba0c5c0e100d200a40f381ed02a6062c0e68127024a0fbca1185cd13da0a1c93386fe83db01940f380d70711062e03480e10052079c0a98121024e0494a0282b115ce1cdca3e8287021e0b940c58b2f03da30020c5c2e506221db40c54311a1122cca172c2c719250ac601481e702a60494a028127024207340068069050e499c60395db05622a7ca3e8aa3254e1db44038afa85632cbc5ed82b0858f279420e42b1965e2f742938b5d186d05961888a2f2675038e6308c850aee038a094c2c71542149cb0d89bf0ac50386006806901c20d1c19c8343027204a4308806500c2099c105816707722a14184802901760de40b28bcd17060ac41728dbd2bb6195c8ad430997322b0c64a8527192e30dc6318c9118ae321ca5d87a5114e0ea436f873f0ce25002158c02900c20194034814501c204e4094861104ce082c19c83b9150a02ec0b381652bbe0d5a0b2c13900d2079c507843f0baa1ad4a88412981c20d0c14340e186ea038401480bb02721844133820b07720d041a483a103ce316c573814500d230f4391812915ee17ec3a98c9c8253020432e825a81c304e41ba861104ce082c1dc806500c2059c05d831b00d200a40f3800d04fe05941a58b8301c20dfc158875f0bf61d4c1848b93135604a2158c139028a01a40f3800d12be0fbc2e68a0f056215cc0dc8aa115b90dfe5cc81f918010dd606d837506920a1a1bac139028a01a4032802903ce0dd40e3828707921b0c451833d24ce0ee42648c5b173e27d4aed95df06fe17ec3a986db0bb61b2a1bfc1b9144e2a9c1bf8bf286f301a4a7b85c900d252d4a7b94030ba617545078c3286eb079c09c881a8677049c507865e84a707141d0877f0daa28c40fa881f04a6277218fc7df157d0a1632087150bee1c7cab3875684c74aa413142838002105a131c37912fa0e0c1ba41ef894a076e041856911d906062ec85d10c7905be1168fd0805305bc014854711b100a606b828902de01a400680290302043c0ed871b0aea16c44ad41ed863e30da0edc16f0302079c144813b0f66150403485470052179421f81db00ca01842d2814702a2577c3908c0511fe169c51081ef1fda30820c0c1e7051205bc09d80690a8e00a403280610b4a051c0a881810e4a) (q (ReplayFast.packedGroup 6 0x142a03ed35f03be0ebc0b08113026e044403c807d0a9d04de01480170481044608c8113013a05840148017033a043c09e813702fe066c0ce81170232044c0b083af03be1254088417f80520a3209ec117022602740b083af03be00a400b81730faa016c24a890f12ae4cbc94693d0826f1ebc09b836d23ca1f8209bc345251902760b083af0052005c04e81490226046408b894d092a243c58e87a726be05fc0f3805702e6202207fc49d03ee127a04ec02902c20ebc00b809d027a0e5c087817f052102761cb81cd013a05841d781df005206940d0803d0329027609b8029002e077c04e829317b205841cb8952814f2a8c1b8409d80520274063811f005203fc04e80c7014e0a3207fc09d0f5e029c0638a06813b04dc0b081df0b2e068c051809d03c215241d7802903ae341407f41e18052077c09b81610b2e06941c78290826f165c2a48541022e05841d7894d022612540148017121e116c08c813703be4a642a8849900ae05cc52a95050bb6078222dc199033a57e403f8243135e116c33f85cb10d1118e11989fc814f0d2405341c9838a07244ae42a7852a0a9a22ac03304c250ca1c0c6530701107649a869686c708a42ea836287b72efc14543d58d4e526a1dcd28d143a2a0a1d4c2f300522f0a1d1c1cd007a19e21cccc45296d0e2623a8c2886ff253c8ff4357985a147a17dc09509420cbc240412d837e4caa085c5b72bb502a6148828b24ce2e92026c33925610096012803b006643346ca8f6c804b01347b6803d21ba0094874812d20b208bc01485ed015232a486a8d95219a15fc22f945105f5013601290e9025a416411786050bda38d4026862511621fec1fb826104ca425486380a90caa272497890bf06ae0dac7f7404d8d1602a485f804d02164354329837f219a0e062fe84750cd90dfe0969059004a43a4302822f0bda4374363846d27f6210c42282610ffa1efc84a929504860c84620410b804a43a486e80a9217e01341658fef025a416411791db1c6a118c08590cd06fe4fea085c02521d202a485f804d05963fbc0969059045e476c71a85fd02160fdc1bfc261212a19544e492f106d5042e86e812d20b21fc48fe89771b9e4342026c0a9217e04b482c802521d2181411785ed21ba48c46e987f90e12212c87286c713fe4332012c10b004a04b482c804d045a051485f404d804a00a402694bd10861ff401f812d20b20d7c868949504ce1a84145435f805210940da404da1ba11ac22f846d21ce43541ed8f6c804b437409690591fde0d7c0149411219a17cc27d84d321ca10b40a88025217e0bbc868822d05963444303804d14b61fc4a3d84a929110d7e0858fef006e04b482c85f307ca21343fd8357015242fa1abc22d1a210bee01e8e35217e476c472951306ae3fba0bec05329b904b60be90e90fb200a430786a103ca0a440fd812c8287050c1bf40fb80a607cc01e80db028a04e40a5892505f603ec081417d8bda0e24137909504ea099c71a80a9217e08cc1cc838123b60b2c7f783a31eda0d7c13081c30fe21fcc8fd87bf048e16fc313870902f90e06029838904de425405490bf04660e6403585ed04ea099c71a8e371c660e0417682ef07463db41af826103861fc43fc87f323f6212c3df82470b7e192c324862519121e8437e87090c864394363842921990e8e06d951306d50e061c4826f212a42fc11983990c3a09d471a8ae904be09848638f6d01b6544c48d90e50e6e0e021ccd0bf007a00fc7b68fef05de09846e0438983e60a1c99694050b92174c19e89ce87071ba439943818e121a5a1bfc029179d0de6014828a86bf01c4037835f21a90dd60f9828b04ee24ca035c02900d50d7e39d909482fb051c872410ba8224332054c17d005202a41af90e90d4254c2054c02902fa05140a890e50152042c1e082910b6e2e7a085cf6d1fde431c17881b902ea2a2c0d4810b284a4332085c4fb0f12488408540a9a46e38d401e84370152064c866845d037251a21afc1451fde0544872814b027205f40148e3506be416411783751eda10dc0c990cd037215b21bace3504ca0984863909506ea1b0a1afd23700a634e40359095007a175a0bec02901be010471a8139029605f4241867882fb052c0a28063027200a406f841f21a210ac87480411c6a3db41af8291050e05f41328261218e42541bac96116fd05f614382671fde00dc2f6860302fa0dd482c822f09a10dd64ce828682fb3db47f790c705e206e40be8bd286bf3db47f783430782431c0dc8a7902ea0994545435da79e31c2041c0831235064e01e9513246e064c1f043579d3601d41b541418332050409a8a4885071154141433b820e11049c081aa863f044c3e043178ec21d5436b82a30c750c463c3828a86130c5c4c942038be20b34a2f82028607163c3a287ad073a1dc217ec3c702050b964178ba681a7034c68042a593ea0a92163d0630466160a15fc26121390ac6952819e85532b9465e42a7860627b2152c1a901720952142cffd208240fc39b945284f71ea42fb87530cc21a644968b9c84c70f341f5425980520a4212aca9b0f564b4c54942538ca62daa126c9672ab508ae01a864726a1087626f848684370a1c3618c74841f1e9c43c866312a907fe2f881fe8403278480141ed85ba205a0e1c0330401048e0fa81230385079e08b811303ea) (ReplayFast.packedGroup 6 0xa24978826f1a7222041438081060e0bf2066c0e91f6502f623280cc8057113c2e483ef04321a0c90380c1093a185405e81d30ba6172401593bf043a19b2015c18b0d06481c24e860d03a617642e985c90d4600ac5c288388453124416342198d06127420780bd240e03040e3861503a64834145859b0cd21f743ad89b6840317b42f9917c83171a0c24e840d0c2a103c05e844f03a648340c5820129ba05440a2828707820a2c08584df054908061008683240e07340df81c7093a103405e844f03a60f8401f854b02a5080634180bd241a0a2c341849d240e06fc30a81d30f6a137c2da418b8d06174c121818a821310cc49e404d807a036c654400784ba408c0269033000e0422026c04d00aa409412e8200809b001c026902504520802026c007001a0a4c0268353204501363458219208a27a40268fd685270c441499022862311746144293801a0f74100902505263d14153c03d03690806811803b043241142f6800d0d16180c1539481125622c43fd83f7000e1174523820101223d12153c68b04324114811860307e617b4119822f20063f5c0298941054e52f442287bf0c421bdc003815102724104292810a854f0864822822f1fae014c811800700d600f47a2829388da40ca100c007124d04260148311043241141498f45021240a423c82a704660a4446b820104ca2e7a149c45d297a210c90091fd007a11f48148293036a4092188c0290cea4c1418882491e890c4633a8301a60a02aa026c05f0c32001c035803d1e8a40cc10c804d208908a6020806a809b0c4c02f8d97062208cc1148227200625040268301000e2dbc4ad81b8862709840178fde862317b40e187f910961b1c81183110bfa07cc057865307021a8c61a410988620c447eb8431043241141178007062601ac02a88f302124092189cf4504324114117800715e2099480a843100820842188d029000e014c257806b1212004c01e90251a723d142458fdf04c22e5a153c25d20461174a5e88450f7e210c3fe947b27f60ad410c904508fa3d1413082651fbe40540428243252e34e413383591fae009430283d7056e085c37b900304020bd41a54293891625dc7988fd71fbe48dc69c425dac12001e0039023083e40942149041206600a410c904504ba400c39b82330e1202a452682a7050e4f3c5a2848b095240a45a08b5708e6595a12ec007204640cc20f8429005208648228d9704ba02a4148822f078e0a4c7eb425d86360974140820106220d147eb4311862222c43fd88ab23fa001c811841f204a40cc10c90450bda08bc4bb8e092052122412184771fbe3d1412f81c284bb0c4445587fd000e408c20f9025043241141438267062609747eb43138272052c031800720460a1c2149041008200a400b8d97128209d413783ab06250c4610c9045000e408c20f8429208240cc0208029002e365c1888233045e400c7eb80531282052c09c829307560d14143827504de0c4e0818fdf11aa250c7a2826106b50a4e145829105264f3c189435b80a610a420f894127724c9c508434585020cf4a024313a4ce0d0c5464311843241140039023083e40948198429005217b416bd4810d1602a2003c029043241142f683dd01be400c11982d7084640cc812800729021a2c14e828b05220f149e792d3120d001e16b8423204a40cc0148219208a17b445588af23fa212c36380071e8a40a401e8ca885af086482283dd0052037c801823320821cdc3848aff149a0b5c45788b110961feca5e847b281a1174048865b126a540c7a242d7843241141ee802901be400c119873720821c24314868b05220a9e9338b5685270ad4145829104ea09dc1e083c9054e06e2146c05311860b4c0f4810311aa250a120c3db050d086610c80290bea1a844f5828a8433504481185f3007640cca1a9025043240a422f848b07c6210c8fe920112ee3cc47eb8e5b1fbd0866a08902320660904236821900f63d12120d411204650d4812803b0be60f8c42687fb10861ff40148d970b66194c7a282411fae093c801822d292a48cc13382431fbd093e350802901be54c2120c6a10bea183c1ba92688433117468541f7807a08620f3c2b7004907862fa8c4d187218e206bc00d002e035a098c1d10261075e1d083ad12b50696921893f1875068e9908b8d17ea0d6a0d0d2e50625066e0cd938882ff365406f415d827a14d44fb8785062104f614882870cfa09f2088c0350a19032605684d8814f077c014801727b631b204ec1df0052005c0d281a900ee057401e8c1c80fb077c01483af02c2027403e80a70222142c0a981d706921c7412c80170c6e1f2433d867d246e0322088c09d02fe029c03e81cd0222077c5eb8161005204e43ec8cf512ce04f41b8827d023e0b5a09ec09d00fa044409c8cf5027a0e3c4b380a70052005c148824f0c6504f609c8029002e1a4409e93d082ff044403e8393068e0bca088c0a700fa02740b083af03be00a400b872702a604449eb803d17b253f4b0c874f07c10446053807d03be0274393815317ae07345518b1c814f02740ef807d17ae04440a98737251a0734053817f0ed61a420bfc029002e04f601e8bd929f9029e0b09619014d04de5d68a5709522eca088c1df00fa00a404e8bd7068e05841cb8b1d11c206940d082af0b2e51e203ec113022e01f41a481351806))))) (q (q (q (ReplayFast.packedGroup 6 0x20e14480828aef0a242d443a385120e8a19dc28906750a0e144828284f70a2413d431785120c5a1abc28906ad0ee614483b881f70a2407d40b7851202da2b6c2890d1115ae14489a08ad30a2454045658512266a28ac2890a29157e1448b128abb0a244e245578512288a0c3c289030d15561448c328aa30a242be4439851210e22a7c28914e90dd614483748a9b0a2433c439385120e4a0d7c289035d150e14489a686e30a241b845398512220a29ac28912e9149e14488368a4b0a24541452185122b7a28fc28912fd09a614482688a3b0a244ad43a585120e92286c28913b9142e144876689d70a2448d44df851226e226dc289131d135e144896489a70a244cf44d1851224b202dc28900b51326144893a81170a240454031851200c2000c289000112f614485a289770a242cd44b78512148210ac289042912c614484de89530a2425e443f851210fa1ffc28907fd0ff614483fc87cf0a241f343e185120f821e7c289079d1296144882886d70a241b542a385120a8a14ac289052906b614481ac821b0a2408640ed851203b2083c289020d040e1448102893309dcb034477851225e21d7c28913190e5e7158396875b0154a6e434185c2205a036c50100d9075601480170daa1b44171837882e70d0437481d50e661b5483c86b30052005c37081731462150499083af08ee043c14341d5851200a400b86e102e61ba4307849903aa0eb224cc477021e0962248c05d091f00fc40b447785121ba401480170ed6256c370882306820e0a239c1190d2111aeada800d1b65103614485a913b90fde14481df11f90d5609284dc83270a240c94321808231f2146d5232119063e241818e849f4f3c12180fe81ab0a2450b406d89fe001a02ec0d500ba1174614900500da0134239406d80ba1174614806d2009035606a804100ba11745e540d580ba40141f8803b1fe20354146900a81ab401402e806d9e7611b4805405d8512093c80985ed00ba3cec019806d06420d541fb900507e20f8c9fd947b1fe2210c1308935056e1ff47ed85fb0ea63f8c359875f12c600c406a43f786aa0c84014806d0852107c805866901510d56190802900da017479d824f202608cc1178ff11f9a0fc4233842908fe11d4803900b2c8606a480484af09160d5456c432180da017479d8033049e404c2f68321045e3f34029806b0026010469c90051fb60f8c130884d0fa21154065866913a20a42190c02900da017479d8bc50b262cca06ac6011f9a00049579007064233c2036c24f202603547f8823300ba01b40d48f3b00522f9a036c06d1fe2035606a833790820fc206ac05d1e76093c8098b2b01d22e54117828704c23f341378fda80db01b4a2e900480db093c809823328f61da462e405d8512093c809803d009a40248058337090a035438987dd031e07340368fdb0c9a0cfc7f8805d086e246c802840d0912161a19fc28907ed01768048fdb0c9a07348058233067e107c2119005201e00ec2c38c9b0912180402e433fa0164024803849f09162ce219bc04d2012036c01e824f202617b419b8483200a00ec1f1884324020cfc2058fdb1e62122c0da90068817036cb168079030624ba19fc24f066e120c80985ed200a00ec1f188450f7e21343fd884324021ff4026803d07e23fc4119940d056a317415b85fb1fc61acc19f84cb278a258c7e682670c02538c1eb433fa012007c7ed94631e62153419f848b24825314803840b08121f944c3433781b61f74055807726fd0a36127901308d6117c80890090ca61da4a278007201a1c1435384ed18ba49f2127d00b0512504435085f5003e0cdc79d8029009a00f4127951905160a4460d8ff124f2241c1168fcd0c1e0a3219bd4110d4217d4014824f2a320a2c1488ff1279e49e44838c71045a09840fc8fcd1fb60cdc5464473a012117c80544678052107c06f4361805209220e4cf3b05963dba04bc28904de0d8414383c3078a072404b42e5947e0b9412a445b8af615521eac7f711660f52227c5eb0d8d11062fd8911047211021b4c3691f951116487849e886b144426b8023096110ce219817902ee3e32219cb0322bd042608484330a0613ac8df4431917225b432d8501238d103e45e84fd09ee4582206c029025216dc6d943f7924a1f720cac1510296485a0b4c1692885035638980d503290fc601480de87df1624006813687970a2437240bd8a0202f20e4c1c70391050e144814282830a240a0436583d20f2a18fc79106c90486090831e80af015c46143b187ba28a20c7c02929f9060e32a92f0817f1a0405f40a5808602940c78289030506be2fb81ae875f0ec439e43ad8bea1f8a1d0c79713510e5e0f98c3483230ad40c843938bfe270a1b2c6bb06c90dd63d48b8486e317dc50a435b8bf6260a19ac01f03be2c12189c04723d90c464b882550df22912183c459191a114a180c6a116250bf6014937a841f19ac21a82a3041d0a96b16960a85272fc455e8f7b02ea3ffa12ec65528622f7a10ec2730f3503362fa821d04ba1a8448294712492271c5a38d552aae177c32887a7132a0a2408386e707e200a495888f105220a2c2a18c7504fa129c05581bf254e11143b783912a661244066833484bb1a84515421d8d4208661448a3281d303a4640927903a70544933418b80520c02074c39b17fa2e540fc8b2a8103) (ReplayFast.packedGroup 6 0xe435894190c5a0f740678143105a16842cf85f304ca52f4115884300123c9201ac0390ed220b40a1803507ba167406788990a0205dc2c0889d29cd050e0a1816b119106663b4803882d700e40b594150b9d05ae01c816b03171da444c416b919613dca0888a70b3e05ac443852e82d700e48fe8859112618b20a1c82d0072050ca0988c8828718b401c88c925f65044453885910a6217c0b541418b72113444340eb8d5603ac26640bd817a4be2060c5a10b3e14bc443888d23fa21240db40798332050a038c5a10b3e100201cc7750072062c03888c90bde20b414c882b00f211e40a040798bde0a644158653006a226c4068305114e03042e784f900f1030601a889b101a17bc14c882b0ca60c1445383031196030427f88990ab208f421a845317524a044824305938e18bc3d48a130d320ff2181c035113620342f7829910561414060842d114d030601a80c10c5a10d40a0c141113101c60c5842900e105ae22e84751a1220aa038c0390eea167c41685cf00e2117423a847f1056226468484f52cca2182038c5cf007220b43ba816b105601c418183050dee1c0c45386a1168d0c162d0859d0b3e14b444388892402230422185bb0b861b12181c4fd29ae232a0b5c5cf007220b42fe818b0eea16742cf86530702003435087a9002e229c4dd870306060c140b584530806338a182cbc9197a024453d43038bfa0e04136c6a104c506c61fe8557256e144c2ad8106831706c4464818b04da1dd42f7829884db00e4416422f8b42167c42e920110a2210c0dbcd9f07f5062e0c5882a80f3167c03c41b1831600e43ba85fd105a20ac0d89425113106c62ce84691a12218444e88691196140cb2f418b80721dd4416818b071223220c5c6530316229c0a0889908f21d8c3b788b5036213b40db880d120a15641fe867b08a506c623c8035018218b40d887f7112d06de28284ed119608f440641b18b3e21ec4468eaf101a10d494385ce8317194c0a0889908f21a844e341418b3a239c238924c8223170445640cf905a226423888c88183510c05ec80510b1020e0bd8471022101e63679442807300a403c803901121dd42ce8083017a000c055938908ba23e444c882b09fe21fa05ec0890006596c464400380061df42ce81b1036e1de49828c3f19d24a0c53b408380f2524423e80ab06060a4203ccd9511921a84453803911f200343ba803b00f2020c41592d710c648043fd884311421f6c45a886711c6050444c80bd1195020e006949108fa4e740554079919200e447c800d0eea01e452b825f116a238c44c84ff14e501e646486a1114e1a8c01c88f90d16022400181b1036e033c3e9880b00f20a1c060825f116a0f044338233010503063be81b715fa2d94117826c810700ec3ba88a70bd21df418d82cd0e0a0c14a2486050c5a221446d805f136a2f9203cc6a1114e022400181b70ef20a0403c93370182097c1198afc80f31684637804d241900e60448775000606dc3bc8029278a01e4022808300721a2c46486a109960a042f788a7110a181401d822f060a292c0608b2680731dd404480290106062c03c865525e2013401c418b80061df42d081b1036e1de45389283199d020e9e280290112000c3be85a10b3a06c40db8779063e062c23e920d010629bc9418ccc863f1ed4345802900f2011446486a1099617bc45388850c0a00ec1178305032a219a041d62d0ea200a498b858b271101fe03f8082862b1e2c18f831485ff019c03182ff11bd0dde02e84e50ae50c66207805c860b1c1431187da812b025423140c183ba2e3a053c25d102a3fb45ed95f28143254c0af80a6809f077c0148017039a013c06080a085f70ed454b838506ed0b0e08387450a4d016e02d84da81ab038c34e80e30f52035204cc099021240dc003428d84c2233212ec25d000e0b0c012425d858a2482074cfd904c23ce204cc109127a001c2749034812b00a40a880e9084604a404c825d108647f404a9065221a38244bb848905f6444a12ec593297902560a8812901d2108c04a828b050e054409480990b12164c0a3813b029a2efc12e876b045a23d41468fd48253168c82f40998b2605442c4859b006a17ac1f1884d0ff61f440948287051604ec0a68bbf04ba08cc0a381510b12166c2c98369045e026217dc945060a13aa04cd04900de098404c8f21020a2e9a094c0e9084602569e7859302a214a40a385490a8a14fc04a8cb3094e0a0425082fb06d2141418c8a6a81d305441ee8593002a48dc0a3814d0b4a0da428880e90252169c3c78c808253417c9e7846b025214ec9a585ab0d3608bc3b485431fa231ea074c0e9050d14460a885a520be48dc2c99065297a210c8fe8511221a38244bb84891a16444a288c151028e0da41ee85930b4e14445b08c7a8b4f051c0a885890b36164ca5a94650b4e174c01582c708b214040bb8b7d159916962c985a48b4f52d4a3285d300562edc24b84ea8b4b03a44d995c68b27054422e874908c616242cd859308da168a2cdc59b11dd118e4fe84630e61168e11682332105166e11682331ead164e82f846d11dd16263ee807500ee13aa2c1ca3d159612ac56a43019e6e08bc7a1428985120c02107c289041d110614484408aff0a2448f436385120d8a06bc28901ad078614481e08afb0a24492457b851221f21bfc28906fd)) (q (ReplayFast.packedGroup 6 0x734567822f041a08bc37b8a8713622b540ee81cd159e1b7438888d1107e08d455c8ad3270e2b0211ac1dd0d1e08d2106c52b159907761068ab903ba08ba106c20d045d07365608ad31ce2073211ac029147900d644786610cca175401a8950845f2b5caaf8ad283bb2a1c1968dd71551073655c81cd15ae08bc0ee41cd839a2ae2117d32715a5073656981cd041b0cbc54341cd805228f40e68acb025e2b020eecad5047e0fcc0148a3d024e0774565849b158107763d28492839b077405981cd041a495428d87770fa62b5c432935d047d073624480cb0b0606ee56993271581069e0dd8530821332cc6298cbc81c3419c8984075807e036c74d951300ea0daa05ecdd703d202f40a981cd0456421c95885d50a6a184c30b87d90502081c4f68a3101c204220cec1f91421042651883b7102a1a5c1428ae1254e142c0848bed18462c3c1938234817b02f41178053028e05140998029002e13740ce40bd80a600fc0358147028a04cc0f48029002e08bc08c80bd09ba0bfc46a8c0b00ea0e3c0d3422f828a04cc029822f04720594111423980a600fc0a3814503d200a400b823904ea143211cc03f0046375c08e422f9bae123a0cec19d07b508ae0f481251cad08a6381803705aa231c6e987f70b8222cca52422589d2378a109c4390a95075698e854a82bf17bcaf6415b83a24972090c1df25e21f5455140a38ea61d7c0d68107097617ecaab876b003e1da40bb93050052077c0e2886f06f209dc343815f02b60a6c13982792922120c0518bd90d621acc1e5812103aa079406f93ff119e2a848be90db236e46b4109919e83ab00a40ae415f8ea61d7c0d6810709760de4343876b0052077c43787690bf6555c00f81a923c6477405e815f00c6280a0d9c5e1142208ec41a415f83be069c0af867e835b06cc0d681c5805227020d9c6ad0bf605dc36d41ad8d5a1e4c3b5801f0bf619841ba8b7714261dac00f827b0cc219a400685fb0ea61da40bb9305076e062c0d983cd038a042c0d641c5803e30fc43783b3037e286a0d6c00d060e2e1c62181ac836704642c481a8835b0f343ff41778daa1d4c3b5801f02ee198440f84ba82ef00a40bb418b9b2a535c0d441778ea6075426b8b5482d7003400b823882b7099c10582e282831d4c3af827b0abd04d609a84268007000c902413d800606ca091c04123e103ae0ef8577024503061cf82f2817b045c1fb40a7864a029c0b9832915de0c7457540a795d22db4192832302e62da2052c5171b6501ee09283f680db44bc16290ba80b3196c45c843100da40f2021c9370a4900e634d876f0eb61994329800d002e1474159881f008600e403d93cf094658fc36181c71752029490d4039801a005c32986650eb61dbc2b2851d00724c7402c804305661dac34586a100f64f3c251821b044a0a1c36181c7175202ac1cd921b07fa4aac50986010e92025458a8fed13aa158c1de83b1125502563a48094814b005c2a5802680f7199400680170ca61d6c159876f08ae307c011854280b3010c33286a10799010e332800d002e194c28e881f0eb60acc2b2876b0ede22dc000856917ee307c24b86a1008630ac46e84590fae04f410d86c300264bb446b839b262a31f4211857b033e029c114844a80871dbc3ad8665001a005c329851d103e0acc2b285690ade000402a946500ce059a01cc81f05660a545fb84d9117e15bc18340358ea61102002c5f707ce056a001c0050b9e000c316842300aa537401a40098ca632a423e8658800b00140b584fb0011001646580bd000a232c021813f0071010e01a8029002e03cc021800300ea00b402c862c807300d40148039038a01dc052403980721ac425292aa800b00ec002880c8013167ca69847a800b167c270852f0b3a167c443888d10ea212411584c48007000c45380050012167c42c8855111a232c0a288670e1214ca002c0050b9d002600285cf02d616842cf84fb0a5e050406040038006117400280eb006a16842ce859f090a11f446485cf113220ac27980090b7616e421d91f907f100262d0859d0b3e21b411783fb001210f2001c035011200e4350802904a6000a038c7530359000e00180aa800b00e42fd807123fa210c01a803d02ee062c002880d01d623241f9859f297a01ec6478c930a26543a03dc0390d6200d43b4876b1132007c23285011056232c03d8d0b01e619dc624417780e247f4421823c80e300e4038885902ed08f622e80eb297a23220c5c0eb119210b4453885923fa210c0c5845d2979062e01c94bd031600a401a846503ee20aa0dbc72503331d7c3a98288800b00140b5c8c901d7365401a40bd806a00e456d88c8800b16842ce859f017a138407584c7098a00140b540eb8b42167c43b887b10a221241fc83fb0b72367a05ec5cf017a139c27781b701d621dc4288198836f232c01a803911ee2264170942c817b02f442191fd10ea473c0db40bd8b3a167c05e84c7098a0014115c5bd07c902f643b8851017a06de2e7819990b201c401c88a72596051c6b140bd8b9e02f443b885100e200e40bbc8852596229a0b5c00b0b7a33dc1fd41438bf61d7c331800102b5033e5ff8bac806b066401c80350ed622d201ac0351132050c1ee80cf105a16740bd8581113a21241ef403580721dac45a8899105a05ec0a184e7101a13cc2e780351196) (q (ReplayFast.packedGroup 6 0x4f48888127086e063c20f909b2216097c25990f308c21dbc8934127826e04f4888868b00e6440488b85c51ef2279c130909b012e049c830413d80e64404480823904ad04de039910100821714b28866900e64404014911714a6279c64581370089049e6e784b5221501ce039808987ba00a488b845d0f7a11b40fb8f7880e700a40549129222e1714a5e8843240202247bc803d0012079c88882412136049c345868d113e445c05494bd10864804798848b22161234894864d28c601cc42287bf0ffa47ec01485c5119a092c12f873f21e6068483095cf07ae1814a3d813d042d068602a84990c3222dc14881a1078a24fa093c5c501123de401e80092222445c05494bd10864804120909b1e62122c88580552252079c014801713d2418430c92e503fa30bc45b812704f20d5433180aa848302242058f78811302a4a5e884d0ff61f4489485eb07ba171404484552136025c83095cf13d2070ca3d868b04ae35543b5876f2c360d6415240a981525044880423d802a0fd2054d1170b8a1a84a8c910b0be600ec0148291015208ec145926720c24f3c63884a703f2117454683e3108647f44bb911108fa0e6c12b41e7a22212249068f3103cd081623e9248826f04dc5d582f883cf4f1484d41a38702579424e416185562c44157415b87d61724a32414385f62252091c7530ebe0f9c0a14121859a079a074c6970e060afc4b940cb8ed21dbc0de408389b20bc202dc2b7143d00c62a092a4805f00bc0748031005e3f2c2fa93a50d4254647f98d5524923fd47ec8ff713c63fe2018c02f1f96117407485f50052504435095191fe60a2c1488ff50be600ec1338ff9279e0f8c42191fd0ffa25dca4a8ff7009a11e446b8c7518e229040fc829307362a32017c23b005e00c422e80ca80633fe404b8fd900623ce4130802f0476020c014805b0642108c7f98ffd02c2068a041cb95185208f47f9405b812e3f640188f3904c200bc029802900b61d247f9816128d224d4113825c80b700c479c802f04763ff42178123034500c604b8fd9007a01347fc8ff70242093a017c49900a600c4351802f0ea6056a017c499047600c435180971fb209d40178f3900b6025c7ec8f3904c212640188ff9001a08ec8008c4f1fe605842278b95040a21343fd808280b7081c47586690bf607cc02d86530bf20efc64c82c280b709847fc800d08424b4c09b402f893200c47fc86a3001a025c7ec805303e60134a6e8ff7005e01cc3268ff50916161c7f99461282a596c04e81a703be0d543ad805a806317ec11d80971fb2014c12080311e7200f40268ff91fee093e01780730c9a3fd4245858728b23fca018c7530bf6400410381f304c21d7c47584db132e194c7fb803110661da42348ffe84831d4c029852500522c1a11dc0290fb21a84997926903f609dc58383ba844f1d943ad84db02b60c3413b851c810748cc2f980210ca611e47ff8227000e020c42188e6844f17ec1df822704ee08be3a9875f020d089eb03835b280908161ee815f8ed2121a074c36901d1032e04b8fd901963ce4241804d1fe63fe47fb802f00e6193414b8ff4812f00a404b826f0481032e0198007200217b413082271ffe020c3e587f110861154102815f01960ad412e8ff3189e0c842148ffd0e6e02b4b218a1081073ffc130806f00a607cc900822f1fe625bc0418ff10cd6198c3b2875b075e09dc0ad422f88ea0c847fc8ff7290a3fd2113c26128ba3fcca34876f1269068e2949001000e1cdc1178703012e17745d841239ff250440d18fff0246001c3b7822e83471184237823a82c31174236845f1e7207dc7fb41218bea40042fd80070bfa3fcc2e585e70b9204841b4932d00ae0b4c01792b104ce09bc7fa8fd90c06058434586671ff24f3c11e94bd108621148fd87bf0c421c0c7fe84eb0b12276479c828d1fed05860b98029052207a4081816104be09847f88f39007a544a0b0c02915764afc1ae8ff8824317d4074c0e91ff100be11388b70c3200a40f9802f084608ac4eb8290805f00bc7ec8c2f0052068c153878f1e7209845cf40e9a00204847ec824f1fe600ec11e94bd27f6210c424826104be48044468f391fe2036c01e8ca90ede3fdc7ff8f310912122c7fa816101d2108c7e58ffd0d26141c3ca4279930a26620b0c0552c76104c7e5878f27fa0fb2090c24f1fe600a432a8ff9047a09e47f8947b27f60ad449a82bd04ca3f8479c803d2c5a48640b0812084f33fe44b08285012e3f2c1278ff31ff208f40c18961297a21143df8849113a4feca3d900107ae09e413d4285830600a42fa86a109d65464054427b89d63ff2127c5fd008209ecb048029083e10a48ff8ffd1fea3fe423f848308ea3ffc79c8ff704c209942458fd91fe2093c2d78a711986023427a8ad90146001a13dd609282240042f6827b0386365479c427b883e3fd42148029282240042f68ff90fe61efc16b40e9a0023fe401d8605047a52f4a3d93fb255e210c42491fd0ffa227413c8ffd08463fd44bb94951fee099c026824301d109e638180070ed21dac7ff8ff109e60e1c2c2423d88be11b411dcff7009a3ce2117c6c1126a0bcc1174239870211d411ac6a3007108be360852920021cdca15420d8c32017c26441a1a486106430a81a083bb08b483f41ad835a0c2a0e6c67d0f521bc44eb41bb8376) (ReplayFast.packedGroup 6 0x10a4a0887af050e19f407f89410a4a1d4c1d540ff8cfa0e9c3ce40e5ac1210a464580e501fe01040a282f123e219a40c080fe833b12ac67240e581fe0ce415a960908525044020801f05b20b6c02e8063033a0ddc0d9915322b6457407285e9283e06c483641b3a822582420f804101fe0ce4031819d194e0f6400f82db05b210a41bb81b1184a41cc66f8cd50e0614248aa41b180c6052c11182750afe05c41b1419d803e1e7c07e84bd005903fe0d081452c1204e420f8429036217fc35793b101fe20840ce83d881ff06c42ff9609083e10a409c86af008247c401484c1229619a407f8a8c836358240a2841f085200a4a08804103622b140d985fd0cd247fa0d9c1b3037230848fa8318836703241bb8a0102b106c634b81b901920ddc66f41a1ac1210a4645419ba29e08cc877419192921cdc20e418f822a03c4498417d87aa231a032d4151f0201944c587691f1501960328f8d1ede08cca3d814703910196014880f1775002e40987fd05ee08c4904800b00c905d602e82cb2169050e8778709229d03ee16687052a5d03e60a18a96811346b48d98509232901a601481f30f5a0a2c13b805300d2198c33583af01f202ba034c053051608ec13a82770f5a51c4958833d18ea0224055880f0ed60e6c3b7875b0a3a0f0c113830f0de6040c4a28069185201ac0cb931d007e28640dd8b95094e317c29e8fb480d3014c0f985b5094e019c2b8808b00d2051c63382a90d2e048488c4069815601cc03482e5129503e630986170962235c3d681d10e8e094411785d30ada183c30c85d5043e09bc13a827f28e205d40c88dd701f203ec91b817d189e19fa07dc0fb0f8624da07dc697053a319c19593b901f611d45f181b282eb375c07c8a8d23b605140dc417180c6019c3f2413d896e4bc42bb8af504e60d9c081408f811e024412a41378d36275a095c76f012f203c17e408380c21dbc041880f295d020e01480830ede165c23c859100c2203c502809721dd020e030813d0ed2020c39b812b026e00a4124938912e6299c6528c85095a3dd209bc769027a020c39b80610ede042a095c061026d042e01481bc810701843b7802905390186030930501061984332876f003e1d6425d86ed0d361da4334800d0ec6063c09540618106026c33086650ede007c3ac84bb16ee1bb43b4813d006a19a43b1806102160bcc176946d17ee34ca085c69b001a042c645812b92d6297c608809116e9042e0068147005e24d404f817521f243c427882e4813f06ec51c825480c3020c04d86610cca1dbc00f875909762ddc376869b027a00d4334800d0ec60ff4030837f142610bc30b80950621020e33086650ede007c3ac84bb16ee1a6c3b4800d0ec6042c0b89389013e04ac7bb81b1010504ae15a8f7f02560bcca368f70813f00343b7817127123dbc04d8763101e4b4c04f41718cc219943b7801f0eb212ec5bb869b0ed219a43b1858f0a9e05c47bf8f6f1eee0b4409588411ee1063e3b48119018105c633086650ede007c3ac84bb16ee1d8c34d858f0a9e4c143b4800d1b2a066c49a87cd01823082085c09b0cc219943b7801f0eb212ec5bb86ed0d361da409e80350cd200343b180091916042c63a858f079a153c5fb8b1d02e2066c49a83a9098105c60048f7f1ede11cc7bb84e316e5042e04d8c8b0cc219943b7801f0eb212ec5bb86ed0ed204f401a8669001a4e247b78973079a16645fb880f16a22a7204dc6610cca1dbc00f875909762ddc09e80350136042c004409b8cc219943b7801f0eb212ec5bb869b0ed204f401a8669001a1d8ca128171031e4e24124809a831f4c142a5409b9efe3dbc7b88f7709da152c982927901362e620b8c3fd0a9e515c31f854a827b1a84054c7630eb20a8c94f87630eb20a8c2fa876f003e1da4054896711160eec32a92b100520a441458553254d02a62a487630eb20a8c35095cc812f31549ff40898dd2147c1c1407397aa0bbc34b40098012014c0c7813d0052005c148828b04ea01cc7bc803d02fa0cac0f4812507fe1432039c13d22020224a5e884d0fa2210c8fd818f00520a2c1338009012e426c14892670076126488b85c504c2091414687f528d20be4638834d06fa44440b882b5088e43cc1df81d68013063c09e9101011201cc01480a92252445c8308291051627a4ae793fb24ce12ac4838009171a483412b8391252d002609e9101011252f442192010b8a00f4004840b22223cc484d418f8b8a063c7bc803d00121a2c09e9101011202a489494bd13d2210c830920103ce05f4217861925ca27c419586a30349063e345813d22020224054912913d2418404b909b04c2063c3348b94831f04f48808089015244a434589e920c21a6c0148017065610bc30c89d6827b04f434d813d0cd204f42db818f005202a488b85c507de1204ae78661012e0efc84d851d1631063e2e2813d031e19ec0d084a32ca604b20d0c5c51b9d063e6e78c42827b171402091f30052322c88b812718e2129c03984831ef20234520813798ea0962093c41f01ff4f3c1bc4073805202a4894911700e644042f68127070244446ca8f7913ce03fc25f87cf0ff2070cae784af191631c207fc073220201042e291f3024e171488b802900e644046ca8f7904c2426c6aa93e50702444420f910b01fe4bba093c0732202010488b868b026e)))) (q (q (ReplayFast.packedGroup 6 0x62caef880f014e0a1c1488495084e064c0818187003608340b187a3279e19fc5ca417f8266044c08b811903be0f2c24a824482bb05fc0ae818b826600a400b880f050e018c213417f82ba044c08b802901ee037c0bf946d2ca6062c19a861b0cd2028c0aa80690f0e0de20aec2ad050e03dc08b95df02660464089930503be00a400b8495084e040c1e581870036058c0ae85e1041a4f3c33f846a81ef044c08b81190052005c1438291026a064c07b82210f39064e33e878682db1e9c0f9400b8576002a0b5c2331459020632a8080816700a405940618bc601820adc41f02b505960148016828305544a3413b8e6e2d8a09bc1c703dd030e3c583a0816706fc1d1409b824a0592030c5cd0829010e06d8192803f16342034007828e010c0eb80c3003e1a2c216842902a2026c09b85490a8a14fc0598b49000e01844b74007800e1cb426c82ef05bd001e3c68c051fa21c143028141000d04de04d804303ae007c061869b00a61a8c14382750052005c214814d02761514033853f09d611dc1fb81671692303c2ca409b83ae007c06180430d461a6c1438029002e10b42148151029a04ec03380630a7e04dc04d812904ea13ac1fb817101f226740cd413782d611dc13a80e102da1414231409b8086151421181d701860a1c2e3802926f606ca021c0c3008602560148bba8087010c06181510136075c006937b0129026e0eb814d013604da01ed237002a00f49df83e115321e1a09bc6a30b6a2cca04dc1d701860a1c133820b02a21d6409b81a503ae030c0a881470eb20a1c133820b0a8e073404d95bd05bd069601a854a826f075c25d869b01860a1c133820b0dde09a2021c1d701860a1c02186a304ce082c0d2821f026d0696029875909b5010e0eb800d01860a1c13a84eb0d36054402986a3003e010c91b8d39029a00542da82350a96084c90693cf1832133c3298b5f034a199c0ed4213ac760c24109856709b508d62da85150a95075e12c80c382a2030a0b5c7cd04663012061c01f0052051c0b58423085210b42a280c30516099c9e781d7046a038448389d5210a46ec88e919722fe1fb4a06423582d6108c01480c305164f3c03441d782d6108c01480c305164f3c29f85450a9210b4214880f078a05340a3801f03ae08d41258ced00d204a2125c24b02b21414034846284971e344ea8129137a126413a8ab508ee075211ac0b3120e26f42828b4883af00bc0eb80b3120e1c1481841d780d205b2061c16b101e0a0434d8669018507568d6823322290386070823313f105b60178233045a3f52061c0670a8a10b421484230052005c09d814d0a9a15943b781d7280a065c24e80950902030a0b5c16b0d4200a400b803502d61a6c40783c50052005c4ef854b0cca19843ad82b282d7277c407813b029a051c014801f1bae0f141c8828b180e275404b93cf018e1a1c5428b5f062a041a012c007004a0ae412e401f82a21dac00f80658052269200fc01f0cd2019200fc029003d0506119935511c9007e02987530ebe136c0e8876b003e17ec0a8880f1782176c35989ce80cb1dac014815100ca269434d84d080cb01943b5801f02da1d4c3af87690bf62694330816b05660752032c76b003e05b40a0875301461d7c3b485fb0e92108c01480df01560254188806504961b4c11a82531aaa23c40cb8af3151e178211ac01f0cc205ac2a88dd7046a0ecc0cb8b248497007c2fd93810db60cec5a6837b0d6619f49d0416d8ed6007c39487250e2e00d428f407f80fe342c12586530cca01fc22c87451a1605b457a424b971a075e33281d7048b203c143416d82da13ac063954903ae0dba11cc121124507c65b88a5c812707c404f408f811e29640498a4283e3023c0498a4e825f2cdc059cb57048a59245ab82452a7e2d0411c8b0105022d6413f8a4d095a4c140558aff1512024c5a581f10f722d4c0598b45109e04bc1258fae816712b433880b308b61dcc62c423984722d5c925932716b109161228258849712e45a7424596ae4c9c59b424184e6096c3a18106847300a45264235850e108c2e34231a36608cc00442239402129a10bc74904c5011610b87490bfa09b40224217808a003428c41fd81a206a42f0825481871a2c4fd8565167a04a44ce9404817f06a435b4045805217f41c0866d0c9e0a2c148920d00d202fc02280c315e62a3c2f083c113be2cf2061c29107020a2c906806901860f044ef84a7282204a2061c5fd0cda0a441458381241a01a45c981bf254e030c1e7815106a60c841e641f785221eb41ce80a30616055495c8939027a09f20f9c6d51939079e0908b20806700ec0198f92823715ec08d40c58f4e21e4083402b818a125c015841680db048403641d78ca608d433641c980522a320e1c107251a0dc439a41b398e632ca0d8c675188636ca0cad60d04be09947b14143a4ce0654351825881ff05140d440e5893a11140788a24812f00a49ff405d81ca017404b94d681b3203c9bd405d808247d4a0896090852107c0728041032217fc00f81b300ba0e04478849f0d621acc06c405d80825044b0480e5085206440d9841f00ba050c8f893e51b2a03fa0a1d14b028606c20c8c2f3032106ce33491f08363453c8a090ef03360b2c01b952e81ff06a402e802914822af42198233120d0396072810f2c120964031810f083e) (q (ReplayFast.packedGroup 6 0xd347559019014609549c4817922f5000e37d87010e0a000a005c6a90016524a050c0c90131025620d8b2e810f1cdc63381e70d2d020605e878680f74d8c26c82ec80e301ec2fb883b00e2066203dc09500f6375c06a407b801e06dc31886370e3e1c54014828b009609cc0e1406380960de202cc2b1033e03cc02c405b92ce33d4062405180be028201ec1ab045d00ae29580cc8023017c189400f80a2003c040802b00520a2c148833d183201a2007c02b0052016c14883c1001e018c1a481bc801f00ac014805b05160a441e083c70022003c1a18349028a2e7c4398aa1229e097c13290b11f6a09cc01e405b8bf600ac008800f00520a441e0805b20d601ec19f8d550fd657ec05180ce80f700ac014800f0522018c00a8343067a0514ac989ee80b700a4015800f05220f041e3828b0bf601ec031801506860cf40a287692b2607dc467813500b501ee0158029001e0a441e0833f1aaa178457e406387e211fc24180290056003c14883c1002e018c0a281e301a209542f08655097a4bc457a81710afd016e0688a7e8057016c334802902a200440078017125200ac1a383390d4601ec3c581cb0cc219945bb80872b862e7c640881114c9021eae08b3280f71a6c35183390052051400a822f0a3a12c4080402b80f6003c14389290052005c015878b0cc21994043402b8d361a8c0a58139028a04f4117851d096202fa008c6a1005600441e78029002e1484a98402b80561902008c55d043200a441183f108fe0a441e08154801f0044007802b88560fc2007c0290022003c02d828a801f00442338007001e0fc42fe86690799003e12c801107e20a041c0920d00d200a400883f105020e0490681590782129c2418c7108fe241c015800f02a227d427a84f700ba065405b80ff148102de1c3817b151a200c173830080570fc41408381241a129c23f83c1079217f400b8655010209cc2a8815108ce0e940a0835b0ea60d0c2b540138af249aa008c0130cd20042009c02927fe4c3c014801108ea02da008c0290cea1a84014867508d619ec98a80290cea11ac33d87a90cca198400b801100261d1414193cf00f60a1a009c0130cea11ac33d8871036212bc21080d7005502de1f8801727fe0a2c148920d018e4f3c34383c9078211e432984490cd6048c1cb830b0a6e02ea058cc7b015b2cec0568c691bae30340fc8ba6815b00a41da8cb3264e0a42002c0050e3e4c32043c1cd13220d2a03dc145015a021c01480a3026a01ea056c087015a1edc0f4874c815b016c5cf408783a6016c5cf808700f7016c1e08343067a0d240148345246e005403d408783a60d0c02d828107820cf40f480290cd202ac05980b7187901ee0a882810f6e005c5cd807b0d3617ec11781430cc22ddc073407b8d3626b40e7850f03720822037c6691851016e3348336804704ac011401d803a01460038c8a803b00749d2802914560fc45ad40238196078200ec01d274a00a451583f1052249243c0880e803b00a40378cb3003a17dc03d80df06be00a400b802300a20f4c435810880a3014436b801c80a3008c00e807b06be4e940718727047e05dc36881bb18220414028802f21fa4aac228405185921dac24891d68047007403d80df00a2038c393802280a301ec06f93a522f200742fb8051205a140418b91b080a30ad403d80df274a45e400e82e70012016ca3d40238012016c59e401d803a018c640401d805229ac0118029002e007403d835f022a046c222805f037618740ec8cbb19562cf434a9629197a31ac1cd810e804700740c08029052201ec06f812d003a0bcc17783c5078614e411582f3071a0bbc50684a90b9a093200ec01d00f6037c1af93a5028a30445ea80ad010e32ca00ec07b003a014401180b113aa3042058c05f07e9014660881e701ba275200ec06300a6014400e85750c8202c415781e717f9037e1af93a5005210b40db8151028e05342ba8641002a48dc1f0806b13aa00c411f871b00a61f9c4e98b0b01be303203dc0671455016e03d805b045a09ac83f407b805201be33a84250445016e0ae8067282245e42128029002e07740a7860f0fb24cbc856805700f6099c9e785ad297a3ec4421884d00de016c13091fb0ff6435c1238cff061a19142b6914a82bb014c0ee40b580be02d20a4c5cb0bb6194c4784137831245da09ac57d277d03360148a69033a3322025c1350a92019c0b9801728221f6431a8637171a04dc4b3878704fa2dec4e6810f00462c1c03a804b0cc6342c3b780cc826f18c400b88fb0d0206ba09ac549160e005c39c873712061dac0878661295d0466133820b081a09f208bc05f005208f204dc09b2809044e119812e819b065c24380cc821b2f1c3d592d31741027e04187708127027c04981f08207001c2174025804a097207bc45d0156065a012c2cd004903ae1c0920d06f1037e0b78a36813b017c01481a9013a249a05dc24104f9029e633812e80bf04cc089811703be029c02f81850206125410d40a78266044c08b865501d5017e09981190226045c98281df0052005c0ae80a7029203dc087833d02c20f24051886f01760de424a8135021a061c0d681550ee212dc3c3927b00be01a4057866b026d02ee00b869b0cd21984332821529ae148c06f95db017503de07b80a782ba04cc08981170232077c014801702fe) (ReplayFast.packedGroup 6 0x27c0ad82ed23b61a5c049894912f61f7c9b5803b02d231fc7e040158d360dd43d480190cd2003402a815b0832175430a84b10586016400a40198026003400b84090d3609a200ac0f70161004e009800d002a2c3402a80170cca1ea433084df0e8a08542aa40138002003c00683ad036a00fc3488bbf161a0c8435094650baa18541ba84b1053e016407c8190800301543d4875b00021dac3b78a13001a19a428c80390cc2199400b869b072e004c13483fd00c210640cf84d5015a086c07b4013801a005c061851c802300440d08675014a11d49874011a82217f40088dcf14010046008801308fe06842148159001e241c01184990ed6209416384f501c1004600c801300460fa402f81ed00220e6ca57401983420e04017920702b2006c009866308fe365400b85fd001e107c21483a50032028c06080a0803333b40ac80171482069c984943b06ae02640158018805f003c214812c80331dac05c40138342129c28c81a2802300649c180130bfa4bfc00c8029002219a401740199396004e00d800f00320bbc00880131852006ea088029003600f400c80eb001e0bbc3a493e500222a341ee800b162900f600d8029001e006417780111916021c017c03d1519006e01486690e9214643508ad0803300bc00c801b024d00f620f8a00805f006400d8029002e00442fe800f2b7e1da43b580a32cb600bc54681fd0caa087401e402f8f624f945a6401b8052005c2fe869b001e56fc330803c80331dac00782eb18520044009d3e5180d00460078011004a00bc3b5817480230ad4007804700221d4c3b580a3023a203c077836d00320172008c2b5002251b402285fd07ba003c8ed806d00c61d244348475090600a400d80eb047215849f28c7102b20a840098a4080c7272c20f82b5002201144e58381001e476c014801707ba006c64594110e6e011c2fe80e5094e33b40ac86630dc60d5c015402f85920b3c0174045801a005c00786a1008a00d40314045801e00340f38669001e0094a36806d23b60114208846f0471018e351869b00c501ce007803480c70ad41c9405783d252ba020c021006317f401192fe805b00a400789a4804700a400780d88043000c4e5801b828a000c214876b0006002c2158737014d002e0058003001e5044010804702520c840298029028e04fc02f806b177a00c402e801b005a4bec1a0802323ae09d4137836b0a1a01dc2bd85e1009620d41e88a10805b014c035805f027e04cc0a380290932081c39b8c67031e3124016857707fe17845da825514b2076492a87d31016305c5b3827506d605c454e9279010100c6a08812900be04fc0a38031038e015c13a84d30c2e008c9ec848e80635044023812900a6017c09f832100420dac076816707ea04a40a38053177a04fc17482dd0e6e319c21f82310062447411991ba80630754271803119ae1424867403189c6335c16080890466442200dc07b0021002e0058003001e5044094801b008209bc8fa8d950ed607f200dc041282204a4029806b0852275439b8c6700e61a5c11382f28017000c005941100361b0c094401b80825014029801b00d5002e00580028047026c094400b801e5044094800b177e0a1a00dc42904560a1a005c041280a014c0358029085208ac1474003804645f400790fd00061c2400391788007000c011917d001e044c87e40038046003c00190a90036282c005401b801e1e4c594869b167e23fc28f808502bd002e011917d001e43f411980032152060c32a802903ea002c08f93c52786090c08380330036481c40f87bb0bf6459407d917e8017000c854865503ea002c0b6917e8017000c854800f0306195401186c10e6e002c48a84ea8017000c854826f001e43f416686c120ea1bdc011917d0466000c8548029040207d43d380c5001643241ac877100fa4e241888f92804701c400190a9001e00a432a86a10bea19b409582a50a6e0a42001c003226e008c01881e5000644dc01186a10062003c11b802900c65732018c60b0c121472011c00f21fa45f411980230dee02a48bf82cd00f2406447287f7104e02dc018800f21fa45f403c90190466008c37b8201015245fc166817d22ee00dc91d90c90d52080a05bc2f5066500c6054800f00f20bbc87e917d0466008c37b820122fe0b3480c817d22ee03f439b86bd006101e6011800f0152000c89b80790eca02da03cd17d001e43f4054917f00461cdc03c87db0fee22cc16686f70402000c89b9177044a1dbc8bd4079800644dc03c8032816f23fcb2085568153000c3b591368047000c89b876b001e43f48be8233137a04ba001c00f21fa097c16480b722fe17c4001917d137a08cc36681ff02221fca001c0b722fe003c87e82c904be0dcc11b86a10bea000c0118697258e0bb483a822d03fe1a9c09b4023816e0dcc01181550d4208dc0878a5103f62dea011c6a1001e02a2001c6a1001e1bdc001917b0052008a001c25f016e45fc2f8800f21fa17d435086f7258e41d4116862b0ff21f3c3f891fb1d1e0434001916b040a49247c9803308ba3832001d289119a0d443398002816f097c05b8f930176003c87e82c900e245f411986cd0fee20c43b4838b02f645ea05dc0b7069a0d3c8648eab06e608dc3b481fc816f097c06d800f21fa0b24038917d04661b343f891fb009a45ac77190c92512))) (q (ReplayFast.packedGroup 5 0x594107402f82ca0a0a015c0290319009e01482f8804700a45584021805219d200dc02918110066014891c802f00a4423401582ca1432009c02914d900460148001052100360008378801700040148010800b005400980051e7e001c7d8800b145a08cc00640138016001c7d880051e7e13ec23d884d0ff63edc463800f1eea1fa4119823b1f6900161338007000a3e7c009800b07ba005c01f805300d601c421740178016001c7d880051f3e3edc27c847b109a1f1c133801307ba00fc029814500d63dd4014832b0e0e0b3417a8cef0661004e7d88f53002605143f440138016525442b88010a0e14244258faf08f64d8c27c8fb6800b003c7ba80071f62002c02a80051f6a08cc0b587091e7e00fc035812f0052287458383b9027e04cc0258271023100160078f75000e3ec4133820b00161834a1a801d084a4834343845d088e00147db84f9059a012413587e88017005c79f80131f6200647db800b118e0e5427e87f71166003c7ba87070d9100660388fb50bda005c79f803700263ec4005800f000200a47ba8709059633bc0ab4017804200c47c94013802650547c940139f26005c7da801300823cfa00bd4111f25004e7db800b1f2608a47d880130a063ecc23f874880273edc00582291f6200dc30e801702a2004a00bcfb7001608a47d880951f2500560078f74801b01c47da40038002003c3b580648003003435086690002085c35080030002040a006c6a1000600042fe8102800719a4000869b0006006c23584a3003200340078015002e008c0e380272435008e001801b08d60064000869b094600340d88015001e1da42ac8389009e02cc1b080d319250056334801500371ed498e8759001e020c3308665001a005caaf89df0d36265c36c40198002312a00ac003000211ac33d800d03620e6400787a900fe00049e7800d002e052433d86650e8a265c098400380061a84006801700e5000e00a80070d4200040068017001e19a43d4866101461d4c3b580ab0d360d6c2688a1303a204a400c806f0492000c7ba8fb11f3e3ed440789590e12512200cc0070d42005433485fb00020f3200ac0070d4200043328669079a0054006866901561a8c00392b5001e1a8439b8c671945005600386a1001e1cdc6338001001a005421780331746299c3348c8501223dd47da82330025005600386a1001e1cdc63383dd001604ba009cf751f3e3ed407d8fb68003001c000866900321a6c00a801300aa106430a84b10139004e00a869b002619a4000800d00a23a04a7d4015802619a400680ab0d36006400086a1002e003c33287a9006a0dd400a8405142602bc35283fd052a) (q (ReplayFast.packedGroup 4 0xdaa005cc8b00060024009920d08f24a5c000853704b1002664580130006003c008800100160e04217808700aa00240868023018e112412c802d0786019c00a40099916002c00083810006004402680090242322c000800b0702013400984790012000c008800f010e1cdc34b81c9002e383c063931b0d0e09944a48259162a0f0c1e2823301160704610400980060044007873700123474074800f13e6347427c823919b60afa005cc8b0026000c00780110002021c906800b0392476c01280750421004600880192b260aac000800f1916004c12c812b0a6d006607880f50032003c2618004803303d40788001001e015c0a940118032004464580130002003c09281e902a6019c0788379003e125403483648033003c00c8125022e054a00cc1eb000b000401687650026001c007875b00621dac00c809718ce00340958037008602d4015800480330034016875b0eca004c331866b279e1a1c02a802e8027001c009401792e62fa44d140138072000c000800f04b20de400e8737002600140108019002d004e001800f0002007439b825918ea00cc0098c6700420066013810b03f20e6c00c4013806a06ec5d8808d002500e600785ad18ea0042016c001005900ae0158ba2806f059402d40298052012a01ac029011d00ce01483108063) (ReplayFast.packedGroup 2 0x180010389000e0038005000617d4000800f06f20964004810f114a00a2004c00104b2003c3f7400599160012001c00d000600440078009000a002c2d791da8017000c0078009000a00042d7813b07a2006a004cc8b0006003c0088001001219549788087001607248ed80251392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37508 : (runProg 6 (evenMask 217) (s37508,get4 s37508 0) p37508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h68 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7115,(R u1 Z3 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4624 u106 106),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1791,(R (R Z5544 u36 36) u106 106),Z1791,Z1791⟩,⟨Z2594,Z6332,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R Z7379 u104 104),(R u65 Z237 65)⟩,⟨(R u88 Z1217 88),(R Z5061 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1968,(R (R Z5757 u36 36) u48 48),Z1968,Z1968⟩,⟨(R u127 Z2847 127),Z6531,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z459,Z4040,Z7647,Z459⟩,⟨Z1369,(R Z5220 u84 84),Z1369,Z1369⟩,⟨Z2154,Z5931,Z2154,Z2154⟩,⟨Z3084,(R Z6652 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z695,(R Z4302 u86 86),Z7754,Z695⟩,⟨Z1511,(R Z5352 u86 86),Z1511,Z1511⟩,⟨(R Z2370 u48 48),(R Z6144 u104 104),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3248 127),Z6982,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,Z7134,(R u65 Z27 65)⟩,⟨Z962,Z4684,Z962,Z962⟩,⟨Z1852,(R (R Z5568 u48 48) u106 106),Z1852,Z1852⟩,⟨(R Z2668 u36 36),Z6420,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z288,Z3763,(R Z7437 u104 104),Z288⟩,⟨(R Z1260 u17 17),Z5102,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2027 u104 104),(R (R Z5783 u36 36) u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6554,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4164 u106 106),Z7674,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,(R Z5245 u84 84),Z1398,Z1398⟩,⟨Z2237,Z6052,Z2237,Z2237⟩,⟨Z3109,Z6680,Z3109,Z3109⟩⟩,⟨⟨Z718,(R Z4384 u36 36),(R Z7802 u104 104),Z718⟩,⟨(R Z1547 u86 86),(R (R Z5379 u36 36) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6242,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7008,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3620,Z7166,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1037,(R Z4764 u48 48),Z1037,Z1037⟩,⟨Z1896,Z5627,Z1896,Z1896⟩,⟨(R Z2698 u84 84),Z6456,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3843,(R Z7581 u104 104),(R u79 Z341 79)⟩,⟨Z1295,(R Z5148 u36 36),Z1295,Z1295⟩,⟨Z2095,(R Z5818 u106 106),Z2095,Z2095⟩,⟨Z2965,Z6584,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z603 76),(R Z4218 u84 84),(R Z7698 u104 104),(R u76 Z603 76)⟩,⟨(R u76 Z1430 76),(R Z5283 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),(R Z6076 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6896,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4488 u106 106),Z7837,(R u79 Z745 79)⟩,⟨(R u88 Z1643 88),(R Z5406 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2515 49),(R Z6268 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7030,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3666,Z7338,(R u76 (R u68 Z172 68) 76)⟩,⟨(R u18 Z1082 18),(R Z4855 u48 48),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1926,(R Z5708 u36 36),Z1926,Z1926⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6495,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨Z406,Z3885,Z7622,Z406⟩,⟨Z1324,(R Z5183 u48 48),Z1324,Z1324⟩,⟨Z2138,(R Z5853 u48 48),Z2138,Z2138⟩,⟨(R u63 Z3037 63),Z6619,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4270 u86 86),Z7729,(R u79 Z647 79)⟩,⟨Z1482,(R Z5316 u86 86),Z1482,Z1482⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨(R u126 Z3215 126),Z6942,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4564 u36 36) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1734 u36 36),(R (R Z5490 u48 48) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2537 113),Z6304,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7095,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3522,Z7120,(R u1 Z8 1)⟩,⟨Z922,(R Z4636 u48 48),Z922,Z922⟩,⟨Z1799,(R Z5548 u36 36),Z1799,Z1799⟩,⟨(R u113 Z2621 113),Z6340,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,Z3726,Z7389,Z247⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5071 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1977,(R Z5762 u36 36),Z1977,Z1977⟩,⟨Z2855,Z6538,Z2855,Z2855⟩⟩,⟨⟨(R Z481 u12 12),(R Z4128 u86 86),(R Z7653 u104 104),(R Z481 u12 12)⟩,⟨Z1376,(R (R Z5225 u36 36) u84 84),Z1376,Z1376⟩,⟨Z2191,Z5951,Z2191,Z2191⟩,⟨Z3091,Z6659,Z3091,Z3091⟩⟩,⟨⟨Z705,Z4322,Z7759,Z705⟩,⟨(R Z1522 u62 62),(R (R Z5359 u48 48) u86 86),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u126 Z2377 126),Z6150,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3252 127),Z6987,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3587,Z7151,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z4700,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u68 Z1859 68),(R Z5582 u48 48),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2672 u36 36),Z6430,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z296 u86 86),Z3774,(R Z7446 u104 104),(R Z296 u86 86)⟩,⟨Z1268,Z5106,Z1268,Z1268⟩,⟨Z2034,Z5791,Z2034,Z2034⟩,⟨(R u49 Z2921 49),Z6559,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4176 u48 48),Z7679,(R u79 Z550 79)⟩,⟨Z1405,(R Z5266 u84 84),Z1405,Z1405⟩,⟨Z2242,Z6059,Z2242,Z2242⟩,⟨Z3113,Z6691,Z3113,Z3113⟩⟩,⟨⟨Z722,(R Z4408 u48 48),(R Z7818 u104 104),Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5384 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6250,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7012,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7295,Z88⟩,⟨(R Z1048 u17 17),(R Z4775 u84 84),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1901,(R Z5643 u48 48),Z1901,Z1901⟩,⟨(R u49 Z2713 49),(R Z6468 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z349,Z3854,(R Z7590 u104 104),Z349⟩,⟨(R u18 Z1299 18),(R Z5155 u36 36),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2107,(R Z5824 u48 48),Z2107,Z2107⟩,⟨(R Z2988 u62 62),Z6592,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4244 u84 84),Z7707,(R u76 Z607 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2288 76),Z6082,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3162 127),Z6919,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4514 u36 36),Z7847,(R u79 Z749 79)⟩,⟨(R u88 Z1650 88),(R (R Z5413 u48 48) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2525 113),Z6274,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,Z7053,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3689,Z7344,(R u76 (R u68 Z185 68) 76)⟩,⟨Z1141,(R Z4869 u106 106),Z1141,Z1141⟩,⟨Z1933,(R Z5718 u106 106),Z1933,Z1933⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6503,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3982 u84 84),Z7631,(R u1 Z423 1)⟩,⟨Z1333,(R (R Z5194 u84 84) u86 86),Z1333,Z1333⟩,⟨Z2142,(R Z5863 u48 48),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z6628,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4279 u86 86),Z7740,(R u79 Z658 79)⟩,⟨Z1494,(R Z5327 u86 86),Z1494,Z1494⟩,⟨Z2341,Z6112,Z2341,Z2341⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6966,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4576 u36 36) u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1751,Z5510,Z1751,Z1751⟩,⟨(R u49 Z2543 49),Z6312,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,Z7101,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,Z7124,(R u65 Z19 65)⟩,⟨Z934,(R Z4656 u106 106),Z934,Z934⟩,⟨Z1812,(R Z5555 u48 48),Z1812,Z1812⟩,⟨(R u113 Z2632 113),Z6404,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z263,Z3732,Z7412,Z263⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5077 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2001,(R (R Z5769 u36 36) u106 106),Z2001,Z2001⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6543 u104 104),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R Z485 u12 12),Z4138,Z7662,(R Z485 u12 12)⟩,⟨Z1388,(R Z5229 u84 84),Z1388,Z1388⟩,⟨Z2217,Z6038,Z2217,Z2217⟩,⟨Z3096,Z6670,Z3096,Z3096⟩⟩,⟨⟨Z710,Z4340,Z7767,Z710⟩,⟨(R u126 Z1530 126),(R (R Z5369 u48 48) u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2388 126),Z6156,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3256 127),Z6993,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3602,(R Z7155 u104 104),(R u1 Z40 1)⟩,⟨Z979,(R Z4714 u48 48),Z979,Z979⟩,⟨Z1871,(R Z5604 u48 48),Z1871,Z1871⟩,⟨Z2681,Z6440,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R Z7471 u104 104),(R u15 Z308 15)⟩,⟨Z1286,(R Z5131 u106 106),Z1286,Z1286⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5797 u106 106),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u113 Z2946 113),Z6568,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4191 u84 84) u86 86),Z7686,(R u79 Z557 79)⟩,⟨(R Z1417 u12 12),(R (R Z5272 u36 36) u84 84),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6064,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3118,Z6706,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z730 15),(R Z4432 u36 36),(R Z7823 u104 104),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5388 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2502 u104 104),Z6256,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3296 127),(R Z7017 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3644,Z7304,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1065,(R (R Z4789 u36 36) u86 86),Z1065,Z1065⟩,⟨Z1917,(R Z5659 u48 48),Z1917,Z1917⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6479,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z3864,Z7604,(R (R Z378 u4 4) u24 24)⟩,⟨(R u18 Z1306 18),Z5160,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2122,(R Z5833 u48 48),Z2122,Z2122⟩,⟨(R u126 Z2992 126),(R Z6604 u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R Z4256 u86 86),(R Z7717 u104 104),(R u76 (R u68 Z611 68) 76)⟩,⟨Z1456,(R (R Z5303 u48 48) u84 84),Z1456,Z1456⟩,⟨Z2303,Z6087,Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z6924,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4536,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5421 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6280,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7062,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3694,Z7350,(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R Z4879 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1942,(R (R Z5734 u48 48) u106 106),Z1942,Z1942⟩,⟨(R u63 Z2814 63),Z6511,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,Z7637,(R u65 Z440 65)⟩,⟨(R Z1339 u82 82),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2146,Z5882,Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z6635 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,(R (R Z4286 u86 86) u106 106),Z7744,Z671⟩,⟨Z1499,(R Z5331 u86 86),Z1499,Z1499⟩,⟨Z2345,Z6128,Z2345,Z2345⟩,⟨(R u126 Z3226 126),Z6972,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4596 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1763 u106 106),Z5521,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6320,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3488,Z7107,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R Z7130 u104 104),(R u65 Z23 65)⟩,⟨(R Z940 u17 17),(R Z4668 u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1817,(R Z5562 u48 48),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6411,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z272,Z3741,Z7424,Z272⟩,⟨Z1248,(R Z5083 u86 86),Z1248,Z1248⟩,⟨Z2019,(R Z5774 u36 36),Z2019,Z2019⟩,⟨(R u118 Z2886 118),Z6548,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u76 Z497 76),Z4148,(R Z7669 u104 104),(R u76 Z497 76)⟩,⟨Z1393,(R Z5236 u84 84),Z1393,Z1393⟩,⟨Z2224,Z6043,Z2224,Z2224⟩,⟨Z3101,Z6675,Z3101,Z3101⟩⟩,⟨⟨Z714,(R Z4356 u48 48),(R Z7797 u104 104),Z714⟩,⟨Z1538,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1538,Z1538⟩,⟨(R Z2396 u106 106),Z6167,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3260 127),Z6997,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7160,(R u1 Z44 1)⟩,⟨Z1025,Z4754,Z1025,Z1025⟩,⟨Z1885,(R (R Z5613 u36 36) u48 48),Z1885,Z1885⟩,⟨Z2694,Z6448,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z331 79),Z3830,Z7573,(R u79 Z331 79)⟩,⟨Z1291,Z5139,Z1291,Z1291⟩,⟨Z2084,(R Z5807 u48 48),Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R Z6576 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4206 u84 84),Z7691,(R u76 (R u68 Z599 68) 76)⟩,⟨(R u76 Z1423 76),(R Z5277 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2274,Z6070,Z2274,Z2274⟩,⟨Z3122,Z6889,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z741 15),Z4462,(R Z7829 u104 104),(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5399 u48 48) u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2509 49),Z6262,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),Z7022,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z7331,(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R Z4797 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1922,(R Z5683 u48 48),Z1922,Z1922⟩,⟨(R u113 Z2739 113),Z6490,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u68 Z390 68),Z3880,(R Z7614 u104 104),(R u68 Z390 68)⟩,⟨Z1317,(R Z5168 u48 48),Z1317,Z1317⟩,⟨(R Z2133 u106 106),(R (R Z5843 u48 48) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z3009 126),Z6611,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4262 u86 86),Z7723,(R u15 Z622 15)⟩,⟨Z1478,(R Z5310 u84 84),Z1478,Z1478⟩,⟨Z2326,Z6092,Z2326,Z2326⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6931,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4556 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6290,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,Z7070,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3701,Z7357,(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),(R Z4898 u48 48),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u118 Z1958 118),(R Z5753 u36 36),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z2837 127),Z6519,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4024 u106 106),Z7642,(R u65 Z449 65)⟩,⟨Z1355,(R (R Z5202 u84 84) u86 86),Z1355,Z1355⟩,⟨Z2150,Z5911,Z2150,Z2150⟩,⟨Z3073,(R Z6640 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z690,(R Z4294 u86 86),(R Z7749 u104 104),Z690⟩,⟨Z1503,(R Z5341 u86 86),Z1503,Z1503⟩,⟨Z2355,Z6136,Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z6977,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u18 Z875 18),(R Z4608 u48 48),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R Z1786 u36 36),(R Z5535 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2570 113),Z6327,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z7111 u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3512,Z7117,(R u1 Z4 1)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4628,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1796,(R Z5545 u36 36),Z1796,Z1796⟩,⟨(R u49 Z2597 49),Z6335,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R Z7380 u104 104),(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),(R Z5062 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u118 Z1969 118),(R Z5758 u36 36),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u127 Z2849 127),Z6532,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z465,Z4044,Z7648,Z465⟩,⟨Z1370,(R Z5222 u84 84),Z1370,Z1370⟩,⟨Z2155,Z5935,Z2155,Z2155⟩,⟨Z3085,Z6654,Z3085,Z3085⟩⟩,⟨⟨Z702,(R Z4306 u86 86),Z7755,Z702⟩,⟨Z1512,(R (R Z5353 u36 36) u86 86),Z1512,Z1512⟩,⟨(R Z2373 u62 62),Z6146,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3249 127),Z6983,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,Z7136,(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4688,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u68 Z1853 68),(R Z5569 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,(R Z6423 u104 104),Z2669,Z2669⟩⟩,⟨⟨Z291,Z3765,Z7439,Z291⟩,⟨(R Z1261 u17 17),Z5103,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2028 u104 104),(R (R Z5784 u36 36) u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6555,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4168,Z7675,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1399,(R (R Z5258 u36 36) u84 84),Z1399,Z1399⟩,⟨Z2238,Z6054,Z2238,Z2238⟩,⟨Z3110,Z6686,Z3110,Z3110⟩⟩,⟨⟨Z719,(R Z4396 u106 106),Z7804,Z719⟩,⟨Z1553,(R (R Z5380 u36 36) u86 86),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6244,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7009 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,Z7169,(R u65 Z66 65)⟩,⟨Z1038,Z4766,Z1038,Z1038⟩,⟨Z1897,(R Z5628 u48 48),Z1897,Z1897⟩,⟨(R Z2699 u84 84),Z6460,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,Z7582,(R u79 Z343 79)⟩,⟨(R u18 Z1296 18),(R (R Z5150 u36 36) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2096,(R (R Z5819 u48 48) u106 106),Z2096,Z2096⟩,⟨Z2981,Z6587,Z2981,Z2981⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4226 u84 84) u106 106),Z7700,(R u76 Z604 76)⟩,⟨(R u76 Z1432 76),(R (R Z5288 u48 48) u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2285,Z6078,Z2285,Z2285⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6898,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4498 u48 48),Z7839,(R u79 Z746 79)⟩,⟨(R u88 Z1646 88),(R (R Z5408 u48 48) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2518 49),Z6270,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7031,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3670,Z7339,(R u76 (R u68 Z176 68) 76)⟩,⟨Z1084,(R Z4859 u36 36),Z1084,Z1084⟩,⟨Z1928,(R (R Z5710 u36 36) u106 106),Z1928,Z1928⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6496,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,Z7623,(R u1 Z414 1)⟩,⟨Z1326,(R Z5187 u48 48),Z1326,Z1326⟩,⟨Z2139,Z5855,Z2139,Z2139⟩,⟨(R u127 Z3045 127),Z6620,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4274 u36 36) u86 86),Z7731,(R u79 Z648 79)⟩,⟨Z1490,(R (R Z5320 u86 86) u106 106),Z1490,Z1490⟩,⟨Z2338,Z6107,Z2338,Z2338⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6943,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4568 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1735 u36 36),(R Z5499 u48 48),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2538 113),Z6308,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,Z7096,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z7121 u104 104),(R u1 Z9 1)⟩,⟨Z923,Z4640,Z923,Z923⟩,⟨Z1800,(R Z5549 u36 36),Z1800,Z1800⟩,⟨(R u113 Z2622 113),Z6346,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z250,Z3727,Z7392,Z250⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5074 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1978,(R Z5763 u36 36),Z1978,Z1978⟩,⟨Z2859,Z6539,Z2859,Z2859⟩⟩,⟨⟨(R Z482 u12 12),Z4130,Z7655,(R Z482 u12 12)⟩,⟨Z1377,(R Z5226 u84 84),Z1377,Z1377⟩,⟨Z2203,Z6030,Z2203,Z2203⟩,⟨Z3093,Z6660,Z3093,Z3093⟩⟩,⟨⟨Z706,Z4326,Z7762,Z706⟩,⟨(R Z1525 u62 62),(R Z5361 u86 86),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨Z2378,Z6151,Z2378,Z2378⟩,⟨(R u127 Z3253 127),Z6988,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7152 u104 104),(R u65 Z32 65)⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨(R u68 Z1860 68),(R Z5591 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2673 u36 36),Z6432,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z297 u86 86),Z3793,Z7448,(R Z297 u86 86)⟩,⟨Z1282,(R Z5111 u48 48),Z1282,Z1282⟩,⟨Z2040,(R Z5792 u48 48),Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z6560,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4180,Z7681,(R u79 Z551 79)⟩,⟨Z1407,(R (R Z5268 u36 36) u84 84),Z1407,Z1407⟩,⟨Z2245,Z6060,Z2245,Z2245⟩,⟨Z3114,Z6692,Z3114,Z3114⟩⟩,⟨⟨Z723,Z4410,(R Z7819 u104 104),Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5385 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2492,Z6252,Z2492,Z2492⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7013,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7296,(R u1 Z103 1)⟩,⟨(R Z1049 u17 17),(R (R Z4780 u48 48) u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1906,(R Z5648 u48 48),Z1906,Z1906⟩,⟨(R u49 Z2718 49),Z6472,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z353,Z3858,Z7592,Z353⟩,⟨(R u18 Z1302 18),Z5157,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2108,(R Z5828 u48 48),Z2108,Z2108⟩,⟨Z2989,Z6599,Z2989,Z2989⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4246 u84 84),(R Z7713 u104 104),(R u76 (R u68 Z608 68) 76)⟩,⟨(R Z1442 u84 84),(R (R Z5296 u84 84) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2289 u106 106),Z6083,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3163 127),Z6920,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4516 u36 36),Z7850,(R u79 Z750 79)⟩,⟨Z1655,Z5418,Z1655,Z1655⟩,⟨(R u113 Z2526 113),Z6275,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3690,(R Z7346 u104 104),(R (R u68 Z190 68) u84 84)⟩,⟨(R Z1153 u24 24),(R Z4872 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1935,(R Z5721 u48 48),Z1935,Z1935⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6504,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3986 u86 86),Z7633,(R u1 Z426 1)⟩,⟨(R Z1335 u82 82),(R (R Z5195 u84 84) u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2143,(R Z5864 u48 48),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6631 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4280 u86 86),(R Z7741 u104 104),(R u79 Z659 79)⟩,⟨Z1495,(R Z5328 u86 86),Z1495,Z1495⟩,⟨Z2342,Z6120,Z2342,Z2342⟩,⟨(R u126 (R u118 Z3221 118) 126),Z6967,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4580 u36 36),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1759 u106 106),(R Z5511 u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2544 49),Z6315,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,Z7102,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7125,(R u65 Z20 65)⟩,⟨Z935,(R (R Z4658 u48 48) u106 106),Z935,Z935⟩,⟨Z1813,(R Z5559 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2633 113),Z6407,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z267,Z3733,Z7418,Z267⟩,⟨Z1235,(R (R Z5078 u36 36) u86 86),Z1235,Z1235⟩,⟨Z2002,(R (R (R Z5770 u36 36) u48 48) u106 106),Z2002,Z2002⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6544 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z486 76),Z4140,Z7664,(R u76 Z486 76)⟩,⟨Z1389,(R Z5230 u84 84),Z1389,Z1389⟩,⟨Z2218,Z6039,Z2218,Z2218⟩,⟨Z3097,Z6671,Z3097,Z3097⟩⟩,⟨⟨Z711,(R Z4343 u106 106),Z7770,Z711⟩,⟨Z1532,(R Z5371 u86 86),Z1532,Z1532⟩,⟨Z2389,Z6159,Z2389,Z2389⟩,⟨(R u127 Z3257 127),(R Z6994 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3613,(R Z7157 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z985 18),(R Z4716 u48 48),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1873,Z5606,Z1873,Z1873⟩,⟨Z2684,Z6445,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z309 15),Z3823,Z7483,(R u15 Z309 15)⟩,⟨Z1287,(R Z5134 u48 48),Z1287,Z1287⟩,⟨(R Z2053 u36 36),(R (R Z5798 u48 48) u106 106),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2947 113),Z6571,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4194 u84 84),Z7688,(R u76 (R u68 Z593 68) 76)⟩,⟨(R Z1418 u12 12),(R (R (R Z5273 u36 36) u48 48) u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6066,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3119,Z6707,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z731 15),(R Z4444 u106 106),(R Z7824 u104 104),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5393 u48 48) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2503,Z6258,Z2503,Z2503⟩,⟨(R u127 Z3297 127),(R Z7018 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3645,Z7306,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1069,(R Z4790 u86 86),Z1069,Z1069⟩,⟨Z1918,Z5661,Z1918,Z1918⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6480,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u68 Z380 68),Z3866,Z7607,(R u68 Z380 68)⟩,⟨Z1307,(R Z5161 u48 48),Z1307,Z1307⟩,⟨Z2128,(R Z5838 u106 106),Z2128,Z2128⟩,⟨(R u126 Z2998 126),Z6607,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4258 u86 86),Z7718,(R u76 Z614 76)⟩,⟨Z1464,(R Z5305 u84 84),Z1464,Z1464⟩,⟨Z2318,Z6088,Z2318,Z2318⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z6925 u104 104),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4538 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6282,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7063,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3696,Z7352,(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),(R (R Z4885 u48 48) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1955,(R Z5739 u48 48),Z1955,Z1955⟩,⟨(R u63 Z2815 63),Z6512,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4012 u36 36),Z7638,(R u65 Z441 65)⟩,⟨(R Z1340 u82 82),(R (R Z5199 u84 84) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2147,Z5883,Z2147,Z2147⟩,⟨(R u127 Z3063 127),(R Z6636 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z685,(R (R Z4288 u86 86) u106 106),Z7745,Z685⟩,⟨Z1500,(R (R Z5333 u86 86) u106 106),Z1500,Z1500⟩,⟨Z2347,Z6130,Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z6974,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4600,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R Z5522 u36 36),Z1765,Z1765⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6322 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3489,Z7108,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7131,(R u65 Z24 65)⟩,⟨(R Z941 u17 17),Z4674,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1846,Z5564,Z1846,Z1846⟩,⟨Z2645,Z6412,Z2645,Z2645⟩⟩,⟨⟨Z275,Z3745,Z7429,Z275⟩,⟨(R Z1256 u17 17),(R (R Z5084 u48 48) u86 86),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2022,(R (R Z5775 u36 36) u48 48),Z2022,Z2022⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6550,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4152 u36 36),(R Z7670 u104 104),(R u76 Z499 76)⟩,⟨Z1394,(R (R Z5237 u36 36) u84 84),Z1394,Z1394⟩,⟨Z2225,Z6044,Z2225,Z2225⟩,⟨Z3105,Z6676,Z3105,Z3105⟩⟩,⟨⟨Z715,Z4360,(R Z7798 u104 104),Z715⟩,⟨(R u126 Z1539 126),(R (R Z5376 u36 36) u86 86),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z6998,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3617,Z7162,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1027,(R Z4758 u36 36),Z1027,Z1027⟩,⟨Z1892,(R Z5615 u36 36),Z1892,Z1892⟩,⟨(R Z2695 u84 84),Z6452,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,Z7574,(R u79 Z334 79)⟩,⟨Z1292,(R Z5141 u106 106),Z1292,Z1292⟩,⟨Z2086,(R Z5811 u48 48),Z2086,Z2086⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z4210 u84 84),Z7692,(R u76 (R u68 Z600 68) 76)⟩,⟨Z1424,(R (R Z5278 u84 84) u106 106),Z1424,Z1424⟩,⟨(R u76 Z2275 76),Z6071,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3123,Z6890,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z742 79),Z4470,(R Z7831 u104 104),(R u79 Z742 79)⟩,⟨Z1629,(R (R Z5401 u86 86) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2510 49),Z6264,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z7026,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,Z7332,(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R Z4816 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,(R Z5687 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6491,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z3881,(R Z7615 u104 104),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1318,(R Z5173 u106 106),Z1318,Z1318⟩,⟨(R Z2134 u106 106),(R Z5845 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3015 u106 106),Z6612,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4263 u86 86),Z7724,(R u15 Z634 15)⟩,⟨Z1479,(R Z5313 u86 86),Z1479,Z1479⟩,⟨Z2327,Z6098,Z2327,Z2327⟩,⟨(R u126 (R u118 Z3212 118) 126),Z6935,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4558 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5464 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6291,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7071,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3703,Z7359,(R u65 Z227 65)⟩,⟨Z1171,(R Z4899 u48 48),Z1171,Z1171⟩,⟨Z1959,(R (R Z5754 u36 36) u106 106),Z1959,Z1959⟩,⟨(R u127 Z2840 127),Z6520,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4032,Z7644,(R u65 Z450 65)⟩,⟨Z1356,(R (R Z5203 u84 84) u86 86),Z1356,Z1356⟩,⟨Z2151,Z5915,Z2151,Z2151⟩,⟨Z3075,(R Z6643 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z691,(R Z4296 u86 86),(R Z7750 u104 104),Z691⟩,⟨Z1505,(R (R Z5342 u36 36) u86 86),Z1505,Z1505⟩,⟨Z2357,Z6139,Z2357,Z2357⟩,⟨(R u63 Z3242 63),Z6978,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u18 Z876 18),Z4610,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R Z1787 u36 36),(R Z5538 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6328,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3496,Z7112,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7118,(R u1 Z5 1)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4632,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1797,(R Z5546 u36 36),Z1797,Z1797⟩,⟨(R u49 Z2598 49),Z6336,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R Z7382 u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1228 88),(R (R Z5063 u36 36) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u118 Z1970 118),(R Z5759 u36 36),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z2850 127),Z6535,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z478,(R Z4122 u84 84),Z7649,Z478⟩,⟨Z1371,(R Z5223 u84 84),Z1371,Z1371⟩,⟨Z2156,Z5939,Z2156,Z2156⟩,⟨Z3086,Z6655,Z3086,Z3086⟩⟩,⟨⟨Z703,(R Z4308 u86 86),Z7756,Z703⟩,⟨Z1514,(R Z5354 u86 86),Z1514,Z1514⟩,⟨(R (R Z2374 u48 48) u62 62),Z6147,(R (R Z2374 u48 48) u62 62),(R (R Z2374 u48 48) u62 62)⟩,⟨(R u127 Z3250 127),(R Z6985 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,Z7144,(R u65 Z29 65)⟩,⟨(R Z965 u84 84),(R Z4694 u48 48),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u68 Z1854 68),(R Z5573 u48 48),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2670 u36 36),(R Z6424 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3771,Z7440,(R Z294 u86 86)⟩,⟨Z1262,Z5104,Z1262,Z1262⟩,⟨Z2029,(R Z5786 u36 36),Z2029,Z2029⟩,⟨Z2912,Z6556,Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4172,Z7677,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,(R Z5259 u84 84),Z1401,Z1401⟩,⟨Z2240,Z6056,Z2240,Z2240⟩,⟨Z3111,Z6687,Z3111,Z3111⟩⟩,⟨⟨Z720,Z4404,Z7807,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5382 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6246,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7010,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7171,(R u65 Z68 65)⟩,⟨(R Z1044 u17 17),(R (R Z4768 u84 84) u86 86),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1899,(R Z5636 u106 106),Z1899,Z1899⟩,⟨Z2700,Z6464,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3848,Z7583,(R u79 Z344 79)⟩,⟨(R u18 Z1297 18),(R Z5152 u36 36),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2104,(R Z5821 u106 106),Z2104,Z2104⟩,⟨(R Z2986 u62 62),Z6588,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4238 u48 48) u84 84),Z7702,(R u76 (R u68 Z605 68) 76)⟩,⟨Z1433,(R Z5290 u84 84),Z1433,Z1433⟩,⟨(R u76 Z2286 76),Z6079,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6900,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4500 u48 48),Z7841,(R u79 Z747 79)⟩,⟨(R u88 Z1647 88),(R Z5410 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2521 49),Z6271,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3326,Z7033,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3680,Z7340,(R u76 (R u68 Z178 68) 76)⟩,⟨(R u18 Z1093 18),(R (R Z4864 u36 36) u48 48),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1929,(R (R Z5713 u36 36) u48 48),Z1929,Z1929⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6499,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R u1 Z415 1),Z3915,Z7626,(R u1 Z415 1)⟩,⟨Z1327,(R Z5188 u48 48),Z1327,Z1327⟩,⟨Z2140,(R Z5857 u48 48),Z2140,Z2140⟩,⟨(R u127 Z3049 127),Z6626,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4276 u36 36) u86 86),(R Z7734 u104 104),(R u79 Z656 79)⟩,⟨Z1492,(R (R Z5323 u48 48) u86 86),Z1492,Z1492⟩,⟨Z2339,Z6108,Z2339,Z2339⟩,⟨(R u126 (R u118 Z3218 118) 126),Z6959,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4572 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1736 u36 36),(R Z5504 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2540 113),Z6310,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,Z7097,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,Z7122,(R u1 Z12 1)⟩,⟨Z925,Z4644,Z925,Z925⟩,⟨Z1808,(R Z5552 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6348,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z261,Z3729,Z7396,Z261⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5075 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1980,(R (R Z5764 u36 36) u48 48),Z1980,Z1980⟩,⟨Z2876,Z6540,Z2876,Z2876⟩⟩,⟨⟨(R Z483 u12 12),Z4132,Z7657,(R Z483 u12 12)⟩,⟨Z1382,(R Z5227 u84 84),Z1382,Z1382⟩,⟨Z2210,Z6031,Z2210,Z2210⟩,⟨Z3094,Z6663,Z3094,Z3094⟩⟩,⟨⟨Z707,(R Z4332 u36 36),Z7763,Z707⟩,⟨Z1527,(R (R Z5363 u36 36) u86 86),Z1527,Z1527⟩,⟨(R u126 Z2382 126),Z6152,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3254 127),Z6989,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R Z7153 u104 104),(R u65 Z34 65)⟩,⟨(R u18 Z972 18),(R Z4710 u48 48),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u68 Z1864 68),(R Z5598 u36 36),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z6436,Z2678,Z2678⟩⟩,⟨⟨(R Z298 u86 86),Z3794,(R Z7469 u104 104),(R Z298 u86 86)⟩,⟨Z1283,Z5127,Z1283,Z1283⟩,⟨Z2046,Z5794,Z2046,Z2046⟩,⟨(R u113 Z2940 113),Z6566,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4184,Z7682,(R u79 Z555 79)⟩,⟨Z1409,(R (R Z5269 u36 36) u84 84),Z1409,Z1409⟩,⟨(R (R Z2263 u36 36) u48 48),Z6062,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3115,Z6699,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z726 15),Z4422,(R Z7820 u104 104),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5386 u48 48) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2493,Z6254,Z2493,Z2493⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7015,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7302,(R u1 Z104 1)⟩,⟨Z1063,(R Z4782 u84 84),Z1063,Z1063⟩,⟨Z1911,(R Z5653 u36 36),Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6474,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3861,Z7596,(R (R Z374 u4 4) u24 24)⟩,⟨(R u18 Z1303 18),(R Z5158 u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2109,Z5829,Z2109,Z2109⟩,⟨(R Z2990 u62 62),Z6600,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R Z4254 u86 86),(R Z7714 u104 104),(R u76 (R u68 Z609 68) 76)⟩,⟨Z1447,(R (R Z5299 u48 48) u84 84),Z1447,Z1447⟩,⟨Z2295,Z6084,Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z6921,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4520,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),Z6276,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7057,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3691,Z7348,Z194⟩,⟨(R Z1154 u24 24),Z4874,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1937,Z5723,Z1937,Z1937⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6507 u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,Z7635,(R u65 Z434 65)⟩,⟨(R Z1336 u82 82),(R (R Z5196 u84 84) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2144,(R Z5869 u48 48),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z6632 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4282 u86 86),Z7742,(R u79 Z660 79)⟩,⟨Z1496,(R Z5329 u86 86),Z1496,Z1496⟩,⟨Z2343,Z6124,Z2343,Z2343⟩,⟨(R u126 Z3222 126),Z6970,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4584 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1761,(R Z5514 u106 106),Z1761,Z1761⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6316,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3463,Z7104,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,Z7127,(R u65 Z21 65)⟩,⟨Z937,(R (R Z4660 u48 48) u106 106),Z937,Z937⟩,⟨Z1814,Z5560,Z1814,Z1814⟩,⟨(R u113 Z2634 113),Z6408,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z268,Z3735,Z7422,Z268⟩,⟨Z1236,(R Z5079 u86 86),Z1236,Z1236⟩,⟨Z2015,(R (R Z5771 u36 36) u106 106),Z2015,Z2015⟩,⟨(R Z2884 u24 24),Z6546,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z488 76),Z4142,(R Z7667 u104 104),(R u76 Z488 76)⟩,⟨Z1390,(R (R Z5231 u48 48) u84 84),Z1390,Z1390⟩,⟨Z2219,Z6040,Z2219,Z2219⟩,⟨Z3099,Z6672,Z3099,Z3099⟩⟩,⟨⟨Z712,(R Z4344 u106 106),(R Z7779 u104 104),Z712⟩,⟨(R u126 Z1533 126),(R (R Z5373 u36 36) u86 86),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2390 126),Z6160,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3258 127),Z6995,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7158,(R u1 Z42 1)⟩,⟨(R (R Z995 u4 4) u24 24),Z4724,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1874,(R Z5608 u36 36),Z1874,Z1874⟩,⟨Z2687,Z6446,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z320 15),Z3826,Z7567,(R u15 Z320 15)⟩,⟨Z1288,Z5136,Z1288,Z1288⟩,⟨(R (R Z2055 u36 36) u48 48),Z5802,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u113 Z2952 113),Z6572,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4198 u84 84),Z7689,(R u76 Z594 76)⟩,⟨(R Z1420 u12 12),(R (R Z5274 u36 36) u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z6067,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3120,Z6708,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z732 15),(R Z4454 u48 48),(R Z7826 u104 104),(R u15 Z732 15)⟩,⟨Z1606,(R Z5395 u86 86),Z1606,Z1606⟩,⟨(R Z2504 u104 104),Z6259,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R Z7019 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,Z7320,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z4792 u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1919,(R Z5663 u36 36),Z1919,Z1919⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6482,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u88 Z382 88),Z3868,Z7611,(R u88 Z382 88)⟩,⟨(R u18 Z1308 18),Z5162,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2130 u106 106),(R (R Z5839 u48 48) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u126 Z3002 126),Z6608,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z618,(R Z4259 u86 86),Z7720,Z618⟩,⟨Z1470,(R (R Z5307 u48 48) u84 84),Z1470,Z1470⟩,⟨Z2319,Z6090,Z2319,Z2319⟩,⟨(R u126 Z3209 126),Z6927,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4540 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6283,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7065,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3697,(R Z7355 u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),(R Z4890 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1956 118),(R Z5743 u48 48),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z2826 63),Z6514,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4014,Z7639,(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5200 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2148,Z5895,Z2148,Z2148⟩,⟨Z3068,(R Z6638 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z688,(R Z4290 u86 86),Z7747,Z688⟩,⟨Z1501,(R (R Z5336 u48 48) u86 86),Z1501,Z1501⟩,⟨Z2348,Z6131,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z6975 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4604,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1782,(R Z5525 u106 106),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6323 u104 104),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3491,Z7109,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7132,(R u65 Z25 65)⟩,⟨Z960,(R Z4678 u48 48),Z960,Z960⟩,⟨Z1847,(R Z5566 u106 106),Z1847,Z1847⟩,⟨Z2647,Z6416,Z2647,Z2647⟩⟩,⟨⟨Z282,Z3746,Z7431,Z282⟩,⟨(R Z1257 u17 17),(R Z5086 u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2024 u104 104),(R Z5777 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2892 88),Z6551,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z510 u106 106),Z4156,(R Z7672 u104 104),(R Z510 u106 106)⟩,⟨Z1395,(R Z5238 u84 84),Z1395,Z1395⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨Z3106,Z6678,Z3106,Z3106⟩⟩,⟨⟨Z716,Z4370,(R Z7799 u104 104),Z716⟩,⟨(R u126 Z1542 126),(R (R Z5377 u36 36) u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6234,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),Z7000,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3618,Z7163,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1031,Z4759,Z1031,Z1031⟩,⟨Z1893,Z5620,Z1893,Z1893⟩,⟨(R Z2696 u84 84),Z6454,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,Z7575,(R u79 Z335 79)⟩,⟨(R u18 Z1293 18),(R Z5144 u48 48),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2087,(R Z5812 u48 48),Z2087,Z2087⟩,⟨(R u113 Z2958 113),Z6582,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4214 u36 36) u84 84),Z7696,(R u76 Z601 76)⟩,⟨(R u76 Z1426 76),(R (R Z5281 u48 48) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2276,Z6072,Z2276,Z2276⟩,⟨Z3124,Z6891,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z743 79),(R Z4474 u36 36),Z7833,(R u79 Z743 79)⟩,⟨(R Z1630 u24 24),(R Z5403 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2511 49),(R Z6266 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,Z7027,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,Z7333,(R u65 Z129 65)⟩,⟨Z1075,Z4817,Z1075,Z1075⟩,⟨Z1924,(R (R Z5689 u48 48) u106 106),Z1924,Z1924⟩,⟨(R u113 Z2744 113),Z6492,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3882,(R Z7617 u104 104),(R u88 Z393 88)⟩,⟨Z1320,(R (R Z5174 u48 48) u106 106),Z1320,Z1320⟩,⟨Z2135,(R (R Z5847 u48 48) u106 106),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6615,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4266 u86 86),Z7726,(R u79 Z645 79)⟩,⟨Z1480,(R Z5314 u86 86),Z1480,Z1480⟩,⟨Z2328,Z6099,Z2328,Z2328⟩,⟨(R u126 Z3213 126),(R Z6939 u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4560 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,(R (R Z5466 u36 36) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7079,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3704,Z7361,(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5057 u84 84) u86 86),Z1181,Z1181⟩,⟨(R u118 Z1960 118),(R Z5755 u36 36),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z2841 127),Z6523,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4034 u48 48),(R Z7645 u104 104),(R u65 Z452 65)⟩,⟨Z1364,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1364,Z1364⟩,⟨Z2152,Z5922,Z2152,Z2152⟩,⟨Z3080,(R Z6644 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z692,(R (R Z4298 u48 48) u86 86),(R Z7751 u104 104),Z692⟩,⟨Z1506,(R (R Z5345 u86 86) u106 106),Z1506,Z1506⟩,⟨Z2366,Z6140,Z2366,Z2366⟩,⟨(R u63 Z3244 63),Z6979,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),Z4612,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R Z1788 u36 36),(R Z5542 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6330,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3498,Z7113,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z7119,(R u1 Z7 1)⟩,⟨Z917,(R Z4634 u48 48),Z917,Z917⟩,⟨Z1798,(R (R Z5547 u36 36) u48 48),Z1798,Z1798⟩,⟨(R u49 Z2610 49),Z6339,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z3725,Z7387,Z244⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5064 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z1972 u104 104),(R (R Z5761 u36 36) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2852 127),Z6536,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4126 u86 86),Z7651,(R Z480 u12 12)⟩,⟨Z1375,(R Z5224 u84 84),Z1375,Z1375⟩,⟨Z2189,Z5943,Z2189,Z2189⟩,⟨Z3087,Z6656,Z3087,Z3087⟩⟩,⟨⟨Z704,Z4314,Z7758,Z704⟩,⟨Z1517,(R (R Z5356 u86 86) u106 106),Z1517,Z1517⟩,⟨Z2376,Z6148,Z2376,Z2376⟩,⟨(R u127 Z3251 127),Z6986,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7147,(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z4696 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1858,(R Z5581 u48 48),Z1858,Z1858⟩,⟨(R Z2671 u36 36),Z6428,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z295,Z3773,Z7441,Z295⟩,⟨Z1265,(R Z5105 u36 36),Z1265,Z1265⟩,⟨Z2033,(R Z5789 u106 106),Z2033,Z2033⟩,⟨(R u49 Z2920 49),Z6558,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4174 u48 48),Z7678,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,(R (R Z5264 u48 48) u84 84),Z1403,Z1403⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨Z3112,Z6688,Z3112,Z3112⟩⟩,⟨⟨Z721,(R Z4406 u48 48),Z7808,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5383 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6248,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7011,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7294,(R u65 Z70 65)⟩,⟨(R Z1046 u17 17),(R (R Z4774 u36 36) u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1900,(R Z5639 u48 48),Z1900,Z1900⟩,⟨(R u49 Z2712 49),(R Z6467 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3849,Z7587,(R u79 Z346 79)⟩,⟨Z1298,(R (R Z5153 u36 36) u48 48),Z1298,Z1298⟩,⟨Z2105,Z5823,Z2105,Z2105⟩,⟨(R Z2987 u62 62),Z6591,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R (R Z4240 u48 48) u84 84),Z7706,(R u76 (R u68 Z606 68) 76)⟩,⟨(R u76 Z1436 76),(R (R Z5292 u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u76 Z2287 76),Z6080,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6917,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4506,Z7845,(R u79 Z748 79)⟩,⟨(R u88 Z1649 88),(R (R Z5412 u48 48) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6272,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3328,Z7035,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3682,Z7342,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1129,(R Z4866 u36 36),Z1129,Z1129⟩,⟨Z1931,(R Z5715 u36 36),Z1931,Z1931⟩,⟨(R u118 Z2791 118),Z6500,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u1 Z420 1),Z3980,Z7629,(R u1 Z420 1)⟩,⟨Z1330,(R (R Z5193 u84 84) u86 86),Z1330,Z1330⟩,⟨Z2141,(R Z5858 u48 48),Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6627,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4278 u86 86),Z7736,(R u79 Z657 79)⟩,⟨Z1493,(R Z5325 u86 86),Z1493,Z1493⟩,⟨Z2340,Z6111,Z2340,Z2340⟩,⟨(R u126 Z3219 126),Z6960,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4574 u36 36) u48 48),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1737,Z5509,Z1737,Z1737⟩,⟨Z2541,Z6311,Z2541,Z2541⟩,⟨Z3456,(R Z7100 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3539,Z7123,(R (R u1 Z18 1) u17 17)⟩,⟨Z926,(R Z4652 u106 106),Z926,Z926⟩,⟨Z1810,Z5554,Z1810,Z1810⟩,⟨(R u113 Z2624 113),Z6402,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z262,Z3730,Z7411,Z262⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5076 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1983,(R (R Z5768 u36 36) u106 106),Z1983,Z1983⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6541 u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z484,Z4134,(R Z7660 u104 104),Z484⟩,⟨Z1387,(R (R Z5228 u84 84) u106 106),Z1387,Z1387⟩,⟨Z2212,Z6032,Z2212,Z2212⟩,⟨Z3095,Z6664,Z3095,Z3095⟩⟩,⟨⟨Z708,Z4336,Z7765,Z708⟩,⟨Z1529,(R (R Z5366 u86 86) u106 106),Z1529,Z1529⟩,⟨(R u126 Z2384 126),Z6155,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3255 127),Z6992,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7154 u104 104),Z35⟩,⟨(R u18 Z974 18),(R Z4712 u48 48),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1865 u104 104),Z5599,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2679,Z6439,Z2679,Z2679⟩⟩,⟨⟨(R Z299 u86 86),Z3799,(R Z7470 u104 104),(R Z299 u86 86)⟩,⟨Z1285,(R Z5128 u36 36),Z1285,Z1285⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z5796 u106 106),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u113 Z2943 113),Z6567,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4190 u84 84) u86 86),Z7684,(R u79 Z556 79)⟩,⟨Z1412,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1412,Z1412⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6063,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3117,Z6700,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z728 15),(R Z4430 u36 36),(R Z7822 u104 104),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5387 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2501 u104 104),Z6255,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3295 127),(R Z7016 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,Z7303,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1064,(R Z4785 u86 86),Z1064,Z1064⟩,⟨Z1912,(R Z5656 u106 106),Z1912,Z1912⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6476,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z377 u24 24),Z3862,(R Z7598 u104 104),(R Z377 u24 24)⟩,⟨(R u18 Z1305 18),Z5159,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2121,(R Z5832 u48 48),Z2121,Z2121⟩,⟨(R Z2991 u62 62),(R Z6603 u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4255 u86 86),(R Z7715 u104 104),(R u76 Z610 76)⟩,⟨Z1452,(R Z5301 u84 84),Z1452,Z1452⟩,⟨Z2300,Z6086,Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z6922,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4524,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6278,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7058,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3692,Z7349,(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),Z4878,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1939,(R Z5728 u48 48),Z1939,Z1939⟩,⟨Z2806,(R Z6508 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z4002,(R Z7636 u104 104),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R (R Z5197 u84 84) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2145,Z5879,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6634 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,(R Z4284 u86 86),Z7743,Z669⟩,⟨Z1497,(R (R Z5330 u36 36) u86 86),Z1497,Z1497⟩,⟨Z2344,Z6127,Z2344,Z2344⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6971,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u79 Z793 79),Z4592,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1762 u106 106),Z5515,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2549 49),Z6319,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7106,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7129,(R u65 Z22 65)⟩,⟨(R Z939 u17 17),(R Z4664 u106 106),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1815,Z5561,Z1815,Z1815⟩,⟨(R u113 Z2635 113),Z6410,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z270,Z3739,Z7423,Z270⟩,⟨Z1247,(R (R Z5081 u86 86) u106 106),Z1247,Z1247⟩,⟨Z2016,(R (R Z5772 u36 36) u106 106),Z2016,Z2016⟩,⟨(R (R Z2885 u24 24) u54 54),Z6547,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z496 76),Z4146,(R Z7668 u104 104),(R u76 Z496 76)⟩,⟨Z1392,(R Z5235 u84 84),Z1392,Z1392⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨Z3100,Z6674,Z3100,Z3100⟩⟩,⟨⟨Z713,(R Z4354 u48 48),(R Z7781 u104 104),Z713⟩,⟨(R u126 Z1536 126),(R (R Z5374 u36 36) u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2394 126),Z6166,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 Z3259 127),Z6996,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3615,Z7159,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1023,(R Z4751 u84 84),Z1023,Z1023⟩,⟨Z1879,(R (R Z5610 u36 36) u106 106),Z1879,Z1879⟩,⟨Z2690,Z6447,Z2690,Z2690⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R Z7571 u104 104),(R u79 Z328 79)⟩,⟨(R u18 Z1290 18),(R Z5138 u36 36),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2083,(R Z5803 u48 48),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6575 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4202 u84 84),(R Z7690 u104 104),(R u76 Z595 76)⟩,⟨Z1421,(R (R Z5275 u36 36) u84 84),Z1421,Z1421⟩,⟨Z2273,Z6068,Z2273,Z2273⟩,⟨Z3121,Z6885,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z739 15),(R Z4456 u48 48),(R Z7827 u104 104),(R u15 Z739 15)⟩,⟨(R Z1627 u24 24),(R (R Z5397 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2505 u104 104),Z6260,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3299 127),(R Z7021 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7321,(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R (R Z4795 u48 48) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1920,(R (R Z5665 u36 36) u106 106),Z1920,Z1920⟩,⟨(R u113 Z2738 113),Z6484,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z3875,(R Z7613 u104 104),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1315,Z5163,Z1315,Z1315⟩,⟨(R Z2131 u106 106),(R Z5841 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3004 126),Z6610,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4260 u86 86),Z7722,(R u15 Z621 15)⟩,⟨Z1471,(R (R Z5308 u48 48) u84 84),Z1471,Z1471⟩,⟨Z2321,Z6091,Z2321,Z2321⟩,⟨(R u126 Z3210 126),Z6929,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z757 79),Z4544,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5439 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6284,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z7067,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3699,Z7356,(R u65 Z225 65)⟩,⟨(R u88 Z1162 88),(R Z4894 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1957,(R Z5748 u48 48),Z1957,Z1957⟩,⟨(R u127 Z2834 127),Z6516,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4016,Z7640,(R u65 Z447 65)⟩,⟨Z1343,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1343,Z1343⟩,⟨Z2149,Z5903,Z2149,Z2149⟩,⟨Z3071,(R Z6639 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z689,(R Z4292 u86 86),(R Z7748 u104 104),Z689⟩,⟨Z1502,(R Z5340 u86 86),Z1502,Z1502⟩,⟨Z2353,Z6132,Z2353,Z2353⟩,⟨(R u63 Z3234 63),Z6976,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4606 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,(R Z5532 u36 36),Z1783,Z1783⟩,⟨(R u113 Z2569 113),(R Z6324 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,Z7110,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7133,(R u65 Z26 65)⟩,⟨Z961,(R Z4680 u48 48),Z961,Z961⟩,⟨(R u68 Z1848 68),(R Z5567 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z6419,Z2665,Z2665⟩⟩,⟨⟨Z284,Z3756,Z7433,Z284⟩,⟨(R Z1259 u17 17),Z5088,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2025 u104 104),(R (R Z5779 u36 36) u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z2896 118),Z6552,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4160,Z7673,(R u15 Z531 15)⟩,⟨Z1396,(R (R Z5243 u48 48) u84 84),Z1396,Z1396⟩,⟨Z2236,Z6051,Z2236,Z2236⟩,⟨Z3108,Z6679,Z3108,Z3108⟩⟩,⟨⟨Z717,Z4374,(R Z7800 u104 104),Z717⟩,⟨(R u126 Z1545 126),(R (R (R Z5378 u36 36) u48 48) u86 86),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6236,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7002 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,Z7164,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1032,(R Z4761 u106 106),Z1032,Z1032⟩,⟨Z1894,Z5623,Z1894,Z1894⟩,⟨(R Z2697 u84 84),Z6455,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,Z7577,(R u79 Z340 79)⟩,⟨Z1294,Z5146,Z1294,Z1294⟩,⟨Z2089,(R Z5817 u106 106),Z2089,Z2089⟩,⟨Z2961,Z6583,Z2961,Z2961⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z4216 u36 36) u84 84),Z7697,(R u76 (R u68 Z602 68) 76)⟩,⟨Z1427,(R Z5282 u84 84),Z1427,Z1427⟩,⟨(R u76 Z2277 76),(R Z6075 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3140 63),(R Z6894 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4476 u36 36),Z7836,(R u79 Z744 79)⟩,⟨(R Z1631 u24 24),(R (R Z5404 u48 48) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2514 49),(R Z6267 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7028,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R Z7336 u104 104),(R u65 Z130 65)⟩,⟨(R u18 Z1081 18),(R Z4822 u48 48),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1925,(R Z5694 u48 48),Z1925,Z1925⟩,⟨(R u113 Z2745 113),Z6494,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z3884,Z7618,(R u88 (R u68 Z396 68) 88)⟩,⟨Z1321,(R Z5179 u48 48),Z1321,Z1321⟩,⟨Z2137,(R (R Z5848 u48 48) u106 106),Z2137,Z2137⟩,⟨(R u63 Z3025 63),Z6616,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4267 u86 86),Z7727,(R u79 Z646 79)⟩,⟨Z1481,(R Z5315 u86 86),Z1481,Z1481⟩,⟨Z2329,Z6100,Z2329,Z2329⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6941,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4562 u36 36) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1733 u36 36),(R (R Z5469 u36 36) u48 48),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2536 113),Z6300,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7081,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3706,(R Z7378 u104 104),(R u65 Z233 65)⟩,⟨(R u88 Z1216 88),(R Z5059 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u118 Z1967 118),(R Z5756 u36 36),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z2846 127),Z6524,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z455,(R Z4036 u48 48),Z7646,Z455⟩,⟨Z1366,(R (R Z5206 u84 84) u86 86),Z1366,Z1366⟩,⟨Z2153,Z5923,Z2153,Z2153⟩,⟨Z3082,(R Z6651 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z694,(R (R Z4300 u48 48) u86 86),(R Z7753 u104 104),Z694⟩,⟨Z1508,(R Z5350 u86 86),Z1508,Z1508⟩,⟨(R (R Z2369 u48 48) u62 62),(R Z6143 u104 104),(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨(R u63 Z3247 63),Z6981,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),Z4616,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R Z1789 u36 36),(R Z5543 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),Z6331,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z7114,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37508 ok37508)
