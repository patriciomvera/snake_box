import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s12644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16375021580) (lf 57349) (lf 57349)) (lf 5167947789) (lf 3227913) (lf 136347495432244)) (node (node (lf 10268893331) (lf 134153572483128) (lf 10268893331) (lf 10268893331)) (lf 9076798001593970114710) (lf 3178857) (lf 1117010368754810966)) (node (lf 1564827) (lf 6912794663) (lf 1135007169977434128) (lf 14966030348)) (node (lf 33539064504349) (lf 136905708437720) (lf 109961364242456) (lf 1004418179181199434))) (node (node (node (lf 108861718642823) (lf 81367887298580) (lf 108861718642823) (lf 108861718642823)) (lf 113813078204559) (lf 3211559) (lf 138546787385396)) (node (node (lf 119307817394325) (lf 118753430536252) (lf 119307817394325) (lf 119307817394325)) (lf 119311374549144) (lf 3187075) (lf 1117004865827766348)) (node (lf 10805813401) (lf 13429788193594314408012) (lf 112156629106704) (lf 105015306240038)) (node (lf 565315) (lf 68726792364093) (lf 837755296490618908) (lf 12818677864))) (node (node (node (lf 15944059559941) (lf 1098987170662236180) (lf 15944059559941) (lf 15944059559941)) (lf 7584096273) (lf 3506497) (lf 102262098100282)) (node (lf 14698111123) (lf 53332555816989) (lf 819738698689216528) (lf 1135026961187078234)) (node (lf 133053122240658) (lf 16846315699) (lf 138546787385360) (lf 122609640030250)) (node (lf 127007486189767) (lf 974943) (lf 1116978477548437532) (lf 97860293378056))) (node (node (node (lf 14161436819) (lf 16375021610) (lf 14161436819) (lf 14161436819)) (lf 1531274456747098180) (lf 3424599) (lf 1135019264605519936)) (node (lf 10537353364) (lf 1827023) (lf 3490037776) (lf 12818677768)) (node (lf 66524816023607) (lf 16712130743) (lf 83570400329752) (lf 14966030396)) (node (lf 129206509478091) (lf 2105473) (lf 100059853537332) (lf 81367887151116)))) (node (node (node (node (lf 1138823) (lf 909834881834975244) (lf 1138823) (lf 1138823)) (lf 59929625468997) (lf 3195149) (lf 138551887888436)) (node (node (lf 12282159251) (lf 115455969345592) (lf 12282159251) (lf 12282159251)) (lf 5973401625) (lf 3342697) (lf 136352864600160)) (node (lf 1826967) (lf 1621361844068098148) (lf 113254932676624) (lf 14966161420)) (node (lf 68723839311925) (lf 8389615675) (lf 9150503878454858579992) (lf 115455097012306))) (node (node (node (lf 9739988966106397196292) (lf 81370034929684) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 999912930287337614) (lf 3309867) (lf 100062001102902)) (node (node (lf 118757524684948) (lf 7248609340) (lf 118757524684948) (lf 118757524684948)) (lf 104576584825608357357961290) (lf 3441021) (lf 981897974907617358)) (node (lf 10847144912192639614982) (lf 16040943823) (lf 981897974504865808) (lf 122608834625574)) (node (lf 1614019) (lf 14020102025498287898684) (lf 85769423585308) (lf 16376127596))) (node (node (node (lf 9887797112474236461060) (lf 81371108966420) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6107619411) (lf 3195205) (lf 1135017069743407162)) (node (lf 1286173) (lf 8389402717) (lf 83569326358544) (lf 12817891336)) (node (lf 33538661834773) (lf 138555110105330) (lf 6715317487938654404632) (lf 14966161450)) (node (lf 118211393151111) (lf 2105583) (lf 8043699236229295472668) (lf 107756703383560))) (node (node (node (lf 3556974613) (lf 134152364818482) (lf 3556974613) (lf 3556974613)) (lf 103367511432038939215151174) (lf 3473755) (lf 117654187327552)) (node (lf 221207) (lf 106994141370981130044981282) (lf 13422198800) (lf 16376389640)) (node (lf 66524279119897) (lf 16577781943) (lf 819738701508034584) (lf 1004413780731969604)) (node (lf 8634058124478226456770) (lf 8658067521) (lf 100063074762804) (lf 6979633164)))) (node (node (node (node (lf 872488965) (lf 111056849027084) (lf 872488965) (lf 872488965)) (lf 13758972100) (lf 3424537) (lf 113257214492724)) (node (node (lf 14429905047) (lf 118754504278072) (lf 14429905047) (lf 14429905047)) (lf 8120967257) (lf 3342701) (lf 8043708269816829296716)) (node (lf 4362346525) (lf 7315742795) (lf 136347495432208) (lf 81370236256276)) (node (lf 516155) (lf 16980599019) (lf 963853889584152600) (lf 134155385585746))) (node (node (node (lf 1188963496839159812) (lf 882786895388966932) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 7583948877) (lf 3195187) (lf 1117002670965456950)) (node (node (lf 1946378251) (lf 107759119597636) (lf 1946378251) (lf 1946378251)) (lf 138003407855819) (lf 136352529055760) (lf 1117005965339525198)) (node (lf 91277957943849737030778894) (lf 1990771) (lf 1135020364117164048) (lf 14966161446)) (node (lf 1613893) (lf 16980590836) (lf 837755299040804892) (lf 4026630152))) (node (node (node (lf 18143082815497) (lf 134152364376102) (lf 18143082815497) (lf 18143082815497)) (lf 1089988771729391762) (lf 3162443) (lf 1135009369001033786)) (node (lf 51131384569869) (lf 8389369885) (lf 85765396856848) (lf 105015306240008)) (node (lf 104465887019158) (lf 2023543) (lf 702645112269930520) (lf 105015306682418)) (node (lf 119310502125765) (lf 2056431) (lf 981870487116922908) (lf 7248216072))) (node (node (node (lf 85772108734610) (lf 6174507064) (lf 85772108734610) (lf 85772108734610)) (lf 119311441748167) (lf 3375457) (lf 138546787385408)) (node (lf 86441664369572614215221262) (lf 1990851) (lf 119852807651344) (lf 14965620748)) (node (lf 94905178124558541550665754) (lf 13872528070710259417176) (lf 9297996766251510611992) (lf 107759119622212)) (node (lf 51132458688581) (lf 8657969217) (lf 102261024309300) (lf 134152364376076)))) (node (node (node (node (lf 1543577607) (lf 6980075532) (lf 1543577607) (lf 1543577607)) (lf 1679556) (lf 3522845) (lf 119854284357684)) (node (node (lf 48932092846089) (lf 7248609336) (lf 48932092846089) (lf 48932092846089)) (lf 119311441666201) (lf 3424633) (lf 963882477960216652)) (node (lf 6509830169) (lf 68727060930637) (lf 13422559248) (lf 81371108990996)) (node (lf 1564855) (lf 16846250203) (lf 83570400690200) (lf 7248535644))) (node (node (node (lf 5033271307) (lf 81371108704276) (lf 5033271307) (lf 5033271307)) (lf 7583948817) (lf 3350935) (lf 1116992771199860790)) (node (node (lf 10537361547) (lf 111057922916426) (lf 10537361547) (lf 10537361547)) (lf 1126021967331803290) (lf 113262784675918) (lf 1117010363385905238)) (node (lf 92487031319405306755432466) (lf 16443662547) (lf 119854284357648) (lf 12818251818)) (node (lf 13691822274) (lf 1056863) (lf 109961632284700) (lf 4026843144))) (node (node (node (lf 10134659219) (lf 6979813414) (lf 10134659219) (lf 10134659219)) (lf 6241804357) (lf 3391829) (lf 138551887888448)) (node (lf 85837127663781805736230924) (lf 778327) (lf 963856087935844368) (lf 122609640030216)) (node (lf 35737953558581) (lf 7986667575) (lf 109961363750936) (lf 107764957872184)) (node (lf 1663051) (lf 2023647) (lf 6442876974) (lf 6979813384))) (node (node (node (lf 1237015) (lf 945863679390810168) (lf 1237015) (lf 1237015)) (lf 9076798002144061571270) (lf 3514795) (lf 113263120220238)) (node (lf 1564833) (lf 7315693637) (lf 138546787024912) (lf 12818284556)) (node (lf 137451705688218) (lf 136905775554777) (lf 83569326686232) (lf 134153572704324)) (node (lf 51132458688525) (lf 3227907) (lf 112155286831156) (lf 118753161838604))))) (node (node (node (node (node (lf 90117) (lf 6174507020) (lf 90117) (lf 90117)) (lf 7315628109) (lf 3293449) (lf 138546787123252)) (node (node (lf 10268893319) (lf 134153706717240) (lf 10268893319) (lf 10268893319)) (lf 1777753) (lf 3211625) (lf 119860189986906)) (node (lf 1826971) (lf 135255904018630) (lf 102262098051088) (lf 12818645004)) (node (lf 68723570860085) (lf 140754200477912) (lf 1117002668952191000) (lf 122609103241290))) (node (node (node (lf 13745036271623) (lf 134150351011860) (lf 13745036271623) (lf 13745036271623)) (lf 131405532717199) (lf 3309863) (lf 136347495825460)) (node (node (lf 87971199107220) (lf 6980075580) (lf 87971199107220) (lf 87971199107220)) (lf 136354006220952) (lf 3219847) (lf 1117004865827897420)) (node (lf 319523) (lf 13429788191944845590604) (lf 112157702848528) (lf 12818251814)) (node (lf 581699) (lf 14020102025499227553884) (lf 85766202359836) (lf 16376127592))) (node (node (node (lf 9887797105876965343236) (lf 945837292588253204) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1513271053890732108) (lf 3522881) (lf 1116994970222854202)) (node (lf 12550627467) (lf 8389369947) (lf 83567178874896) (lf 1117012562409291866)) (node (lf 133053390676114) (lf 16309182643) (lf 136347495825424) (lf 14966030378)) (node (lf 113812943986823) (lf 115457138689183988937637950) (lf 1134992876326354972) (lf 972875381952888840))) (node (node (node (lf 7748434236364146507923) (lf 6979813418) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531274456747098132) (lf 3359067) (lf 113256140750912)) (node (lf 10738704532) (lf 106390194929471084095537184) (lf 100059182432272) (lf 14966161416)) (node (lf 66524279136281) (lf 16577880279) (lf 1116976278525083672) (lf 12818645052)) (node (lf 113813212455051) (lf 8658067577) (lf 109963377033268) (lf 81370839941132)))) (node (node (node (node (lf 1204359) (lf 107758314094604) (lf 1204359) (lf 1204359)) (lf 51132458639373) (lf 3244301) (lf 112156629106740)) (node (node (lf 14429642899) (lf 134154512121912) (lf 14429642899) (lf 14429642899)) (lf 66526963769431) (lf 3178861) (lf 136352864600176)) (node (lf 1564815) (lf 1925227) (lf 117653516058640) (lf 16376127500)) (node (lf 68723839311901) (lf 8255266907) (lf 927825092565123096) (lf 122609640112210))) (node (node (node (lf 1188959098322862084) (lf 81370840236052) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1071978770998050958) (lf 3359023) (lf 100063074844726)) (node (node (lf 118757994471574) (lf 909834883042984004) (lf 118757994471574) (lf 118757994471574)) (lf 104575551798932480008470554) (lf 3506557) (lf 113257214640206)) (node (lf 10994736881380117200906) (lf 16040911055) (lf 113256140750864) (lf 14966030374)) (node (lf 1630403) (lf 140754468946164) (lf 1134992876326256668) (lf 16375447647))) (node (node (node (lf 3154255887) (lf 134150351552532) (lf 3154255887) (lf 3154255887)) (lf 120410953375891) (lf 3227973) (lf 963872581281824826)) (node (lf 33537050976269) (lf 6510321693) (lf 83570400100368) (lf 122605478772744)) (node (lf 33538930286613) (lf 16645005554) (lf 702645109048705048) (lf 16376389674)) (node (lf 127007486173319) (lf 2105567) (lf 927827291588378652) (lf 118753161838600))) (node (node (node (lf 1946329093) (lf 134152364851250) (lf 1946329093) (lf 1946329093)) (lf 103366625961301253300994070) (lf 3490139) (lf 119853210615872)) (node (lf 221199) (lf 1925351) (lf 112155286732816) (lf 122605478772748)) (node (lf 66524816023577) (lf 16577650871) (lf 819738702581776408) (lf 1004418178778546244)) (node (lf 8634058123378647646346) (lf 8658034801) (lf 1116992771199516724) (lf 3758440460)))) (node (node (node (node (lf 4630585349) (lf 111057654333452) (lf 4630585349) (lf 4630585349)) (lf 13758972100) (lf 3490073) (lf 117654187327540)) (node (node (lf 1253401) (lf 6980075576) (lf 1253401) (lf 1253401)) (lf 6510288921) (lf 3482023) (lf 927853679867445324)) (node (lf 6509830173) (lf 7315742763) (lf 138546787123216) (lf 1004418175557320724)) (node (lf 516151) (lf 16980599003) (lf 963853890657894424) (lf 118753631895640))) (node (node (node (lf 1006739467) (lf 891794094777925652) (lf 1006739467) (lf 1006739467)) (lf 5302231057) (lf 3227955) (lf 927841585239539766)) (node (node (lf 6107144219) (lf 107759388033092) (lf 6107144219) (lf 6107144219)) (lf 1126021967331868874) (lf 6442876963) (lf 1135020364117442638)) (node (lf 1466419) (lf 7718199347) (lf 117654187327504) (lf 16376127526)) (node (lf 11953940561512599404548) (lf 17181942004) (lf 837755300114546716) (lf 81367618715656))) (node (node (node (lf 1140957193) (lf 4026990630) (lf 1140957193) (lf 1140957193)) (lf 1089990970752647314) (lf 3293515) (lf 1116994970223247418)) (node (lf 85837127537679366701088780) (lf 1826911) (lf 837755296490422288) (lf 12818251784)) (node (lf 135252682399922) (lf 8121147479) (lf 819738698689445912) (lf 105015306715186)) (node (lf 13490503876) (lf 2056415) (lf 9298140883638609985564) (lf 16375021576))) (node (node (node (lf 10201768082) (lf 6979813432) (lf 10201768082) (lf 10201768082)) (lf 119311441748119) (lf 3408225) (lf 136347495825472)) (node (lf 1319067) (lf 133056612319426) (lf 6442876944) (lf 105015306240012)) (node (lf 104466155454618) (lf 13872528070710259286072) (lf 109961363849240) (lf 107759388057668)) (node (lf 59928551710789) (lf 8657838145) (lf 102262098051124) (lf 4026990604)))) (node (node (node (node (lf 2617319431) (lf 7248510988) (lf 2617319431) (lf 2617319431)) (lf 1695823) (lf 3359007) (lf 1135026961187029044)) (node (node (lf 84628054144109948558278664) (lf 16375414840) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136903762043033) (lf 3449251) (lf 981896875395989580)) (node (lf 4362346513) (lf 110016824881924623630630988) (lf 13422690320) (lf 122605479493652)) (node (lf 96718788228421268288241696) (lf 16846250171) (lf 1116976278525444120) (lf 14966161500))) (node (node (node (lf 5033517067) (lf 134150351192084) (lf 5033517067) (lf 5033517067)) (lf 7584096333) (lf 3375425) (lf 1116992771199991862)) (node (node (lf 12550643867) (lf 115455700992082) (lf 12550643867) (lf 12550643867)) (lf 9224371956382669815962) (lf 117660831187030) (lf 1135024762163822678)) (node (lf 133602945163411) (lf 16443662515) (lf 1135026961187029008) (lf 6375800874)) (node (lf 1630279) (lf 1007735) (lf 981870486714056732) (lf 3758440456))) (node (node (node (lf 10403094675) (lf 107756703383594) (lf 10403094675) (lf 10403094675)) (lf 6241804309) (lf 3424597) (lf 112156629106752)) (node (lf 87971467575444) (lf 778319) (lf 981870486713761808) (lf 14966030344)) (node (lf 31339772813337) (lf 16712130803) (lf 918817891967991832) (lf 12818645048)) (node (lf 99740291233317385855918146) (lf 2023615) (lf 7516618798) (lf 7248248840))) (node (node (node (lf 3691192343) (lf 107758314094648) (lf 3691192343) (lf 3691192343)) (lf 8191327264458147414166) (lf 3539297) (lf 113263120351310)) (node (lf 1826977) (lf 1892455) (lf 100059853537296) (lf 6375833612)) (node (lf 35738222026805) (lf 141303956283609) (lf 83570400428056) (lf 134155385471044)) (node (lf 59928551710733) (lf 3293443) (lf 113254932676660) (lf 6174474252))))) (node (node (node (node (node (lf 90119) (lf 6979813388) (lf 90119) (lf 90119)) (lf 6241755149) (lf 3326217) (lf 13422559284)) (node (node (lf 12282175639) (lf 115454895603768) (lf 12282175639) (lf 12282175639)) (lf 6510288983) (lf 3228009) (lf 119860190117978)) (node (lf 1237135) (lf 1621357445551800420) (lf 1116994970222805008) (lf 14966128652)) (node (lf 68723570860061) (lf 140754200461528) (lf 918817893310365720) (lf 134153975357514))) (node (node (node (lf 13745036271621) (lf 134150351044628) (lf 13745036271621) (lf 13745036271621)) (lf 131405532684431) (lf 3162411) (lf 138546787516468)) (node (node (lf 972865490711134356) (lf 7248511036) (lf 972865490711134356) (lf 972865490711134356)) (lf 136354006106264) (lf 3391869) (lf 1135019264605814860)) (node (lf 352291) (lf 13429788193594314358860) (lf 1117004865827602448) (lf 12818284582)) (node (lf 614467) (lf 14020102025499227422780) (lf 109961632186396) (lf 16375414879))) (node (node (node (lf 9887797112474236461066) (lf 1098997066267033620) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 1513271052682756112) (lf 3547567) (lf 1135009369000771642)) (node (lf 14698111115) (lf 6241869853) (lf 918817891967762448) (lf 136347495825504)) (node (lf 33538930286643) (lf 9224480056519836713138) (lf 138546787516432) (lf 12818645034)) (node (lf 127008023060679) (lf 2105595) (lf 109961632677916) (lf 134152364376072))) (node (node (node (lf 1220629) (lf 134152364425266) (lf 1220629) (lf 1220629)) (lf 1531274456344330260) (lf 3391835) (lf 113257214492736)) (node (lf 270363) (lf 876645) (lf 102258474123280) (lf 16376127496)) (node (lf 35737953542169) (lf 16577880247) (lf 819738699360550936) (lf 14966128700)) (node (lf 129207314784459) (lf 8658067569) (lf 963870381587218484) (lf 81371108376588)))) (node (node (node (node (lf 1204363) (lf 107759387836428) (lf 1204363) (lf 1204363)) (lf 59928551661581) (lf 3293453) (lf 112157702848564)) (node (node (lf 12282159239) (lf 118753430536248) (lf 12282159239) (lf 12282159239)) (lf 53332287348761) (lf 3195245) (lf 138551887888496)) (node (lf 8191210140627507527822) (lf 7449976939) (lf 6442975248) (lf 16375341068)) (node (lf 68723570810909) (lf 8255135803) (lf 927825093638864920) (lf 122609640210514))) (node (node (node (lf 1188963496369373188) (lf 81371108671508) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1071978770998018190) (lf 3440943) (lf 1116992771199598646)) (node (node (lf 118757994471572) (lf 909834884116725828) (lf 118757994471572) (lf 118757994471572)) (lf 104576584825608357357961242) (lf 3383707) (lf 1117005965339394126)) (node (lf 11142328850567594852366) (lf 70926084186217) (lf 113257214492688) (lf 12818645030)) (node (lf 1663171) (lf 140754468946164) (lf 819740898383806492) (lf 16376389740))) (node (node (node (lf 13892706443) (lf 134150351585300) (lf 13892706443) (lf 13892706443)) (lf 1089990970954113218) (lf 3342661) (lf 9298140900131284402234)) (node (lf 51129237020685) (lf 68725987057693) (lf 1116976278524854288) (lf 12818104328)) (node (lf 1387141674337476628) (lf 16913441010) (lf 900805697581842456) (lf 97862910705714)) (node (lf 7896134315035445444742) (lf 2105535) (lf 927827292662120476) (lf 6174474248))) (node (node (node (lf 3557007381) (lf 107756703416376) (lf 3557007381) (lf 3557007381)) (lf 103367511432038939215151126) (lf 3539291) (lf 7516979264)) (node (lf 188431) (lf 1990887) (lf 113254932578320) (lf 12818104332)) (node (lf 1531963) (lf 2039929) (lf 9150404799263056248856) (lf 107758515617860)) (node (lf 8634058124478159274122) (lf 8658034785) (lf 102258876825652) (lf 6979665932)))) (node (node (node (node (lf 1409392645) (lf 111057922768908) (lf 1409392645) (lf 1409392645)) (lf 1679562) (lf 3391773) (lf 117655261069364)) (node (node (lf 31337759285257) (lf 7248511032) (lf 31337759285257) (lf 31337759285257)) (lf 8120901657) (lf 3252619) (lf 927853680941187148)) (node (lf 2214797329) (lf 7181262891) (lf 112163608428560) (lf 105013293416468)) (node (lf 516143) (lf 16980598971) (lf 9150548914451132366872) (lf 134155385634904))) (node (node (node (lf 1812045835) (lf 972858889278554132) (lf 1812045835) (lf 1812045835)) (lf 7584096335) (lf 3424565) (lf 963870382258569270)) (node (node (lf 6107389979) (lf 134153572778052) (lf 6107389979) (lf 6107389979)) (lf 999919527894007962) (lf 6442999860) (lf 981902372954128470)) (node (lf 32439284441139) (lf 16577896691) (lf 117655261069328) (lf 16375341094)) (node (lf 112163609419970) (lf 1056891) (lf 9150422815860589019164) (lf 81367887151112))) (node (node (node (lf 1204243) (lf 6174474278) (lf 1204243) (lf 1204243)) (lf 6241853523) (lf 3178833) (lf 13422690368)) (node (lf 85837127663781805736280084) (lf 794719) (lf 85766202163216) (lf 12818284552)) (node (lf 1107989974220161174) (lf 8121147447) (lf 837753097467363352) (lf 122607492759602)) (node (lf 14497161414) (lf 2056383) (lf 85769423945756) (lf 118753161871368))) (node (node (node (lf 10470203538) (lf 7248248888) (lf 10470203538) (lf 10470203538)) (lf 135804250415303) (lf 3440993) (lf 112163608592460)) (node (lf 1319063) (lf 7315726437) (lf 7516618768) (lf 122607492284428)) (node (lf 137451705688242) (lf 13872496543862660726840) (lf 918817891968090136) (lf 122608700719172)) (node (lf 42336231399437) (lf 17249050873) (lf 1135009369000722484) (lf 107756703383564)))) (node (node (node (node (lf 4764803079) (lf 16375414796) (lf 4764803079) (lf 4764803079)) (lf 5302214727) (lf 3490079) (lf 7516979252)) (node (node (lf 84628054252200188107210772) (lf 16375447608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136903761928345) (lf 3506553) (lf 981896876469731404)) (node (lf 6509830161) (lf 13429788193594314408036) (lf 927853678659469328) (lf 134155385077780)) (node (lf 11806492703664705601568) (lf 16846119099) (lf 1116976278525575192) (lf 16375341148))) (node (node (node (lf 13624369291) (lf 882786897804951572) (lf 13624369291) (lf 13624369291)) (lf 6510190609) (lf 3408193) (lf 109963645550650)) (node (node (lf 14698127515) (lf 16375447656) (lf 14698127515) (lf 14698127515)) (lf 6510321755) (lf 702645106632753168) (lf 119854284406874)) (node (lf 102266796662930) (lf 16577880243) (lf 7516979216) (lf 107764957872170)) (node (lf 12027736546106338197510) (lf 1007727) (lf 85768349941788) (lf 4026875912))) (node (node (node (lf 12013707411) (lf 6979780650) (lf 12013707411) (lf 12013707411)) (lf 5570600981) (lf 3490133) (lf 112157702848576)) (node (lf 87971467575444) (lf 1827035) (lf 85768349646864) (lf 12818645000)) (node (lf 66524279136309) (lf 16712130791) (lf 927825091356950552) (lf 12818677816)) (node (lf 99740291179273090748661770) (lf 1958079) (lf 136347495825454) (lf 118754235842568))) (node (node (node (lf 5838675991) (lf 107759119401016) (lf 5838675991) (lf 5838675991)) (lf 9076798002144061571222) (lf 3162467) (lf 117661166731350)) (node (lf 1269911) (lf 7047274567) (lf 100063074762768) (lf 14965768204)) (node (lf 35738222026781) (lf 1153058410315284696) (lf 1116976278525181976) (lf 1004418178912763974)) (node (lf 6241755205) (lf 3318163) (lf 6442975284) (lf 6979780620))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7248248844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7315496973) (lf 3178765) (lf 13422690356)) (node (node (lf 14429659287) (lf 115455700910136) (lf 14429659287) (lf 14429659287)) (lf 8120901719) (lf 3309929) (lf 13422690400)) (node (lf 1564823) (lf 1621361843598311524) (lf 112155286831120) (lf 12818677772)) (node (lf 35738221977629) (lf 8389615707) (lf 918817894384107544) (lf 134155385520202))) (node (node (node (lf 9739988966106397196292) (lf 81367887446036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1071978770998051014) (lf 3244331) (lf 109963377115190)) (node (node (lf 972865490711134356) (lf 16375316540) (lf 972865490711134356) (lf 972865490711134356)) (lf 51133398278219) (lf 3416479) (lf 963883576398102606)) (node (lf 417827) (lf 7584210991) (lf 963883575726948368) (lf 107764957872166)) (node (lf 680003) (lf 14020088513050138345532) (lf 85768349843484) (lf 16376389736))) (node (node (node (lf 9887797112474035109892) (lf 81370840530964) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1728595) (lf 3178821) (lf 109963645943866)) (node (lf 14698373275) (lf 68725718605853) (lf 927825091356721168) (lf 138546787516512)) (node (lf 31339638579221) (lf 139104933028083) (lf 702645108243398680) (lf 12818677802)) (node (lf 127008023109831) (lf 2105591) (lf 1135017067730141212) (lf 4026990600))) (node (node (node (lf 1946361877) (lf 134152364458034) (lf 1946361877) (lf 1946361877)) (lf 1531274456746983444) (lf 3440987) (lf 1117005965339246656)) (node (lf 778273) (lf 876647) (lf 4295393296) (lf 16375341064)) (node (lf 66524816023605) (lf 16577781975) (lf 900819991233216536) (lf 12818677820)) (node (lf 129207314800843) (lf 8658067553) (lf 100062001020980) (lf 134150350864396)))) (node (node (node (node (lf 106662426919046) (lf 108858631045132) (lf 106662426919046) (lf 106662426919046)) (lf 59929625468941) (lf 3326221) (lf 113256140750900)) (node (node (lf 14429642887) (lf 118754235842616) (lf 14429642887) (lf 14429642887)) (lf 66526426882073) (lf 3244397) (lf 7896134317226884448332)) (node (lf 2214830097) (lf 8255283307) (lf 7516717072) (lf 105013292875796)) (node (lf 532543) (lf 16980599027) (lf 9150512885654113337368) (lf 122609640243282))) (node (node (node (lf 1188963496839159814) (lf 134150351159316) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 6510207053) (lf 3457327) (lf 109963377508406)) (node (node (lf 1946378259) (lf 945863680867319876) (lf 1946378259) (lf 1946378259)) (lf 104576584825608357357895706) (lf 3506559) (lf 1135020364117311566)) (node (lf 11142328850567594819598) (lf 7584194665) (lf 1117005965339246608) (lf 12818677798)) (node (lf 1728707) (lf 17181942010) (lf 837755296893321244) (lf 3758194696))) (node (node (node (lf 13892706439) (lf 3758440486) (lf 13892706439) (lf 13892706439)) (lf 981902380672499858) (lf 3293511) (lf 1116994970223116346)) (node (lf 51131384569877) (lf 6241755165) (lf 1134990677302771728) (lf 12818137096)) (node (lf 31339772796967) (lf 16913465589) (lf 702645111196188696) (lf 882810542271004722)) (node (lf 8486466157489704943750) (lf 2056439) (lf 963856088607408156) (lf 6979780616))) (node (node (node (lf 86321931657363) (lf 118753161871416) (lf 86321931657363) (lf 86321931657363)) (lf 103367511432038939215052822) (lf 3318163) (lf 136347495694400)) (node (lf 778263) (lf 1990891) (lf 117653515960336) (lf 12818137100)) (node (lf 33539064487979) (lf 66527500640313) (lf 837753097870065688) (lf 122608700588100)) (node (lf 1679437) (lf 8658034753) (lf 109963645501492) (lf 97863514603532)))) (node (node (node (node (lf 4630618117) (lf 115455700910092) (lf 4630618117) (lf 4630618117)) (lf 13758972100) (lf 3490077) (lf 119853210615860)) (node (node (lf 31338296188937) (lf 16375316536) (lf 31338296188937) (lf 31338296188937)) (lf 136903762043081) (lf 3375481) (lf 963882476886474828)) (node (lf 4362346521) (lf 137454927306954) (lf 113263120072720) (lf 81370840555540)) (node (lf 1564859) (lf 16846315739) (lf 981868288093667352) (lf 14966128732))) (node (node (node (lf 2885787659) (lf 81370840268820) (lf 2885787659) (lf 2885787659)) (lf 6510206993) (lf 3359035) (lf 981884780768084022)) (node (node (lf 10537361555) (lf 134153572810820) (lf 10537361555) (lf 10537361555)) (lf 1126021967331868826) (lf 112163609403468) (lf 117655261151318)) (node (lf 92487031301390908245950482) (lf 16846332147) (lf 119853210615824) (lf 16376389670)) (node (lf 13423386818) (lf 1056887) (lf 9297996768450533867548) (lf 134150350864392))) (node (node (node (lf 5570453523) (lf 16375021606) (lf 5570453523) (lf 5570453523)) (lf 5973368901) (lf 3211601) (lf 136352864600128)) (node (lf 85837127663780156267462668) (lf 778331) (lf 927827290380009488) (lf 6375833608)) (node (lf 135252682399894) (lf 7986798679) (lf 83567179104280) (lf 12818284600)) (node (lf 14497161412) (lf 2023663) (lf 1134992876326617116) (lf 6174507016))) (node (node (node (lf 10470228117) (lf 16375054392) (lf 10470228117) (lf 10470228117)) (lf 135804116164807) (lf 3490145) (lf 112163608723532)) (node (lf 1319055) (lf 7047258181) (lf 136347495333904) (lf 12818251788)) (node (lf 1126004372998078618) (lf 13872528070709319761976) (lf 927825091357048856) (lf 134153573490756)) (node (lf 59929625469003) (lf 3219847) (lf 13422297140) (lf 108856349229068)))) (node (node (node (node (lf 4765048839) (lf 81367618863124) (lf 4765048839) (lf 4765048839)) (lf 131405532717255) (lf 3162407) (lf 136347495694388)) (node (node (lf 119307280507029) (lf 107759119401020) (lf 119307280507029) (lf 119307280507029)) (lf 136354006221000) (lf 3539321) (lf 112157703012428)) (node (lf 6510092321) (lf 13429734148749317144652) (lf 963882476215304208) (lf 12818137126)) (node (lf 11806492703664705568800) (lf 2072701) (lf 819740897712701468) (lf 16376389724))) (node (node (node (lf 111061010333835) (lf 1098986071150592020) (lf 111061010333835) (lf 111061010333835)) (lf 7583932433) (lf 3440961) (lf 102261024358458)) (node (lf 12550627475) (lf 68725987057755) (lf 83566373568528) (lf 1117012562409160794)) (node (lf 133053390700723) (lf 16846315731) (lf 136347495694352) (lf 122608700391466)) (node (lf 118211393167559) (lf 974959) (lf 85769423683612) (lf 118753161723912))) (node (node (node (lf 14161191059) (lf 7248216106) (lf 14161191059) (lf 14161191059)) (lf 6241689621) (lf 3359063) (lf 1117004865827602496)) (node (lf 10738704538) (lf 1827031) (lf 85769423388688) (lf 14966128648)) (node (lf 35737953558553) (lf 16712130775) (lf 83569326587928) (lf 107764957872188)) (node (lf 120410416455883) (lf 9445859000902036996286) (lf 837769590141796404) (lf 81367618715660))) (node (node (node (lf 5838921751) (lf 107759387836472) (lf 5838921751) (lf 5838921751)) (lf 9076798002144061472918) (lf 3228003) (lf 117661166862422)) (node (lf 1269903) (lf 7047274535) (lf 1116992771199516688) (lf 118753631862796)) (node (lf 68723839311931) (lf 140754200477940) (lf 1134990677303099416) (lf 134155385487430)) (node (lf 7315497029) (lf 3211529) (lf 7516717108) (lf 7248216076))))))
set_option maxRecDepth 524288 in
private def p12644 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb54282811d048219cc2ee86530d860674025838d016a01e421d44b18962144429f85430a0a08ec11a85250a5e0ec410a88c903c2038c461815709ff056427f4505926a14440bd89330a0924d6120867302f6194c499c3b101762024498c33b069524be00d8128811302240a8413d80ba04f2496c09104fd10de043827e87f7077c1e283c90572064607f822a82e3021c23f4079886e01e40b881350c7501e60c8843707f605c403c813302a924ae07f82b89253103c226492787ee1122492c2930a39248e208843f033d22fe1c988be9243070c114491f85de0d2a48ec12101bd02e62318472816f02dc05c800e90230ce440842098176082248dc3c7079e0eba248c40f0921188e1b183de867b0cf41ef42c783160b1a1c4c1850711120e16f84828c3f0e4c05e88be89ef188c27b861e891b0fdc24644f7848213da48ac105014524162be815692030e7415d48fb86b201fc137438987120b341f3847308ca0e9247bc08502a923ae07b8105014923660428156858f0fa40ce42af81660b1c1c382ae917f077c15c45e183c600fa257c1df018e0e7415c44ad837e08a2253c1bf045a0f5c13f44a587e60672209c4130881128e059838709430924156449b870e0ab224ac1050155124e03e809c878703c41e1447f837e09fa23ec3e7059a0b8a23cc0610686050a237c00b00e904ee0cc813a88d7068446c444585ae24121fec3ed11ed07ee16b891483bb07ec47d403b80760ff20cac1950bc106960d088ea833f063c0cf412d832a04b2094c123025104be0ca812e827306940ee4131832a04c2093c127027106f60c788be8337063c0cd41b3834206ca0d1c1a303790aae16b82aa855f0b5c15742a985ae0aa2221c445088503c623c80f088bb11e422e441788f2105a21cc47908d5104e23c8412881f10e4207440588721012003c46f000d1036237840c885f124c217445b8936116a21ac49b0869118624d846088cb129c2524463894e119222cc4a708b10fee25683fa88bf12b42314457895a117a21bc4ad086d102e24a840a883b128c22b441b8942106a1e1c4af07850ba623f82e8883711f417440f1883a03c21fdc41b01e1001e1fd800687f30fe400341eb843207aa0b8c19102e10ab616b82ac84d30b64134426d85b209b2135c2d904d509be16c826e83b706940ed42e385aa0b8a28ec11f0a390c8616e832091fb0b7c47e4809832e202247cc1af120123761f988dc862b0c5447c42b385ba0aca0dac1a9036907b60d681ec83d306b40f4422985c208a2113c2e1044d08b6170822c82a706640a941578332055a126c1af049905ce0cb8172849f06bc127428185be0a0213fc2df04fd09f616f827c82a306640a84155833205520e7c1ab039d07360d581cc83d706b40f54253835e094a13cc2df04f109ee16f827a85770b7415d42b785ba0ada15ac2dd05690ae616e82b8902b06bc40a48d38332234a48cc09d08ea104624d8410922f06641b0808502a9147616a83f305c511ee11d851c84a306bc128441987da0a44165890d022611ec06a84450831241e08f8906922b02d41c682490559244e16f829e92230a5414882870b21243e0cc808502a1126623a849b0931243616a811305960b8a485c3c712130f3c1d5425186860184128490785aa0fcc17188e3033924160598249055505de0cb8176920703cc07e80a29203017c129481585ba0b7c1264137824e04da408c1af00be0942404c39502ed18060d782508bd7121c201c46f08051786025812e82f3065c0bc4209832e0e540bc41f78176037a0f9c2f7060d04ae0928037025507c610481f1101607cc40d41f1841207dc0f8880c83ef07dc104c8151022082440445638aca154e2a985630bc205ac2f5456382be058c30045538aca158c2a981610aad23fe1e783c5070523f6043827c87fb069418a83fd11f123ee0fc81f5116505d60cb8337067605d247cc125007604aa47bc29105c523d61938195009604b2479c1a103fe0be40d948f1806e2382477c8e707ea0f7a056c1ab05c20b7c0e740a9815203d405648ed870a112246ec18f11b923ae00981b28277003c2be813b02a9147612082350a3910ae256842a882b129c20a48e9810e02aa473c391071e0bca472c393075d238e220847788f211da46ec11f033d038e19a82f306ba0d2a070c0e101e6038a1ffc2e911ba0c8a1c2c4a307fd0e061c283c707012386008820700a6010a46fc2e911bb122c250847c91b70c4c18f48d983660c8c46bc44b091f125424748d5865e0c12469c36b01220552466c32f063d0c96209847909390c861c982b685cb0c9417283208767016c02c810c87630ec41e283b284570b84115444f884611bc2274425864623342124451894211420dcc1a9037123462508424919f003403a4483810e04321fbc3f7090506de0d481b687fb07741fe8428919b1284245442189461082229c05d00e90ff61fe8452883f128420f44338866109e24a84269197017c03a462d8116023c007457d811a0224007408381060204007456d872602f415b419d831e06720a0c05d028115962b6857d02d205742b2457d8ada18b40ad857c8adb059c0ac81650ad916561498291050a1652464c0f501fa037a463c121010a02aa462c0f701fe037a461c873065e21d228ac67504821452460c687047a146a45fc11f0335) (q (ReplayFast.packedGroup 6 0xc941b9407f80fe09b2240c06700d216a2235c3e705920b8a231c24904d9115e14a868a888b022c12940e58742225a022c18700890366048815681af118c21e40b181ae039406c40078162001a20dc61109ea08dc30e440d89f6057427343ff8af605a4339422f8a5a14f411785228787199411b866c837b0d54170404986aa01ec1e140458a3a238c0de40038092000c02243fd802600ac0d2c8ed03490bc639381b282770bc409d43d985f211aa170c3e305c10f2e008871e83f324440fc43b385ea17aa1bec2c509450cc61628444865302340ab42c782220b1a0dec3f303790c6e16e856c86170bdc0d24307876601d217ec2bd12490bee0f1804d04510ba61b5892c85c30a441fe42c1817a0ada0a1c33d0285027608b809c854f0b5416c86b884ab095403680670aad09562a580690b4508760bd817d0b4d07e62ca859b0b2a0a2435c41f586520bca0f9c3f506f907a60b0815f0b35069e14e834a82f3150c22b849682db123c18d410983a206da056c3d307960ebc05681090e021c241d086fc821305b405683d3021203ec08183d905ba1c040bc86f101be1bf4160816f0dea055c09e416d815a1baa095c4dd09ae08d426f40ad815a1c7426c812b015a1cbc38986cb065e014c15340ad825602b40fa4125924e07ca056c16d015a1d0c39f873304b21d02056c313024a05b426c82f50e6602b40f4876b0ef6069c10e83310e4907a626c8733015a0c4c17a81a1002e08340f481f90662087412c8790843b22ac1a640ad89b20b7417082fb05fe0bf439b88ab069a0bbc0f68009015a1ca20fcc20d002e0684189812505d20ffc20582d10bdd07a609284d905ba0b840fc879f11560d3419882ef05d207b4205853482db05b426c82f50e961cdc189832f0e420bfc10e416d821203ec16e82e102d904ae0fa84d9021203ec16e82e10e3604ac17b87750f5a05b60db88ab069a0d3c17781ed001a01cc14e80aa825713640fa871b0e661e3c3a4816d05ba0b8412a81e9061606e43ba80170256111c10081b282570494095425584aa07bc26c81f50e361ccc3c78749024a05b416e82e1060e1204243840d02560c2c20d4535801a17bc0648074860f05b41e983cb060e0db43d683af069d106e2f781ed0192233a0b6c2ff0e6104ae0d388d1083604ac199816d0eaa1b7c3d642a785be0b7415345299252011a26dc2f511a90a9e29c82490a69095600886e2843b12341824213823e0fcc0cf88e30a3903e600d80110366113420280f883eb07d438e81f505ba0b8410982a70e661e1c12a85c903a2136c3be86d9043a014c29582bd0a51136e0fa8213054e1e1c12a84db0b930f2c1ec837f1225136e0e8877f09b61ba212ac7330f2a09543c842a783ea1ccc3c8821303ea09643bd421383ea1e7a0fcc2ff0e5507d626c87050eca07e43b7821303ea1cbc3c582dd05c20a9c124869b0d2208d434e42a785be0b8434b868f046a1a620fcc765007207e410982a705ee005c0d9844d081e011c16e82c505961a6a153c1f90e5e03ec08182dd0ed60a9c34d82cb01be17223b2c72f0f021e0c12c87688e0b08540dc46df8676149e02e814289b313643cb44db80a6087429344d98f4e1b7c3b2872f0f1a0b7c07d810305ba1c1406f805301a2136412484da8347007c18081a28a4f0b7c16e82e10a4e092429448ab87a620561e583ae8eef0174039473d81f6040c06f440188161002399c2df05ba093a397c3391029093e02f824e8e5b0e74063817887fb0b5416483fd09320dca393c92706091c9646f87208e470e4c1594721840e233238fc20700a60122387c00511c11bb617f892e8bbb0dac2ee40c3818605ca0cdc3ef033619341b946cd829e1d72326c443093d0b063268651058216da361c3ef0c030dcc24f8443033d04ce0cb81990d85040609981008bd70bf446a4555805617ac18244298d6210a420685ee88930ce4300442582de1cf21fbc013089a112420283f7005a058c0f94325864a0272005c00b00e504060cb81990eee1b0c3a740f980a600aa051c0a30d9a004437640a3884a1c3c392871f020e065c07c81010d9a028c39180950aae15540be80db0a8d1c7e0cb819902921ccc39086c3867604fa2fac17d0be9109639986c30e5e1c9c212871f01921bb42f7c037008d10960cc8197027a1c8408380f900ee109439180ab053a1c9438f816f028a17ba212c72f0e4e06640cb813d0e420d3c38f872f06260e7c376872d0e4a0bd421286b08e4f07bc0dc8727041a1bb2361c72f080e234437687250332065c09e87210e3e1ac60b786a3862604aa2d5c23b047e13ca2d0c5a30b4205fc2d546a180be01ca329c5e30ab2057c2fb464f867223e231ec63d0bee05fc2f7463d8306062431e45178c9e145c33c82390a31145e12082350a2d193e28d867b046e1a1a19ec3410679178607e82ba814b021c05245dd81220a022a1c35306e514fe0f881dd1156083445c452f832e02ec0864525817605e20f2c0bd03ca0ae2282c2c90526241a258c4b10d8a150c11b86b0896312c412082390d5912c629f82350a5d129602685e0871b047c252407980f213da05ac0b50a7e150c11d8524816b02d411e82410d4502d6362823f0d4101e625883b111920d2c0ba838f06720cec19a83af02aa0f841e5856d00f219bc362864f0c7205ec0ac88c280f3) (ReplayFast.packedGroup 6 0x2941e483c5078e0b6416a813503be0adc16080fd044206d413e81e70b9e0b3c3c4825703721db20dac221014a0f141e481db067204d40ef82b701fe08b40da82ba844302941e283c903b60ce409a81df056e03fc11682d905aa1a5c0df8674836b07440da419185aa1b6209ac227044208aa083c2b5045903760df86e2814b03741b680a503b60b5c16c82d50d6a041c09a85cf043e0d2209ac2d905aa1aec16882d905aa1aec16b86b50d6e04d418c8696826b077c0c883390691031e063867904a204d2083c0a505ae0b5416c88e50d69037616c80a505aa03742e78613020e14cc36b80530df504d61ce8176820f061c33440dd814a0b6416a81db05ae1ad415381070b22048406e86bb017a184c1a682d905aa0cec19b891702ee18d43258183026a1d320d7c3390699037605e831b10220372083c0a5054e0b5c16a82d90d6a076c08385cf0c2601a411186bb063620440d74223873e0b6416a80a503b6041c2e782d70d6a0d3410fc33706720b02083c2d905aa041c33441af85b20b5425d82d70d6a0b4c1c9868f067a18d40ad8710820f019c064809305b20b54309807702ca1c42052c107020a06bc05282d705aa1afc34181e986be0a5c23f40a5835e0b5c16a8683037e029414181d4814b0b5416b81db020e06bc34181bf01ee07a414c86e30c9e02920f4c1db05ae039c16a821f0c6e07a4335421f86da0ddc2ee41e78f26081437f41af835e041c10f8223044e079c0d6836702160b4c0ed868905e5089633a8519047e1a1a111c3cf04ee088210fc10b020a0b4c1ef821f0356071c1cb421f85020ac411341af820e089411182b2820f076c35e81af020e06fc114822d035a079c3748640820f09cc0d782d5020e0c441154107835e041c13986b904e2087a35cc2d504520c460ef867484e71b2c0f781af020e09cc188421f843e0642139c1bf045208b40d681db04e61ae419c81f484e70e4c07e8273056d1b2e08381db0d960a5c1a742bb85761db40ff87988d9707bc188c1b505aa0c4434342bb83fa080c3b941af835e0aec11441af835e06b436581bf03ea08b235ec32b038e08b20d7c10703b60f0416b80e707720b5419c868305060a6414b81bf0b2e1afc2ee86bd0c6e058c1b9849f0886082c335410783b60b5c16a81070dd606bc19c86e30de306fc34146eb820e08b415dc1bf0d95041e0ed82d3057608ac11681ad03ce071c179868906720cd4083827c8dd30ce417943118dd20c443b946e983fe0cbc3b842bb83b60aec19c81af87ae06bc0fa42bb87ae0aec371444587920f1c22246e7837e05c41eb82268db31a5c36c85328d37030400745e18d361a4a15dc3d1043e178413e422181fe088415d46e384f609e408283d704590ad608282808567089c11483d11255064615982b507a2064233cc0c712010e6616d82d50cf10e5e1cb839905e50c6618c87988db308fc35b46cb85ae0b5434146b987ae087c140469d82c6234c31b469b8d5608fc295445583de06e2188c1fd0f31090e029869083b71e9434e869b0f0a076c22a82db05aa1eac197824283b70b6c16b845103b60c443d5469b8d361de40dc86b903be0b6c16a87ab0f4a0cbc35546b98f560b5c16a87a5065e1af234ec79d04061eaa34dc6e700261a6c34e802b00361cd234ec405089a23cc3d5469b80a61c3209bc333026d0c261b783088d23004401543f785fe006c22383f7083e24ba307c2410472183a347c34703e90cf60cc836107bd04fe19e813e8d130cdc19a83de8d030d7c222c1bf08fe0414116441386a61b0a1c7c413041509fe1c9838f079e0a5c22281c511cd07ce1728491000500c61a381f2805f0d7c13f400180620004017467d919209fa324c63d0c91067608d819c8c9319640bd86488253046c094466d9162096c45745bb85960af42dd45b787d616da06cc36b01b107961cc81e486870d0c34482850d01199633281ff040e1fd2332c87f04021ffa326c3ed05c50d0e14883428c8706fc174464187a20f5c14080fd056d164e14285928c6301f4135460185fe136a29fc88104ba222a1a1c2870cf901861a180608a6b0a6447443ef82c614d21bac11702d6082a094c3ef0252067a105c3f1033d026e08b809a83d30fbc1b6835503d218020f8c35304d107760f8853f03ba083c10588ac825319341ba401f803e04a22f5c1890bd5170e1e883c9075d108e0c081830b8508ce11986aa800f001c21145eb83061902283c5070a1d05c614c81708a0f08ec28345118bd615ca030c06104a513fe27f84cd899a14440b484c2899b05940b384cc89ff13dc273816b097d103627f840d0a2113fe27f816702c2138a27fc4ff09ed1846120823d0cb907260e480208387070c01045eb82d217da2f2c1810c85172613881d282fb05f42ff8641030216fa2dbc3ed07de19b22dac6550d1605ac2c043ff858a19aa194c3ff0bfd05260a4886482770ca409d459582f6061c0c485b68adb05ac0b385588aaf059c318454f86a6179229ec18702f616d20bec53d0b5205f42f9453d830e05ec2d94437853210da29cc54f00da157a20cc067083101160b380448a6b01ec1aa83248a5b059427b44d780f60eda251c11905c107d619581f4835f06bc0d58278876f0a4c08c8067123224321bbc33906950dd61bb83b706e9125e08984d4888b09fc2228278864b))) (q (ReplayFast.packedGroup 6 0xb0c0ee428781ee125208bc117050d104e089847c86b30fb41ac4287850e104a210c1650b050f061e081590aad0d861b084210abe05642b4442182be05942f3421d8ca605640b285668303108410e85fd030218fa10ec21d030e17c2210c5bd043a16c213bc5e509ed044608885ec8387070c13b438b8b4a17dc0c5860886bf0d7c13c41e583ca0e2a01fc0fd007e0c921f3c2bd0ba50f7e43a87f3041a21b21eac021016d0d9e1b288f6862f0f3c18b836486c317f41b0857883cb07941b382f2874f0e9c33743d389ce12fc0af84e286bb0af41ae436586d20d9417943c588f608f411743c18c4e057432b43b981320ee20b6c16d09090eee27e815f0a1d0ee604a8834876b0f3c1e2837e87570484241426b871e0bca134c01b05fe1552086c0b7021903a623a847108c2117c134826b077603a415643a9875212fc03684bc8753019c03484d0874f057431443a582c213da1cec3a105c90ae60d482b8817f02fc007439b81ee24521ccc23509910e5e48780d904a105c60068072827f204419c81708117022c09f42d781160b5a0a1c08b02850e3e0458688860f022c183433581160cd21c5c08b07bd0436045810c817b02f448e437d8526184a1bdc291050e184a1b9c2ed06950b7626081590985022e16e808a86c3056c31442dd87a6205439e82dd05c60d8415e82c30bad0d8616e82e30ba60b242e8435d859214ea1adc69304721a7a09ac1350cbe15d40b485f886b30a4448642d185a20e920eec4ab087212a423081dc86930e4c1d5433f8242240c06d433d809e003a0d4c1a9072d01c60d48070816f06a405b427f835209fa19bc1a9120907d60d481f4866b06a447740e38352038a199c1a911cd0c960d4857c810706a40414323835218b2007c1a9001d0bce0d482f2833b0a8c0ea419387d20672018c35b006101260c9804882770d9409d41c382f6108a078c04f038500be01780f08633005c2f74315852211aa0cec17f03390c461d483b5074d097612f825d11090bc61ae830285d30c4c00983d885c70b1416882cb0d8104460c28602821f044c088810f0a190b7e08b838f013901fe1ac807e84c7019413141ad86c2055a0d5c3e705c506a60d681a90356074a016c013005906b60d682df096d0776124826d01d2126a0b1c35502c506b60d481ad03b9058e0b184a280ff092403f42df835206b410840578666015a16dc0fd014d049e1b081528203053c08084310842007a02bc05702de049c219831485ab02ec0b942d385aa0b4a0d2c3f7061500b60d2802c803f0c0400f42cd92120dfa05cc2cd02260f9c142837d01720b8a13dc087053209ea16cc8bb04ba211a126c33f04990b5e090852e85ab062c0f342d383ce16542fa42cf905621f412e888683db1e841068702807b00f40f642c189021544036856085770d8413cc3f5070509ce139827902be056c2ff42b585261ada158c61d047a13d2153c57f030615ba13cc56102b215ea13bc18d0c8909ce2f4856b02ca18aa138c201002e06ca12bc1cf05d607b2125c2f705fe0bc2112c2370b19088e043835f053609f2092c125061508861cd8176843f0a74054420586c223620fec3d5079a0eba0f3c5a10b2a108c2d741e585be188a0edc2e304ce071622c8472836b0bb41a64139855a0aac1c58138832320b412e887e826f14fc4174135826a14b42c4413582ce05ac2ad4107822e248a081c20504062032080c057026d03160ff80c481f70be417b88bc81df0d840aa40e782021d3c0518759029e065c0cc80e70ebe05142ef40e7884a1d7a062c20103fa206a056c3130645022e04586da814b12442f7408b815a136407d81030f361d8406f8701065e032c02984de805f0b6c16a80a5026a172c017858b00ce01dc38b86ab065e1c62017c2db05aa029408382d90d4e00bc14b835f05ae1aa409a88fd049601d401782d905aa0b6c05286a7020e0a5c054402f85b20b5416d80a50d4e041c09a85cb03b60f0407380ef07721ab401780fd06960cec19c833504fa0a642c58191011500be16d82d5014a0b5c35484b905b21a9c0178107038a0e5c15b837703b501c6062869a805f029428b82d5014a0b6c09a85cb05b21a9c0ed83c101ce03bc1dc802f06720cd42ee843704f218cc2c5829703c900be16a80a505b604d42e582d90d4e076c0da8071010e00bc1a5407185b60b5416c86a705d218cc2e583c101ce03bc1dc858b00e207960f286ad0117019c14a832480e30b5416d82d90d4e0ba4319858b03ca172c017808b00ce01c438841e582be198a0dac2d905aa0b6c35383c101ce03bc1dc8283052e0a64356858b00ce0c940b180d90c6506460b188d30c6504d60ed80a505b60b5c16a86a905b21a9c09a85170972087c0f282f306ce071433e821f02e30a5c1a54135826a0b6c16a80a508aa1a4a09ac0a505b60b5410c85e0820f0e64052c135014a05c422282d5044a02941fd810682e3041c05283fb05b2064209ac1db014a0dec09a834a820f0b5416b80a5036a079c34182d705aa0b6435a83c9078e06fc0b881070b2e018434e41e7836a02941e082d701ce0ee416c82d50d6a1a0c222828306e6127c221819f0cd506d60da82d705b20b5435a41b5814a0f240ed82d705aa1afc1bd86810d0504d616a813505ae02941e383c903b60ce416c86b50de2041a09ac1db0672) (q (ReplayFast.packedGroup 6 0x19741f28660808f1edc4258125108a20bc1c080a906de02642c18125008e075a092c84b109a011c41f81ff0f6e0a0c41181158036004c17c830b05fe111c12583fd005a049420f832d022a0fbc37640478f6e213442587e7104a011c4208109065e0552023c01d008d0556422884b105e02a41c0836f013216720a4c32307c502360468150828303a40b9413f9236170c19a40e581ca21da074c19701e603fc05d830681c71b7c3bb8453015b04840fb4051884a214a024c28504920af4074851c807f00fc18b8156804f1004013404780a623c42008690806b21a43e2886b0fe22144019c01105ea014c1e44019806e109c205848f0d46011c0c280ac800b0bd4182848d11b5000e00c800300161992001c00b0032000c43f87ff002e0324002844d081e0c6442f40058032002c001887f08fe06ca001c0030032002c43e82f5073e03243fa885b08f200443e44003803211fc1cf80c900061ff400b847910b9000e00c847f073e000c3d782e90fd5000e1cf801707b20e7c06482e706260c3418787bb061609c4226844b000a00cc01a840f091e000c1728051065a0c2c223841f0e760494016884f00921bb2018c149105d006600c856307ea0b3400c856307ea00c41c883ae8063002c10c80190ac60d1c01883d101c609e4179827306060d840e3847a806300640188562803308241d8807900320a8c46986df01c101e646481ac80630fd41d740198576002c0eb838a801703841d888c903fa246c0db85c3001604fc0e882810606087419a81210339002e464800b024202aa005c3b1037223140a088c9123606dc350831b04fa05c400582150b8623240fe891b03de01941cf80c903aa06ec12b821b01fa00c41c781f907c201e40aa856311221fe400c80110f861f543ee832f05ca122c46886b10f7d006600c87d50f8610a43df401980a60f2c27f8409070a10740158001048a00640bc82df0a15050619d81410eed0cae195865a84d70dcc13544798bde1244056444f81661282218c687042619521f3c5bb07cd0f261978268875b0a8c2e482a485a70b4c1e483d10759109600d87c682db0bd4197816d07650ffe43d825d1051081606c8205053d0f9e1ff85bc87c7079414043c381f622d417a88b6874b05640b3863a84430e942f440f582ee088407a42d3875a1204251420b837e082a119c2d30786090411943d589ce084c279425b84b621e21e2c29d069d0e8e1e384aa81870f8c1d140bf82e6030c05f43bb889e0a4c0c4437d88f21884161861682d70eec265411782d6045a027c04f12410d761f38430852b0a54258435b89a616cc12085b0825710941be824102550b5e05b80de8283149c0a0808505ad09c600b852904e107961e381e4838714f40e14135826a125411e84fe86571844283428f823a125a115c1bf03cd051e0a38876844f17fc0b585608307060c12085ea83830704195822683eb07d41154179851e0d4c03e817904dd0d5616481da84770d7411d40f581ea0bca169c2d30a1d0cf61aa854e852b0a4414a823085a708d428642a787aa003a13bc5a709a209042d4423b8a820b0c29b422f8952230411f823b0a31079e1ad83c5045d070e13b85c083130a9c0bd81890ae1044608881e705a6070a11ac23504821422088c2d30222079a119c2390cc508c61cc858b04721662117c2330a5608c4117404d809a0cf2255c3c9060512a628a8676893f181c27482410c09018646980610bb9023e0478516827b04f40a083410a4909361c9824c88fb032c40c4479857a0b2430d444f889e060e0c1818902f61942227c47d0bf910c62eb82c30ba10186030872d08f1007e227801e86fb109426e82390b9507961e783d707b6079215ac2b108610a3615a828d06fa09042af42b18b560ac21d3c4f70aba05ac2fd431f893e0c7a10ec21d01bd05861d384f70bfa05842f3437187da0dc20a3c83b028e219a251c33307590e9e1d3815902ce18e21eac08300410d961b288d887830b2c10942dd878213dc2f181610bed0a8616e83d2843b23141ea41c98ca608742b9815b0c4d071e0e081c705410396072889c811f023c0e44421823a06aa1c5c4a30ada108427b41c9809e07220c6c18d0715128e2888656893f235c0d9403f820a00fa24ac4950907127c2418578893f05a40b2866e892b13dc2fe816b0abd120e0b3859a89030f3c1814191832222221bdc37b09ed104e27b8291052a157a1c4c389082511fe17b82f91131082e0fa8226833f082c0cf85b70d890f9e17182c907cd11f62f8817f0c41063623e8659031a16e223ec189030e171a0c1c63f030619c2081c63d0c921822062c0c5020508ce11f82328207040c459820710151116222847d0a8208e4357447d846a0904298445981660aaa07ec1c103c20bca06dc0fd01b508961cc8241044911560d482b6862f0f5c18b44458a8a1b1c11b86b2851b13cc25f828d09dd0dfe1fa837e86b70d6c23d8523046e1a5220dc41b0c1e13b411a84f2887305ac296439989960e64263437d85120df2219c4c50b0e09042c244318c1a13ac120860a87431bdc106875c83e70e8406881f2839f0da41b5836503c2073a15ac2b50b26166215ac28905690d6e1ad8520868b08b41eb83d1068a07d2212c5cd09be08dc2ea442383ea08b207ac3cf07a20c0a06dc0f501b50b460c682d083bb) (ReplayFast.packedGroup 6 0x187c342405f85ba017c0908019010a0814053405f8b6a160422b805e812b00243464059848e1162014c1eb1001009e3ff832f0ff9006e11887f28023064419782ce800302dc3ec880500a606c443980110126026404a809709fe0004039805700ee0164077800b005205ac1f2835506c100463ec880500a60044454885910c6006c01388f0816f22a444f87d905f2216405b880480eb247c07d40298a02144c0af84ce802706dc0a78155024201d400680f301be0664111846f08a606e405080f7012608540ea88ff04ae004c1a3803701d2044445087d7114a228c401887105ea00a41978489061105560a780a10701053e0db821f036e015404e81b7053a0a1a0a5c1110001051e03b806703d905163438293086103a607481768287059c2c7413d82d20e9a041c0830b46151c0af859e8107020c2a581590a91020e0b2815b0b59019e29c806700d2169a031c2a70106018a091c2ef03c2082a08ac1fd03d904363e882030f99040614b864281f30a6c1af40f1810e07a2072c1bf01c3077c15940df8d42006446540d780ee0ea40f640d186ae0c0413740818102018a05ec6990a3e090434b40b7840203e2046c29904a1017611281a6802f005c40e405780ba01cc00c8074802f20143f687fd0fd202dc3f1801701c606e440b87ef028205140b7814f00ae04042ef8813101e02340e78152816f1ff4402814b00ca06cc07082768027004c21140318062051a002c2ff0009027e16380d7055d01be00c833e80ab006410f401d8bd6007201ec28b0a8612640e340198242015400c8035853a04fa010c90b06fd00762ff817f0be5006600e804d00320076037890f0412236200cc021069e2004010834f019200640dc81ef027a007443087d310ee043401a401d869e227200cc1210042006400e81d3007900761a780930a6a03640db82dd1106227440083c311021f4c00e80d0803300841a7806502420064043853511d209d4141815705ba06dc44e87d31136215c4408801041a045200cc09f007a00841a788c9003202ae0728444813f00f4047809f0032065a047c12100ab2324055403d853e0d0c463803c8043008448788d90286242a010c06f0042015414f808f0246145a047c29f011e02da02ac021024223a41a1803d85ba067a010c0f1013e048400c80bd0762247c462815501be008401e805503cd03c600581d6809b0584206401980de0134078801883d7215c0f587d28463214c43987c7006621d20f5c89d0066226a0b9c28903d500c602380308177149405d834102e5060e1cf8182839b0bc414d81cc845b08b4423883d04b2210a116c66d04be0b62112c2ef06760d9a0b0c16104820572110c29d03ad087619484390ac2059c2ce4217848212520aec2170c5617fc0ae8672842f0e94110405f854a067a00bc05f0672005a0d0c077034207b2108c07704aa07b2107c11f021e16f2104c3c7079e0f5c29280a2808f052c023419f8f96223c448832f0ff2014c446819f10dd07fe112823083fb0ffc12e825a83ef077c37341f58ac607b20f9c077000105b6189816c814b029446d41ed8fbe1ecc415882d00a6004419782f504d2207a0d2c2eb06c906860d081a50a9905a60b4866683d701f423141a981e60b6a0d2c06700da15620d0c06700d2169200bc34d002e01d20ccc2b7064206d40d44197883612c40b38232831b059c3614143801224c200bc34b00130fd4472800b0006170c1d7801702aa041c1c8800903d6072c10b81e6827f06dc099c219045d040e08182d50319048e02680e6821b0044214410b824223a2083c91b060606aa00bc017027d03ee00b826a81cf005c1d5408b802e022a051c0170285027600b830680ab0744108403785c60d7200cc01702420432009c0fd03e9000641b8839002620c43da801900020744419801d0766121c20182430fc1000641c832f104e1ed417a883507720c2424384030002014c3f04019802606dc41840138f6a004c41c88f3106e20841fb8826802f00640db80168057041c04e40198032028c0cb87070e060bfc17a832f09b6121424786ef0626236c37c831d0bd60ac200cc01900a600640518011003600ac2028489006e005c1ee810b079a06641ed8055081a0e0c0e8829d045a0e641e9836102ca08d202ac0a30eb618043ae4037832e0664287850309fa13d40bd81590ead006605186dd0d920bfc3708207065e0014367401781ce0684051812301f6005c3b187a10dba0be4009801b02661c0c0f687450ea200dc21480190192032c1fc871500aa01d200bc0fb01ce04cc05181970332005c37c86f30dde07f437b401785ee07cc0fb81a5002e1b4a0d2c0a3032e06640d286cf0daa1b440fec14502de053c2ef41f781461b840d2875c83e7065c0cc83a1041a1d9c3a3875303e605140b785de83e7028c366875281f71c2c07380fb0f521b943d18017841a005c051830b034a112c3ab80190e710346106802c819b033441c87e501a221220e3c28b0c99033606680cf0196206a066c807019a22920d9c1b3019e033440241b388fa228a014c05300221014207870f005104be193812e83570ccc1d741a3858a113a0cfc20f03e504661648118823f047c147418591ba067a0bcc2f9063d05c61c382bf0551007e00f81a28233046414981aa82ab048416b4125824a0fc41f486a4824b)))) (q (q (ReplayFast.packedGroup 6 0xd6423a845b059606c41334039805e008c00e829106da106c24f84f5023a089c01a862505920c54170803d08ea0d4430a845b037e190c0488281048e0eb40d88260806b03ec15a402f8836127c01a802f00de16a201ac2990c8500be0648023003a007e148841b093e0ad430a801f0c32077c06380b707f600ba00fc01d06a6008c1ac847108be10ac23a846105960a4427a82370562068c0fd833104920ef401d826d01da04b42ed401d806a13dc006862509ea008c11b82b10836127c15a8043003a05fc01c84af0ac218641be838705fa0a4c23a847108c210ac22f804f0c2a01fc124804902e60aa424d801f077e00ec07581310bb5010e27b800d0c4a106c24f8023071a110423b84f5023a11ac28282850ac203c430a4039801a18940c5801d015a16a2017c1df117e0d2439180c101ca1122012c8d9078e0f5c03a890a80471874003c023093e00e427b8013000d008e02a8277007213dc0218241006a106c15a81d903be185c04f8060800f010c120803909ee0154033855f00e210ec215843f08c210442208277006a046c0c784b3096a106c24f85d9064e012c0ca806b0c260a3403e804501a2026c017815f004a008c49780af000d01c602a82770086090401a803909ee0b1c030c00d0c41015615a8215007213dc02182410836127c15a823903b2077c30b800d0c420df41c385d9064e01540388283052e184c12482a908ce11a4230842f00fe018400f819480e300e427b849f0086090420d82b503be185c0068621070e0df40ec803500e20aa42368443032617c447f852480e3091c12480dd0c250186309855f051a18c2021c03909ee010c00684f88087010c27884e9007213dc15a841b03be0184035c1e9020a12b2030c2b5008613c420d84f30592077c2778285006a241c0bf80c709c9010e274803909ee106c279804301e213bc05c805504ed013e14b81e901ba06fc0828247012e08a2021c4f3019e046423882930836086c161838709d200e427b803507aa02c40af84e100860404277404388be10ac1248049055a007c075812e8073018427983eb0522013c27882bd010206c401c84f9070e010c27783530492077413080c308ba0cbc24e83708087106c24f82b5037e048c17d81e5029210dc12380cf04c2071408c4039893e06c427982bd05220ac420d836d001609dc1ac80b3022611d4238847308b6117c20a807103b200e406983a90dce13bc12482608073076415e82910072021c1ac8473082a11c422f811301660af410d841901aa12fc03586e7008613bc203824908a204e2043c1130196076a040c219056901c605984f3057a106c24f8331055613bc12381bf04f61774067855309ae138a027c49f0836013c15a4061856a127c20d8061009f077c0e0804f00e20ae2030c0350482106c24f80f7037e03e40308299010e09ec253808111d501861b6807700ce01840fa40f9856a01bc07c80fb8016086207cc2410abe0dd421e846506da125420986170c420df41c380c3065e04a207bc2390482106c30b8613006a0db41bd80f7022e033c124823f00de09dc162833103f6076401d85d911ea10b4230845b03e206ec1148263073503de124835308ce11a4230842f04da01fc0f880ed003e04bc2ec40f3883607fc0b2823281df08740938272819f157c25f82410ac101b6036812a819b090416040a5830a10fc21a814d09ee0dec19e819a804300841ad817b04ed028e1928150813305d41a5403390aa224c3fd80331129025601b88a68103093c47c8363086d005604a83a7028615da002c0050f9a04343e8801503da1ebc3e7832f073a122c46887d301c61f0435887ba802b1f3c00287cd019e1f4408682f5065e1ebc00a80a50f7500d62ff84e7048217f2009c2210026087a010c4d50b7a09042df400f86c20904058400d8042002600483f512360e0c084809880130fd400488ff075d00261fa83af07ea0d1c0d5803500120f441ca8393001e020400680a3049a09fc0e481a081470f441fa8395068e06ac00480350726003c040800d022a022e058808384e609041b0408186f2028c1298115045a054c1398083065e0332007c39507a20fd40d580351206087c07c81a5049a022c04c8081001e072c28b400f81de003c252822e806b00241fa8077075e00d447f403d87da00f2077c29d0399039e02b8140814f043c08f80a7041d00361b4800d066d02de31285a9071217ca058c3d3054205940ad84fa814f046c26e40998b86041a04bc1d902e102561d38165027902161088213028d00163ed8001010a001410387b0810b000419787da800b1ee400287bc80bf01bc00140458512124a020c0450d0e021404a865500821a3400485c507820a1407c867e80830214343865511ba10f42328441082e11dc21f845b012a011428d823d07e60b242108283050a19fc11182470216171402f860700da0b44058831104ca0c3c0208178812b021434385810526011432a814507820b2404a85c4810b02142c0865502ca181a042c687008a021405680190012191c34682c90caa05fc4838283050a0a1c0d480e70cfd021634385c50596011432a805f120e0a1433f80870c0e05640d6862e80bf19542e281870c0d0116345805f0b8a1954343829105960114303405f8d16146c3438291046e19ec02f868708620b2415e822f0d1a) (q (ReplayFast.packedGroup 4 0xcac053818c802f003c099400b801e0864117800f0432002c062822b0032001c141806505460034219832b024a0594015807d0179003e084800b800e0084350802f00ee01cc00580e700b600c40da8455002e008403980570112003c0774017800a06e40f780330476014c3f980170fd61fdc3ff818302d900c6010802f00ee002c02b86a1118a0d1401880aa805f015c010802f011201dc02f81d30082040c0e488c2805f01cc010c13f005e03fc02b829d0032243c010803505da0e8c07a82d30222013400d402180ae243c09f802f01fe037c14e8299003201941e288090642029c003804d000a00cc1f380a5030e008201ac057121e04fc01780ff053a00641d880df08de02fc22a8111009a00dc438402d85ea00b2018c0f3005f0064050809c804700c4003401f875207ca00ec06f09fe01e40584007800e008c15a849f0836007400f85e9005e00d42d482cb06b200e4238829903ee1b9c06e845f0c32076402c4035803e17a400e836d004613d408e803502ba06f431240398c2a0a441ac847508c201fc47d861903760382017c01f0bd2158403d801d06da154c01183ed02c60edc31280350b51007e00e836d0836127c017803b003e06fc321809106d60eb4140401f803a008c01c801f0b5100ee01780390582008c00e82910b52) (ReplayFast.packedGroup 3 0x40028283002e0b0401080d6800b00640cf40018002001c002800b120601bc0268025034a01741cb8455008e0252002c0010152023c467805701460132000c09300de00bc00580090002008c04c802b02fa0ce40084001800a000443a83df10da014401640098506005c00589030736001c03781d1037200a4004834b0676018c252806c805f02a40cf800700de006c07381810522070a011c023011a04da015c34b001a0d32013c0fd03c604ea004c377001206ba010c00500a6009a00cc1d503f206fc14a4017833e002c0f6400f843a085c27f400b8016003c03b801705320a7410c80c5000e0a0c05e80b506a6))) (q (ReplayFast.packedGroup 2 0x7b40348008800b001c000800d0006004414180050e5a00dc042800f02ea0d32008c001001a000c1c0834d02ea0012007c047114d0016088814b003e03340334003802600060018001001d000e000800500060d3c01440098312006a002c001000e00142b284cd01b200fc09a8483033a08dc0138014800b) (q (ReplayFast.packedGroup 1 0x194006800301c601dc07481270012020c00e4009802e0eec00d4005800200340028009017614941a683b4801300040018007000a036c00681ad0116) (ReplayFast.packedGroup 0 0x9f80050002001c005838111fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12644 : (runProg 6 (evenMask 217) (s12644,get4 s12644 0) p12644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h58 h68 h82 h84 h86 h88 h90 h104 h106 h110 h112
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s12644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6981 u58 58) u70 70) u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u40 Z1937 40),Z3353,(R (R Z5540 u90 90) u96 96)⟩,⟨⟨(R u79 Z539 79),(R (R Z7651 u58 58) u92 92),(R u79 Z539 79),(R u79 Z539 79)⟩,Z2241,Z3793,(R Z5777 u36 36)⟩,⟨(R u79 Z749 79),(R u49 Z2610 49),(R Z4837 u72 72),(R (R Z6088 u70 70) u110 110)⟩,⟨Z1506,(R (R Z3121 u92 92) u116 116),(R (R Z5018 u36 36) u120 120),Z6608⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z7057 u83 83) u94 94),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,Z2016,Z3500,(R (R Z5583 u90 90) u112 112)⟩,⟨⟨Z604,(R (R Z7723 u94 94) u110 110),Z604,Z604⟩,(R (R Z2290 u106 106) u112 112),Z3866,(R Z5812 u112 112)⟩,⟨(R u79 Z785 79),(R Z2777 u22 22),(R (R Z4872 u72 72) u112 112),(R Z6242 u83 83)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3197,(R Z5103 u90 90),(R (R Z6702 u116 116) u118 118)⟩⟩,⟨⟨⟨Z258,(R Z7144 u58 58),Z258,Z258⟩,(R u40 Z2050 40),Z3618,(R (R Z5660 u96 96) u120 120)⟩,⟨(R u79 Z657 79),Z2352,(R Z4738 u72 72),(R Z5865 u112 112)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u113 Z2956 113),(R (R Z4900 u72 72) u112 112),(R Z6328 u85 85)⟩,⟨Z1797,(R u63 Z3242 63),(R Z5146 u96 96),(R (R Z6806 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R (R Z7433 u58 58) u85 85) u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R u42 Z2157 42) u58 58),Z3719,(R Z5724 u96 96)⟩,⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R u127 (R u79 Z2447 79) 127),(R (R (R Z4799 u72 72) u87 87) u90 90),(R (R Z6022 u68 68) u118 118)⟩,⟨Z1401,(R u127 Z3051 127),(R (R Z4976 u90 90) u120 120),(R (R Z6520 u94 94) u110 110)⟩,⟨Z1900,Z3264,(R (R Z5510 u90 90) u96 96),(R (R Z6890 u70 70) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6993 u70 70),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1941,Z3373,(R (R Z5550 u36 36) u90 90)⟩,⟨⟨(R u79 Z550 79),(R (R Z7676 u92 92) u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u42 Z2246 42),Z3800,(R (R Z5784 u36 36) u112 112)⟩,⟨(R u79 Z753 79),(R (R Z2673 u20 20) u36 36),(R (R Z4851 u72 72) u96 96),(R (R Z6096 u70 70) u118 118)⟩,⟨Z1513,(R u63 Z3128 63),Z5027,(R Z6659 u110 110)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z7114 u92 92) u110 110),(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z2025 u104 104),Z3524,(R (R Z5604 u96 96) u112 112)⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R (R Z7730 u94 94) u116 116) u118 118),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,Z2316,Z3876,(R Z5828 u112 112)⟩,⟨(R Z941 u20 20),(R u127 Z2846 127),(R Z4878 u72 72),(R Z6260 u83 83)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z3203 u58 58),(R (R Z5112 u90 90) u120 120),(R (R Z6710 u58 58) u118 118)⟩⟩,⟨⟨⟨(R Z273 u22 22),(R (R Z7168 u110 110) u118 118),(R Z273 u22 22),(R Z273 u22 22)⟩,(R u42 Z2084 42),Z3633,(R Z5671 u36 36)⟩,⟨Z671,(R u42 Z2360 42),(R (R Z4747 u72 72) u112 112),(R (R Z5954 u68 68) u70 70)⟩,⟨Z1294,(R (R Z3012 u106 106) u114 114),Z4908,(R (R Z6344 u85 85) u118 118)⟩,⟨Z1809,(R u127 Z3250 127),Z5160,(R (R Z6819 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u42 Z475 42),(R (R Z7631 u58 58) u116 116),(R u42 Z475 42),(R u42 Z475 42)⟩,Z2210,Z3738,(R (R Z5739 u96 96) u112 112)⟩,⟨(R u15 Z731 15),(R u49 Z2524 49),(R (R (R Z4816 u36 36) u72 72) u90 90),(R (R Z6028 u58 58) u68 68)⟩,⟨Z1410,(R u127 Z3062 127),(R Z4987 u112 112),Z6540⟩,⟨Z1918,(R u63 Z3268 63),(R (R Z5518 u90 90) u120 120),(R (R (R Z6929 u70 70) u83 83) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7012 u70 70) u110 110),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3434,(R (R Z5563 u90 90) u120 120)⟩,⟨⟨(R u79 Z557 79),(R (R Z7680 u92 92) u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u42 Z2254 42),Z3817,Z5791⟩,⟨(R u15 Z761 15),(R u49 Z2706 49),(R (R Z4857 u72 72) u96 96),(R Z6123 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3152 127),(R Z5043 u112 112),(R Z6672 u58 58)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z7118 u94 94),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,(R u40 Z2033 40),Z3555,(R Z5615 u36 36)⟩,⟨⟨(R u15 Z620 15),(R (R Z7763 u110 110) u116 116),(R u15 Z620 15),(R u15 Z620 15)⟩,Z2338,(R Z4044 u72 72),(R Z5835 u120 120)⟩,⟨Z1155,Z2912,(R Z4882 u72 72),(R (R Z6288 u83 83) u118 118)⟩,⟨Z1712,(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z5134 u112 112),(R (R (R Z6720 u68 68) u70 70) u94 94)⟩⟩,⟨⟨⟨Z364,(R (R Z7331 u58 58) u83 83),Z364,Z364⟩,(R Z2133 u106 106),Z3661,(R Z5704 u112 112)⟩,⟨Z691,(R u42 Z2367 42),(R (R Z4754 u72 72) u90 90),(R Z5978 u68 68)⟩,⟨(R (R Z1388 u83 83) u92 92),Z3018,(R Z4918 u120 120),(R Z6438 u116 116)⟩,⟨Z1846,(R u127 Z3254 127),(R Z5183 u112 112),(R (R (R Z6827 u68 68) u92 92) u118 118)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u106 106),(R (R (R Z7639 u92 92) u94 94) u110 110),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,Z2217,Z3758,(R (R Z5749 u96 96) u112 112)⟩,⟨(R u15 Z741 15),(R u113 Z2537 113),(R (R Z4821 u72 72) u90 90),(R (R Z6044 u70 70) u85 85)⟩,⟨Z1470,(R Z3092 u58 58),Z5001,(R Z6559 u116 116)⟩,⟨Z1929,(R u63 Z3273 63),(R (R Z5528 u90 90) u112 112),(R (R Z6970 u58 58) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R (R Z7031 u70 70) u110 110) u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R (R Z1976 u70 70) u104 104) u110 110) u118 118),Z3458,(R (R Z5578 u90 90) u120 120)⟩,⟨⟨Z585,(R (R (R Z7685 u92 92) u116 116) u118 118),Z585,Z585⟩,Z2277,Z3860,(R Z5804 u120 120)⟩,⟨(R u15 Z765 15),Z2767,(R (R (R Z4864 u36 36) u72 72) u112 112),(R Z6163 u118 118)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u127 Z3164 127),(R (R Z5051 u112 112) u120 120),(R (R Z6695 u110 110) u118 118)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7126 u94 94) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u40 Z2040 40),Z3613,(R Z5648 u112 112)⟩,⟨⟨(R u79 Z646 79),(R (R Z7813 u110 110) u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2345 u110 110),(R Z4636 u112 112),(R Z5858 u112 112)⟩,⟨Z1260,(R u113 Z2946 113),(R (R Z4895 u72 72) u120 120),(R (R Z6302 u85 85) u92 92)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R u63 Z3235 63),(R (R Z5138 u36 36) u96 96),(R (R (R Z6768 u68 68) u83 83) u94 94)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z7350 u83 83) u94 94) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u42 Z2141 42),Z3708,(R (R Z5716 u36 36) u96 96)⟩,⟨Z697,(R u63 (R u15 Z2420 15) 63),(R Z4762 u72 72),(R Z6008 u68 68)⟩,⟨Z1395,(R u63 Z3037 63),(R (R Z4969 u36 36) u90 90),(R Z6454 u92 92)⟩,⟨Z1871,(R u127 Z3258 127),(R (R (R Z5427 u87 87) u90 90) u112 112),(R (R (R Z6836 u68 68) u94 94) u116 116)⟩⟩,⟨⟨⟨Z512,(R Z7646 u92 92),Z512,Z512⟩,Z2236,Z3763,(R (R Z5764 u36 36) u112 112)⟩,⟨(R u79 Z745 79),(R u49 Z2547 49),(R (R Z4825 u72 72) u90 90),(R (R Z6058 u70 70) u94 94)⟩,⟨(R (R Z1497 u85 85) u94 94),Z3100,(R (R Z5008 u96 96) u112 112),(R Z6567 u58 58)⟩,⟨Z1933,Z3321,(R (R Z5533 u90 90) u96 96),(R (R Z6977 u70 70) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z6988 u70 70) u94 94) u110 110),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u40 Z1938 40),Z3357,(R (R Z5541 u90 90) u96 96)⟩,⟨⟨(R u79 Z543 79),(R (R Z7659 u58 58) u92 92),(R u79 Z543 79),(R u79 Z543 79)⟩,Z2242,Z3794,(R (R Z5779 u36 36) u112 112)⟩,⟨(R u79 Z750 79),(R (R Z2645 u83 83) u116 116),(R (R Z4846 u72 72) u120 120),(R (R Z6090 u70 70) u116 116)⟩,⟨Z1507,(R (R Z3122 u92 92) u116 116),(R Z5019 u36 36),(R Z6616 u110 110)⟩⟩,⟨⟨⟨Z146,(R (R Z7067 u58 58) u83 83),Z146,Z146⟩,Z2019,Z3505,(R (R Z5584 u90 90) u120 120)⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R (R Z7727 u94 94) u110 110) u116 116),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,(R (R Z2291 u106 106) u112 112),Z3868,(R Z5814 u120 120)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z2778 u22 22),(R (R Z4873 u72 72) u120 120),(R (R Z6246 u83 83) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z3198 u58 58),(R (R Z5104 u90 90) u96 96),(R (R Z6706 u58 58) u116 116)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z7160 u116 116),(R Z270 u22 22),(R Z270 u22 22)⟩,(R u40 (R Z2051 u36 36) 40),Z3619,(R Z5661 u96 96)⟩,⟨(R u79 Z658 79),(R u42 Z2354 42),(R (R Z4740 u72 72) u96 96),(R Z5866 u120 120)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u113 Z2958 113),(R (R Z4901 u72 72) u120 120),(R (R Z6336 u85 85) u110 110)⟩,⟨Z1798,(R u63 Z3247 63),(R Z5147 u96 96),(R Z6813 u68 68)⟩⟩,⟨⟨⟨Z455,(R (R (R Z7441 u85 85) u94 94) u116 116),Z455,Z455⟩,(R (R u42 Z2159 42) u58 58),Z3733,(R (R Z5728 u96 96) u112 112)⟩,⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z2477,(R (R Z4813 u72 72) u90 90),(R (R Z6024 u68 68) u118 118)⟩,⟨Z1404,(R u127 Z3056 127),(R Z4977 u90 90),(R (R Z6522 u94 94) u116 116)⟩,⟨Z1901,(R u63 Z3265 63),(R (R Z5511 u36 36) u90 90),(R (R Z6898 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6997 u70 70) u110 110),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1942,Z3375,(R (R Z5555 u90 90) u112 112)⟩,⟨⟨(R u79 Z551 79),(R (R Z7677 u58 58) u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2248,Z3810,(R (R Z5786 u36 36) u120 120)⟩,⟨(R u79 Z754 79),Z2700,(R (R Z4853 u72 72) u96 96),(R (R Z6098 u58 58) u70 70)⟩,⟨Z1516,(R u63 Z3138 63),(R Z5032 u112 112),(R Z6660 u110 110)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z7115 u92 92) u116 116),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z2027 u104 104),Z3536,(R (R Z5605 u96 96) u120 120)⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z7744 u110 110),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,Z2317,Z3878,(R (R Z5832 u112 112) u120 120)⟩,⟨(R Z1048 u22 22),(R u127 Z2849 127),(R (R Z4879 u72 72) u112 112),(R (R Z6280 u83 83) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z3224 u110 110) u118 118),(R Z5114 u90 90),(R (R Z6711 u58 58) u118 118)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7171 u58 58) u116 116),(R u15 Z308 15),(R u15 Z308 15)⟩,Z2122,Z3635,(R Z5694 u112 112)⟩,⟨Z688,(R u42 Z2361 42),(R (R Z4748 u72 72) u120 120),(R Z5960 u68 68)⟩,⟨Z1300,(R (R (R Z3015 u90 90) u106 106) u114 114),(R Z4910 u96 96),(R (R Z6348 u58 58) u85 85)⟩,⟨Z1810,(R u127 Z3251 127),(R Z5168 u112 112),(R (R Z6824 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u42 Z477 42),(R (R Z7632 u58 58) u118 118),(R u42 Z477 42),(R u42 Z477 42)⟩,Z2211,Z3739,(R (R Z5743 u96 96) u112 112)⟩,⟨(R u15 Z732 15),(R u113 Z2530 113),(R (R Z4817 u72 72) u90 90),(R Z6032 u70 70)⟩,⟨Z1413,(R u127 Z3063 127),(R Z4988 u120 120),Z6548⟩,⟨Z1922,(R u63 Z3269 63),(R Z5519 u90 90),(R (R (R Z6934 u70 70) u85 85) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7013 u70 70) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1972 u70 70) u104 104) u110 110),Z3437,(R (R Z5573 u90 90) u112 112)⟩,⟨⟨Z565,(R (R (R Z7682 u92 92) u110 110) u116 116),Z565,Z565⟩,(R u42 Z2255 42),Z3830,(R Z5792 u112 112)⟩,⟨(R u15 Z762 15),(R u49 Z2707 49),(R (R Z4858 u72 72) u96 96),Z6148⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3153 127),(R Z5044 u120 120),(R Z6675 u110 110)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7119 u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u40 Z2034 40),Z3557,(R Z5628 u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R Z7764 u110 110) u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2342 u110 110),(R (R Z4405 u90 90) u112 112),(R Z5836 u120 120)⟩,⟨Z1235,(R u49 Z2932 49),(R (R Z4890 u72 72) u112 112),(R (R Z6290 u58 58) u83 83)⟩,⟨(R Z1735 u36 36),(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z5135 u120 120),(R (R Z6736 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u40 Z366 40),(R (R (R Z7332 u83 83) u92 92) u94 94),(R u40 Z366 40),(R u40 Z366 40)⟩,(R Z2134 u106 106),Z3668,(R Z5705 u120 120)⟩,⟨Z693,Z2401,(R Z4756 u72 72),(R (R Z5982 u68 68) u92 92)⟩,⟨(R (R Z1389 u83 83) u92 92),(R u63 Z3024 63),(R Z4966 u90 90),(R Z6442 u118 118)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R u127 Z3255 127),Z5186,(R (R (R Z6828 u58 58) u68 68) u92 92)⟩⟩,⟨⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z7640 u92 92) u94 94) u116 116),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,Z2219,Z3759,(R (R Z5750 u96 96) u120 120)⟩,⟨(R u79 Z742 79),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R (R Z4822 u72 72) u90 90) u112 112),(R Z6050 u70 70)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z3094 u58 58),(R (R Z5002 u36 36) u96 96),(R Z6563 u118 118)⟩,⟨Z1930,(R u63 Z3274 63),(R (R Z5529 u90 90) u120 120),(R (R (R Z6971 u70 70) u92 92) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1977,Z3460,(R Z5580 u90 90)⟩,⟨⟨Z587,(R (R (R Z7686 u58 58) u92 92) u116 116),Z587,Z587⟩,Z2278,Z3861,(R Z5807 u112 112)⟩,⟨(R u15 Z766 15),Z2774,(R (R (R Z4865 u36 36) u72 72) u120 120),(R Z6164 u118 118)⟩,⟨Z1629,(R u127 Z3165 127),(R Z5052 u112 112),(R (R Z6696 u110 110) u118 118)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7127 u58 58) u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u40 Z2044 40),Z3614,(R Z5650 u120 120)⟩,⟨⟨(R u79 Z647 79),(R (R Z7837 u110 110) u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2347,(R Z4680 u112 112),(R Z5859 u112 112)⟩,⟨Z1277,(R u113 Z2947 113),(R Z4897 u72 72),(R (R Z6303 u85 85) u92 92)⟩,⟨Z1765,(R u63 Z3237 63),(R Z5143 u96 96),(R (R (R Z6781 u68 68) u85 85) u92 92)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z7424 u85 85) u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u42 Z2143 42),Z3710,(R (R Z5721 u96 96) u112 112)⟩,⟨(R (R Z718 u70 70) u94 94),(R u63 (R u15 Z2421 15) 63),(R Z4763 u72 72),(R (R Z6016 u68 68) u110 110)⟩,⟨Z1397,(R u127 Z3045 127),(R Z4970 u90 90),(R (R Z6482 u92 92) u116 116)⟩,⟨Z1892,(R u127 Z3259 127),(R (R (R Z5428 u87 87) u90 90) u120 120),(R (R (R Z6837 u68 68) u94 94) u118 118)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R Z7648 u92 92) u110 110),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2237,Z3764,(R (R Z5765 u36 36) u120 120)⟩,⟨(R u79 Z746 79),Z2594,(R (R Z4827 u72 72) u96 96),(R (R Z6059 u70 70) u94 94)⟩,⟨Z1501,Z3109,(R (R Z5009 u96 96) u120 120),(R Z6568 u58 58)⟩,⟨Z1934,Z3325,(R (R Z5534 u90 90) u96 96),(R (R (R Z6978 u70 70) u92 92) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u40 Z1939 40),Z3359,(R (R (R Z5547 u36 36) u90 90) u112 112)⟩,⟨⟨(R u79 Z544 79),(R (R Z7674 u92 92) u110 110),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u42 Z2243 42),Z3795,(R (R Z5780 u36 36) u120 120)⟩,⟨(R u79 Z751 79),(R (R Z2670 u20 20) u36 36),(R Z4847 u72 72),(R (R Z6092 u70 70) u116 116)⟩,⟨Z1510,(R (R Z3123 u92 92) u116 116),(R Z5025 u112 112),(R Z6627 u58 58)⟩⟩,⟨⟨⟨Z152,(R (R Z7081 u58 58) u85 85),Z152,Z152⟩,Z2022,Z3517,(R (R Z5585 u90 90) u120 120)⟩,⟨⟨(R Z613 u68 68),(R (R (R Z7728 u94 94) u110 110) u118 118),(R Z613 u68 68),(R Z613 u68 68)⟩,(R (R Z2294 u106 106) u112 112),Z3874,(R Z5815 u120 120)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z2779 u22 22),(R Z4874 u72 72),(R (R Z6250 u83 83) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z3200 u58 58),(R (R Z5105 u36 36) u90 90),(R (R Z6707 u58 58) u116 116)⟩⟩,⟨⟨⟨(R Z271 u22 22),(R Z7166 u58 58),(R Z271 u22 22),(R Z271 u22 22)⟩,(R u40 (R Z2053 u36 36) 40),Z3620,(R Z5662 u96 96)⟩,⟨(R u79 Z659 79),(R u42 Z2355 42),(R Z4742 u72 72),(R (R Z5869 u112 112) u120 120)⟩,⟨Z1289,Z2961,(R (R Z4902 u72 72) u120 120),(R (R Z6338 u85 85) u116 116)⟩,⟨Z1799,(R u127 Z3248 127),(R (R Z5154 u36 36) u120 120),(R (R Z6817 u58 58) u68 68)⟩⟩,⟨⟨⟨Z459,(R (R Z7577 u58 58) u92 92),Z459,Z459⟩,(R (R u42 Z2161 42) u58 58),Z3735,(R (R Z5729 u96 96) u120 120)⟩,⟨(R u15 Z726 15),(R u49 Z2510 49),(R (R Z4814 u72 72) u90 90),(R (R Z6026 u58 58) u68 68)⟩,⟨Z1406,(R u127 Z3057 127),(R Z4980 u96 96),(R (R Z6524 u94 94) u116 116)⟩,⟨Z1905,(R u63 Z3266 63),(R Z5515 u90 90),(R (R Z6899 u70 70) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6999 u70 70) u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1943,Z3378,(R (R Z5556 u90 90) u120 120)⟩,⟨⟨(R u79 Z555 79),(R (R Z7678 u92 92) u110 110),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2249,Z3811,(R (R Z5787 u36 36) u120 120)⟩,⟨(R u79 Z757 79),(R u49 Z2701 49),(R (R (R Z4855 u72 72) u96 96) u112 112),(R (R Z6099 u58 58) u70 70)⟩,⟨Z1519,(R u63 Z3140 63),(R Z5033 u120 120),(R Z6664 u116 116)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z7116 u92 92) u118 118),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R Z2028 u104 104),Z3539,(R Z5606 u96 96)⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z7746 u118 118),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,Z2318,Z3881,(R Z5833 u112 112)⟩,⟨(R Z1153 u24 24),Z2870,(R (R Z4880 u72 72) u120 120),(R (R Z6282 u83 83) u116 116)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z3225 u94 94) u118 118),(R Z5116 u96 96),(R (R Z6712 u58 58) u118 118)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z7172 u58 58) u118 118),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z2130 u106 106),Z3641,Z5701⟩,⟨Z689,Z2364,(R Z4749 u72 72),(R (R Z5966 u68 68) u83 83)⟩,⟨(R (R Z1314 u18 18) u58 58),(R (R (R Z3016 u90 90) u106 106) u114 114),(R Z4911 u36 36),(R Z6407 u94 94)⟩,⟨Z1813,(R u127 Z3252 127),(R Z5169 u120 120),(R (R (R Z6825 u68 68) u92 92) u110 110)⟩⟩,⟨⟨⟨(R u42 Z478 42),(R (R Z7633 u92 92) u94 94),(R u42 Z478 42),(R u42 Z478 42)⟩,Z2212,Z3741,(R (R (R Z5747 u96 96) u112 112) u120 120)⟩,⟨(R u15 Z735 15),(R u113 Z2531 113),(R (R Z4818 u72 72) u90 90),(R (R Z6038 u70 70) u83 83)⟩,⟨Z1447,Z3071,Z4989,(R Z6555 u110 110)⟩,⟨Z1923,(R u63 Z3270 63),(R (R Z5521 u90 90) u96 96),(R (R (R Z6943 u70 70) u85 85) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7014 u70 70) u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R (R Z1974 u70 70) u104 104) u110 110) u118 118),Z3452,(R (R Z5574 u90 90) u120 120)⟩,⟨⟨Z579,(R (R (R Z7683 u92 92) u110 110) u118 118),Z579,Z579⟩,(R u42 Z2258 42),Z3854,(R Z5793 u120 120)⟩,⟨(R u15 Z763 15),(R u49 Z2719 49),(R (R Z4859 u36 36) u72 72),(R Z6158 u116 116)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u127 Z3154 127),Z5045,(R Z6688 u58 58)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7123 u94 94),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u40 Z2038 40),Z3566,(R Z5639 u112 112)⟩,⟨⟨(R u15 Z634 15),(R (R Z7767 u58 58) u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z2343 u110 110),(R (R Z4407 u90 90) u112 112),(R Z5853 u112 112)⟩,⟨Z1236,(R u113 Z2940 113),(R (R Z4891 u72 72) u120 120),(R (R Z6291 u58 58) u83 83)⟩,⟨(R (R Z1759 u106 106) u114 114),(R u63 Z3232 63),Z5136,(R (R Z6737 u68 68) u94 94)⟩⟩,⟨⟨⟨Z406,(R (R (R Z7339 u83 83) u92 92) u110 110),Z406,Z406⟩,(R u42 Z2137 42),Z3689,(R (R (R Z5714 u36 36) u96 96) u120 120)⟩,⟨Z694,(R u63 (R u15 Z2411 15) 63),(R (R Z4757 u72 72) u96 96),(R (R Z5986 u68 68) u94 94)⟩,⟨(R Z1390 u92 92),(R u63 Z3025 63),(R Z4967 u90 90),(R Z6444 u118 118)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R u127 Z3256 127),(R (R Z5187 u112 112) u120 120),(R (R Z6834 u68 68) u94 94)⟩⟩,⟨⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z7641 u92 92) u94 94) u118 118),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,Z2223,Z3760,(R (R Z5757 u36 36) u112 112)⟩,⟨(R u79 Z743 79),(R u49 Z2542 49),(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z6052 u70 70)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z3095 u58 58),(R Z5003 u96 96),(R Z6564 u118 118)⟩,⟨Z1931,(R u127 Z3291 127),(R Z5531 u90 90),(R (R Z6972 u70 70) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R (R Z7035 u58 58) u70 70) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u40 Z1978 40),Z3465,(R (R (R Z5581 u90 90) u112 112) u120 120)⟩,⟨⟨Z588,(R (R (R Z7687 u58 58) u92 92) u118 118),Z588,Z588⟩,Z2288,Z3863,(R Z5808 u120 120)⟩,⟨(R u15 Z767 15),(R Z2775 u22 22),(R Z4868 u72 72),(R Z6168 u58 58)⟩,⟨(R Z1630 u24 24),(R u127 Z3166 127),(R Z5054 u120 120),(R (R Z6699 u58 58) u110 110)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7134 u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u40 Z2045 40),Z3615,(R (R Z5653 u36 36) u96 96)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z7852 u58 58) u116 116) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u42 Z2349 42),(R Z4733 u72 72),(R (R Z5863 u112 112) u120 120)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u113 Z2953 113),(R (R (R Z4898 u72 72) u112 112) u120 120),(R Z6310 u85 85)⟩,⟨(R Z1788 u36 36),(R u63 Z3238 63),(R (R Z5144 u96 96) u112 112),(R (R (R Z6782 u68 68) u85 85) u94 94)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R (R Z7431 u85 85) u92 92) u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u42 Z2145 42),Z3713,(R (R Z5722 u96 96) u120 120)⟩,⟨(R (R Z720 u94 94) u110 110),(R u127 (R u79 Z2443 79) 127),(R (R Z4764 u72 72) u112 112),(R (R Z6018 u68 68) u116 116)⟩,⟨Z1398,(R u127 Z3049 127),(R Z4971 u90 90),(R (R Z6486 u92 92) u118 118)⟩,⟨Z1894,(R u127 Z3261 127),(R (R Z5506 u87 87) u120 120),(R (R Z6875 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R Z7649 u92 92) u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2238,Z3765,(R (R Z5775 u36 36) u112 112)⟩,⟨(R u79 Z747 79),(R u49 Z2597 49),(R (R Z4835 u72 72) u120 120),(R (R Z6060 u70 70) u94 94)⟩,⟨Z1503,(R Z3118 u116 116),(R Z5010 u96 96),Z6580⟩,⟨(R u40 Z1935 40),Z3326,(R (R (R Z5538 u90 90) u96 96) u112 112),(R (R (R Z6979 u70 70) u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u40 Z1940 40),Z3372,(R (R (R Z5548 u36 36) u90 90) u120 120)⟩,⟨⟨(R u79 Z545 79),(R (R Z7675 u92 92) u116 116),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u42 Z2245 42),Z3799,(R (R (R Z5783 u36 36) u112 112) u120 120)⟩,⟨(R u79 Z752 79),(R (R Z2671 u20 20) u36 36),(R (R Z4850 u72 72) u96 96),(R (R Z6094 u70 70) u118 118)⟩,⟨Z1512,(R u63 Z3127 63),(R Z5026 u120 120),(R Z6628 u58 58)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z7107 u92 92) u94 94),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z2024 u104 104),Z3521,(R (R Z5598 u36 36) u96 96)⟩,⟨⟨(R Z614 u92 92),(R (R (R Z7729 u58 58) u94 94) u110 110),(R Z614 u92 92),(R Z614 u92 92)⟩,Z2300,Z3875,(R Z5824 u112 112)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 Z2815 63),(R Z4877 u72 72),(R Z6254 u83 83)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z3202 u58 58),(R (R Z5111 u90 90) u112 112),(R (R Z6708 u58 58) u116 116)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z7167 u110 110) u116 116),(R Z272 u22 22),(R Z272 u22 22)⟩,Z2083,Z3632,(R (R Z5669 u36 36) u120 120)⟩,⟨(R u79 Z660 79),Z2358,(R Z4743 u72 72),(R (R Z5870 u112 112) u120 120)⟩,⟨Z1291,Z2992,(R Z4907 u90 90),(R (R Z6342 u85 85) u118 118)⟩,⟨Z1808,(R u127 Z3249 127),(R Z5156 u36 36),(R (R (R Z6818 u68 68) u92 92) u94 94)⟩⟩,⟨⟨⟨(R u42 Z472 42),(R (R Z7587 u58 58) u94 94),(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R u42 Z2162 42) u58 58),Z3737,(R Z5730 u96 96)⟩,⟨(R u15 Z730 15),(R u49 Z2514 49),(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R Z6027 u58 58) u68 68)⟩,⟨Z1407,(R u127 Z3061 127),(R Z4981 u36 36),(R (R Z6526 u94 94) u118 118)⟩,⟨Z1911,(R u63 Z3267 63),(R (R Z5517 u90 90) u112 112),(R (R Z6900 u58 58) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z7006 u70 70) u116 116),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1944,Z3380,(R (R Z5562 u90 90) u112 112)⟩,⟨⟨(R u79 Z556 79),(R (R Z7679 u92 92) u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2252,Z3813,Z5790⟩,⟨(R u15 Z760 15),(R u49 Z2705 49),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z6106 u83 83)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3151 127),Z5034,(R Z6668 u118 118)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z7117 u58 58) u92 92),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u40 Z2032 40),Z3540,(R (R Z5614 u36 36) u120 120)⟩,⟨⟨(R u15 Z619 15),(R Z7756 u116 116),(R u15 Z619 15),(R u15 Z619 15)⟩,Z2319,Z3885,(R Z5834 u112 112)⟩,⟨(R Z1154 u24 24),(R u40 Z2871 40),(R Z4881 u72 72),(R (R Z6286 u83 83) u118 118)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z5127 u96 96),(R (R (R Z6719 u68 68) u70 70) u92 92)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R (R Z7295 u83 83) u85 85) u92 92),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z2131 u106 106),Z3649,(R Z5703 u112 112)⟩,⟨Z690,(R u42 Z2366 42),(R Z4750 u72 72),(R (R Z5970 u68 68) u85 85)⟩,⟨Z1343,(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z4917 u112 112),Z6410⟩,⟨Z1817,(R u127 Z3253 127),(R Z5179 u112 112),(R (R (R Z6826 u68 68) u92 92) u116 116)⟩⟩,⟨⟨⟨Z486,(R (R Z7638 u92 92) u94 94),Z486,Z486⟩,Z2214,Z3756,(R (R Z5748 u96 96) u112 112)⟩,⟨(R u15 Z737 15),(R u113 Z2534 113),(R (R Z4820 u72 72) u90 90),(R (R Z6042 u70 70) u85 85)⟩,⟨Z1452,Z3091,(R Z4991 u96 96),(R Z6556 u110 110)⟩,⟨Z1924,(R u63 Z3271 63),(R (R Z5522 u36 36) u90 90),(R (R Z6968 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7024 u70 70) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1975 u70 70) u110 110) u118 118),Z3456,(R (R Z5577 u90 90) u112 112)⟩,⟨⟨Z582,(R (R (R Z7684 u58 58) u92 92) u110 110),Z582,Z582⟩,Z2276,Z3858,(R Z5803 u112 112)⟩,⟨(R u15 Z764 15),(R (R Z2750 u85 85) u118 118),(R (R Z4860 u36 36) u72 72),(R Z6159 u116 116)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u127 Z3162 127),(R Z5047 u112 112),(R (R Z6692 u110 110) u116 116)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7125 u94 94) u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u40 Z2039 40),Z3589,(R Z5643 u112 112)⟩,⟨⟨(R u79 Z645 79),(R (R Z7768 u58 58) u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z2344 u110 110),(R Z4556 u36 36),(R (R Z5857 u112 112) u120 120)⟩,⟨Z1259,(R u113 Z2943 113),(R (R Z4894 u72 72) u112 112),(R (R Z6292 u58 58) u83 83)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R u63 Z3233 63),Z5137,(R (R Z6747 u58 58) u68 68)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R (R Z7342 u58 58) u83 83) u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u42 Z2138 42),Z3690,(R (R Z5715 u36 36) u96 96)⟩,⟨Z696,(R u63 (R u15 Z2417 15) 63),(R Z4760 u72 72),(R (R Z5987 u68 68) u94 94)⟩,⟨(R (R Z1392 u83 83) u92 92),(R u63 Z3035 63),(R (R Z4968 u90 90) u96 96),(R (R Z6450 u92 92) u94 94)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R u127 Z3257 127),(R Z5189 u112 112),(R (R (R Z6835 u68 68) u94 94) u110 110)⟩⟩,⟨⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z7642 u58 58) u92 92) u94 94),(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,Z2229,Z3762,(R (R Z5758 u36 36) u120 120)⟩,⟨(R u79 Z744 79),(R u49 Z2544 49),(R (R Z4824 u72 72) u90 90),(R (R Z6054 u70 70) u92 92)⟩,⟨(R Z1496 u94 94),(R Z3097 u58 58),(R Z5004 u96 96),(R Z6566 u58 58)⟩,⟨Z1932,Z3320,(R (R (R Z5532 u36 36) u90 90) u96 96),(R (R Z6973 u70 70) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z7056 u83 83) u92 92),(R u1 Z104 1),(R u1 Z104 1)⟩,Z2015,Z3498,(R (R Z5582 u90 90) u112 112)⟩,⟨⟨Z595,(R (R Z7694 u94 94) u116 116),Z595,Z595⟩,(R (R Z2289 u106 106) u112 112),Z3864,(R (R Z5811 u112 112) u120 120)⟩,⟨(R u15 Z768 15),(R Z2776 u22 22),(R Z4870 u72 72),(R (R Z6234 u83 83) u85 85)⟩,⟨(R Z1631 u24 24),Z3177,(R Z5102 u90 90),(R (R Z6700 u58 58) u110 110)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z7136 u58 58),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,(R u40 Z2046 40),Z3616,(R (R Z5659 u96 96) u112 112)⟩,⟨(R u79 Z656 79),Z2351,(R (R Z4737 u72 72) u90 90),(R Z5864 u112 112)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u113 Z2955 113),(R (R Z4899 u72 72) u112 112),(R Z6312 u85 85)⟩,⟨Z1796,(R u63 Z3241 63),(R (R Z5145 u96 96) u120 120),(R (R Z6788 u68 68) u85 85)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z7432 u85 85) u92 92) u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u42 Z2154 42),Z3716,(R Z5723 u96 96)⟩,⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R u127 (R u79 Z2446 79) 127),(R (R Z4765 u72 72) u120 120),(R (R Z6020 u68 68) u116 116)⟩,⟨Z1400,(R u127 Z3050 127),(R (R Z4975 u90 90) u112 112),(R Z6494 u94 94)⟩,⟨Z1899,(R u127 Z3263 127),(R Z5509 u90 90),(R (R Z6889 u70 70) u92 92)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R Z7650 u92 92) u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2240,Z3769,(R (R Z5776 u36 36) u120 120)⟩,⟨(R u79 Z748 79),(R u49 Z2598 49),(R Z4836 u72 72),(R Z6083 u70 70)⟩,⟨Z1504,(R (R Z3119 u92 92) u116 116),(R Z5011 u96 96),(R Z6600 u58 58)⟩,⟨(R u40 Z1936 40),Z3352,(R (R (R Z5539 u90 90) u96 96) u120 120),(R (R (R Z6980 u70 70) u92 92) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12644 ok12644)
