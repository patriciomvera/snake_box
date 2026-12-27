import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s24423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981902377450422358) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 136347495530560) (lf 31338833174565) (lf 31338833174565)) (node (lf 48934106488855) (lf 747672307484622856) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007727) (lf 909820589123387434) (lf 1007727) (lf 1007727))) (node (node (lf 9887580933094851559428) (lf 138546787385360) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987412517) (lf 1099000913752653832) (lf 64324987412517) (lf 64324987412517)) (node (lf 843811) (lf 6272640659568023879692) (lf 843811) (lf 843811)) (node (lf 3522847) (lf 1062960569982206012) (lf 3522847) (lf 3522847))) (node (node (lf 14429642899) (lf 85766202310684) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 134155384815652) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449731119) (lf 8707664924895688933396) (lf 7449731119) (lf 7449731119)) (lf 3227993)) (node (node (lf 990878240020267148) (lf 1117005965339246632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291179273090748661770) (lf 1004423676470984774) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528440295513) (lf 120952453562404) (lf 66528440295513) (lf 66528440295513)) (lf 10939269136))) (node (node (node (lf 872488965) (lf 837755296490422288) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 1117010363385823308) (lf 12550758539) (lf 12550758539)) (node (lf 51133398278219) (lf 765686707470549000) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 9002956961756329164850) (lf 1958111) (lf 1958111))) (node (node (lf 1140957193) (lf 83569326489624) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025301) (lf 76972190007308) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852564517) (lf 8560117989505461846028) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 1044943972181147718) (lf 3359023) (lf 3359023))) (node (node (lf 101715094462601) (lf 9297996768450533867548) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570860061) (lf 122606687289382) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577896691) (lf 1044916484390223892) (lf 16577896691) (lf 16577896691)) (lf 3195235)) (node (node (lf 1237135) (lf 9297978767246163886132) (lf 1237135) (lf 1237135)) (node (lf 7315628109) (lf 115461539430482) (lf 7315628109) (lf 7315628109)) (node (lf 141303956185273) (lf 1044956066809085988) (lf 141303956185273) (lf 141303956185273)) (lf 85766403784732))) (node (node (node (lf 11208417415) (lf 6442827792) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1117012562409160794) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 74772696760328) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 7748524324844804292664) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 963853888912883736) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1004411578487455764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66527500754985) (lf 1098955282677694476) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408193) (lf 1062970465587003480) (lf 3408193) (lf 3408193))) (node (node (lf 10537361555) (lf 9298140883638609985564) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 1004411580500721714) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13724936103172250681444) (lf 8707854076080038838292) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3342701)) (node (node (lf 6510092321) (lf 927840485727911988) (lf 6510092321) (lf 6510092321)) (node (lf 1513262256589733904) (lf 129755190755416) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16980599003) (lf 828753596807315494) (lf 16980599003) (lf 16980599003)) (lf 819754099167117364))) (node (node (node (lf 5033271307) (lf 138546787123216) (lf 5033271307) (lf 5033271307)) (node (lf 133602945163411) (lf 122604673794056) (lf 133602945163411) (lf 133602945163411)) (node (lf 1826911) (lf 6789068428839538032652) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 990893079266000952) (lf 3457297) (lf 3457297))) (node (node (lf 10537312403) (lf 981868288093667352) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 105014500835364) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906726091) (lf 1098959680723779604) (lf 15906726091) (lf 15906726091)) (lf 3178833)) (node (node (lf 85837127537679366701088780) (lf 102259682132008) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15503843527) (lf 115455096930364) (lf 15503843527) (lf 15503843527)) (node (lf 2023543) (lf 97860561813540) (lf 2023543) (lf 2023543)) (lf 3391869)) (node (node (lf 88255274414891845003001860) (lf 102259682181178) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 133605092909203) (lf 630578717038575624) (lf 133605092909203) (lf 133605092909203)) (node (lf 114852675792889672658419772) (lf 1062940778773020710) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1135009371618508858)))) (node (node (node (node (lf 548869) (lf 1135026963804553306) (lf 548869) (lf 548869)) (node (lf 57728185999399) (lf 117654187327552) (lf 57728185999399) (lf 57728185999399)) (node (lf 999917328870719638) (lf 74772696563720) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 1098971775352111146) (lf 2105595) (lf 2105595))) (node (node (lf 9887797112474236461060) (lf 702645109048705048) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325524332597) (lf 122604942032908) (lf 64325524332597) (lf 64325524332597)) (node (lf 1925351) (lf 7453232280287582666764) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1044950569250865212) (lf 3260709) (lf 3260709))) (node (node (lf 7896026202252887867526) (lf 810733699129049116) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 1004400584578973734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040943823) (lf 7453313349478921994260) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 778273) (lf 1135026961187029032) (lf 778273) (lf 778273)) (node (lf 129207314768011) (lf 1062972120894373958) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528305946681) (lf 108857557303332) (lf 66528305946681) (lf 66528305946681)) (lf 136350381572112))) (node (node (node (lf 2483134469) (lf 1116978477548142608) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578863022218) (lf 1135026961187029068) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 138003542139083) (lf 828737102253850632) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 9003001997752602951730) (lf 8658067577) (lf 8658067577))) (node (node (lf 3422724115) (lf 810731500105793560) (lf 3422724115) (lf 3422724115)) (node (lf 134152768102548) (lf 1044957718492545036) (lf 134152768102548) (lf 134152768102548)) (node (lf 7047274567) (lf 990868890009960460) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 9003074066341757288518) (lf 3277107) (lf 3277107))) (node (node (lf 101715631349897) (lf 1134992876326354972) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570810909) (lf 1044926379995160614) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577880275) (lf 8707754996888236507156) (lf 16577880275) (lf 16577880275)) (lf 3342691)) (node (node (lf 1826959) (lf 7896044232040197341236) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 1004423677276291154) (lf 1695823) (lf 1695823)) (node (lf 1121531563521933496) (lf 1099008059235991588) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 981874339434151964))) (node (node (node (lf 1122313) (lf 1116991671687872528) (lf 1122313) (lf 1122313)) (node (lf 92484965266054652776169490) (lf 122606687084582) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 68725718605853) (lf 1098953083654209544) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 8707755016679445807160) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 927825091357147160) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 105013293285396) (lf 31339772813353) (lf 31339772813353)) (node (lf 1621353597059760168) (lf 9003056020057410568204) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3522881) (lf 1099008059235991640) (lf 3522881) (lf 3522881))) (node (node (lf 12550627475) (lf 5100650536) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 1044957721042681906) (lf 581699) (lf 581699)) (node (lf 13724936101522781798452) (lf 9003074038853966594068) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3195253)) (node (node (lf 303139) (lf 981883681256456244) (lf 303139) (lf 303139)) (node (lf 12470512453668972421186) (lf 134148203995224) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846250203) (lf 9002839861568947552294) (lf 16846250203) (lf 16846250203)) (lf 98966986031156))) (node (node (node (lf 10403029131) (lf 6443073552) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 945830694914506760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 666609716570521612) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 8560280143281303289912) (lf 3227925) (lf 3227925))) (node (node (lf 12147957909) (lf 1134990677303361560) (lf 12147957909) (lf 12147957909)) (node (lf 66524816023577) (lf 122607894986788) (lf 66524816023577) (lf 66524816023577)) (node (lf 16846250155) (lf 747678907909849108) (lf 16846250155) (lf 16846250155)) (lf 3293521)) (node (node (lf 85837127663781805736230924) (lf 113254932676648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15503777927) (lf 120952655151164) (lf 15503777927) (lf 15503777927)) (node (lf 16712130803) (lf 1062947375842476068) (lf 16712130803) (lf 16712130803)) (lf 3359103)) (node (node (lf 25841275035655) (lf 963872580610654266) (lf 25841275035655) (lf 25841275035655)) (node (lf 14832787605) (lf 630578720528236552) (lf 14832787605) (lf 14832787605)) (node (lf 114852675792886373586534460) (lf 9003001991155533185062) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 10939531328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731499300257808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1135043453861691456) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526963769431) (lf 1098953083654012936) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105535) (lf 9002839868166017318962) (lf 2105535) (lf 2105535))) (node (node (lf 3154255887) (lf 9150287705672744402968) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 860288693293219852) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925283) (lf 9002758782482003574796) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 134148203937852) (lf 3309863) (lf 3309863))) (node (node (lf 48932092846101) (lf 9297969746852769595420) (lf 48932092846101) (lf 48932092846101)) (node (lf 1126004372998078618) (lf 122606687060006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1941737) (lf 8560117993903508357140) (lf 1941737) (lf 1941737)) (lf 3244381)) (node (node (lf 1319063) (lf 1135006070465789998) (lf 1319063) (lf 1319063)) (node (lf 128657491845258) (lf 111063492919370) (lf 128657491845258) (lf 128657491845258)) (node (lf 113643749955258445950812216) (lf 1044946171204288548) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963859940656201752))) (node (node (node (lf 4764803079) (lf 5100601360) (lf 4764803079) (lf 4764803079)) (node (lf 1941645) (lf 963883576398102606) (lf 1941645) (lf 1941645)) (node (lf 120410684874907) (lf 828737104132898824) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034753) (lf 891813885987225656) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570256915) (lf 9297969744653746339864) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 1099000914021089292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15638257831) (lf 891789697939456012) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 1098989367538155594) (lf 3359031) (lf 3359031))) (node (node (lf 828750302635278472) (lf 85768350040092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564735) (lf 1099000915765919782) (lf 1564735) (lf 1564735)) (node (lf 16309182643) (lf 9002920916466635718676) (lf 16309182643) (lf 16309182643)) (lf 3260777)) (node (node (lf 2214830097) (lf 98962489475124) (lf 2214830097) (lf 2214830097)) (node (lf 999912930287337614) (lf 1098993765584724050) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615731) (lf 8707628905994274553894) (lf 8389615731) (lf 8389615731)) (lf 102265520603176))) (node (node (node (lf 9739988966106397196292) (lf 102261024309264) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92487031319406406267060242) (lf 1004379691844468744) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725718491165) (lf 1044909887320686600) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293449) (lf 8560199078488010473528) (lf 3293449) (lf 3293449))) (node (node (lf 10182836931263069331474) (lf 1116976278525280280) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524816023607) (lf 1004423673115541524) (lf 66524816023607) (lf 66524816023607)) (node (lf 1908967) (lf 828743699055018004) (lf 1908967) (lf 1908967)) (lf 3227975)) (node (node (lf 14698373275) (lf 98961147199528) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 1004411580903374904) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980549875) (lf 909818389160312868) (lf 16980549875) (lf 16980549875)) (lf 3252619)) (node (node (lf 1368227) (lf 837769590544482358) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222074355730) (lf 1098999263142862940) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072701) (lf 990883183661121574) (lf 2072701) (lf 2072701)) (lf 100066497396790))) (node (node (node (lf 13624270987) (lf 1117005965339246608) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286643) (lf 122604674023432) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510321753) (lf 9002677717688710758412) (lf 6510321753) (lf 6510321753)) (node (lf 3424537) (lf 9003074058645175894072) (lf 3424537) (lf 3424537))) (node (node (lf 3691192343) (lf 85766202261532) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 122609640030244) (lf 136901614297241) (lf 136901614297241)) (node (lf 1639378441399517284) (lf 6789167512429386874900) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277139)) (node (node (lf 88521223348365) (lf 138546787123240) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630345) (lf 134155384815676) (lf 1630345) (lf 1630345)) (node (lf 16577880279) (lf 101160975794212) (lf 16577880279) (lf 16577880279)) (lf 102265520676922)) (node (node (lf 30239724199943) (lf 963872581281824826) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810581) (lf 666607514057605128) (lf 1810581) (lf 1810581)) (node (lf 1153060609606910172) (lf 9002812842170206535722) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 113260637044812)))) (node (node (node (node (lf 1204363) (lf 83569326358544) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 1117005965339246668) (lf 32438747488267) (lf 32438747488267)) (node (lf 1549304248956297302) (lf 8117315064743311228936) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056383) (lf 1062947375842558002) (lf 2056383) (lf 2056383))) (node (node (lf 5301985295) (lf 83567179005976) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593222676) (lf 1004413776973873164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852597349) (lf 7453313345080875483148) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 1062977062656868412) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252200188107210760) (lf 837755296893321244) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 1004413778718703654) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990771) (lf 909808493555843092) (lf 1990771) (lf 1990771)) (lf 3440993)) (node (node (lf 1269911) (lf 138546787221550) (lf 1269911) (lf 1269911)) (node (lf 5167996941) (lf 1044957722653294666) (lf 5167996941) (lf 5167996941)) (node (lf 136905775554745) (lf 120952453791780) (lf 136905775554745) (lf 136905775554745)) (lf 810737553593761820))) (node (node (node (lf 11208302727) (lf 136347495235600) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 981902372954128470) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9224371956933029609626) (lf 9002839845076273135624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 990893079265771576) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 837753097870065688) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1004400583371014164) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577781927) (lf 8560235083095773691916) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 9003056054142271029322) (lf 3506491) (lf 3506491))) (node (node (lf 1946378251) (lf 8043744272225569259548) (lf 1946378251) (lf 1946378251)) (node (lf 516143) (lf 1004423674591936554) (lf 516143) (lf 516143)) (node (lf 66528306159669) (lf 990873288056700948) (lf 66528306159669) (lf 66528306159669)) (lf 3195245)) (node (node (lf 4362346521) (lf 981883680853688372) (lf 4362346521) (lf 4362346521)) (node (lf 5302231057) (lf 122610311200856) (lf 5302231057) (lf 5302231057)) (node (lf 8255332411) (lf 8117369124431514189862) (lf 8255332411) (lf 8255332411)) (lf 10939531304))) (node (node (node (lf 10268778631) (lf 113254932676624) (lf 10268778631) (lf 10268778631)) (node (lf 102816485367955) (lf 860278797419986952) (lf 102816485367955) (lf 102816485367955)) (node (lf 14832853149) (lf 8707908112678497615880) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 8117513249515194957880) (lf 3260685) (lf 3260685))) (node (node (lf 86321931657363) (lf 9150512885654113337368) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542185) (lf 1062972117538930708) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315742795) (lf 81369766330388) (lf 7315742795) (lf 7315742795)) (lf 3162443)) (node (node (lf 51129237020685) (lf 100059853537320) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 1004423675531460664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104933028021) (lf 1062940778772611108) (lf 139104933028021) (lf 139104933028021)) (lf 3506553)) (node (node (lf 55528894308389) (lf 927841584031563830) (lf 55528894308389) (lf 55528894308389)) (node (lf 16309248211) (lf 1099005860212703327) (lf 16309248211) (lf 16309248211)) (node (lf 68727329366109) (lf 8117477210822571278374) (lf 68727329366109) (lf 68727329366109)) (lf 1135007172595253302))) (node (node (node (lf 7453250302387237781643) (lf 1135024762163740688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834789) (lf 1044957718224109576) (lf 33538661834789) (lf 33538661834789)) (node (lf 942181) (lf 76971719819276) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 945866977925742652) (lf 3490077) (lf 3490077))) (node (node (lf 10268893319) (lf 85768349745180) (lf 10268893319) (lf 10268893319)) (node (lf 1116994424628740248) (lf 120952655151140) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1639378441399468108) (lf 6789203541226405904404) (lf 1639378441399468108) (lf 1639378441399468108)) (lf 3490135)) (node (node (lf 720662262378037388) (lf 6443073576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 1004418178912763974) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 1098979471933243428) (lf 16577650871) (lf 16577650871)) (lf 10939121680)) (node (node (lf 126456052375714) (lf 113254932774976) (lf 126456052375714) (lf 126456052375714)) (node (lf 1761367) (lf 666607517547266056) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 93464394432554) (lf 1056887) (lf 1056887)) (lf 136350381572172))))) (node (node (node (node (node (lf 90117) (lf 117658683703382) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 138546787221568) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215151126) (lf 801715503818375176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007711) (lf 8560199070791429079082) (lf 1007711) (lf 1007711))) (node (node (lf 9887797105876965343236) (lf 1135043453861691408) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 666609717040283660) (lf 64324987412501) (lf 64324987412501)) (node (lf 942187) (lf 6567788564747913576460) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 1098989367538040892) (lf 3178789) (lf 3178789))) (node (node (lf 12282159239) (lf 85767007617052) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232307) (lf 860280998456541222) (lf 67624059232307) (lf 67624059232307)) (node (lf 1958123) (lf 9002812830075578630164) (lf 1958123) (lf 1958123)) (lf 3277145)) (node (node (lf 990879889489035404) (lf 117654187327528) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291233316286277107722) (lf 1044943972181205062) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926621122665) (lf 127550328635428) (lf 70926621122665) (lf 70926621122665)) (lf 10939367440))) (node (node (node (lf 1409359877) (lf 85766202163216) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 1135024762163740748) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357961242) (lf 801715504489578504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 990889780731117618) (lf 1958079) (lf 1958079))) (node (node (lf 2214731789) (lf 1116976278524985368) (lf 2214731789) (lf 2214731789)) (node (lf 101167217918100) (lf 122604942458892) (lf 101167217918100) (lf 101167217918100)) (node (lf 1892455) (lf 8707691942095406694412) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 1062958370959065158) (lf 3522863) (lf 3522863))) (node (node (lf 88520954912905) (lf 85767007764508) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221977629) (lf 990896932522786854) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846332147) (lf 1062930883168141332) (lf 16846332147) (lf 16846332147)) (lf 3228003)) (node (node (lf 1564823) (lf 837768491032854580) (lf 1564823) (lf 1564823)) (node (lf 6241755149) (lf 115455096979538) (lf 6241755149) (lf 6241755149)) (node (lf 1153058410315284712) (lf 1098999263142838308) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 85767007526940))) (node (node (node (lf 13355901063) (lf 98960341893136) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 1135026961187078234) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 990866690986704904) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 891813887195267128) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 83569326686232) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1004413777510744084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66527500738601) (lf 8560280119092047478796) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 1098999263142838360) (lf 3440961) (lf 3440961))) (node (node (lf 10537361547) (lf 1116978477548699676) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 1004418177570586674) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 112434676557187077582389300) (lf 9003001981259928535060) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3285391)) (node (node (lf 10805813401) (lf 9298086853637220974644) (lf 10805813401) (lf 10805813401)) (node (lf 184723188580368) (lf 129749620613208) (lf 184723188580368) (lf 184723188580368)) (node (lf 16980598971) (lf 8117396146029278461990) (lf 16980598971) (lf 16980598971)) (lf 837768497676632116))) (node (node (node (lf 5033287691) (lf 113254932774928) (lf 5033287691) (lf 5033287691)) (node (lf 133603213598867) (lf 891817738707189768) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 666609714691473420) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 1044936275599753272) (lf 3490065) (lf 3490065))) (node (node (lf 12147925139) (lf 9150566928849641881624) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119897) (lf 122606686879780) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040943819) (lf 6272640663966070390804) (lf 16040943819) (lf 16040943819)) (lf 3211601)) (node (node (lf 85837127663781805736280084) (lf 102261024309288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893165191) (lf 12818513980) (lf 13893165191) (lf 13893165191)) (node (lf 8121147479) (lf 97862440861732) (lf 8121147479) (lf 8121147479)) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 102261024358458) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1089990970954113170) (lf 6124949611188743929864) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 114852675792889672658288700) (lf 1098969576328855590) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 10939367488)))) (node (node (node (node (lf 90119) (lf 136350381572192) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 1117010363385823296) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553951382) (lf 990866690986508296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 8707908131370195288106) (lf 2105591) (lf 2105591))) (node (node (lf 10537246859) (lf 702645109854011416) (lf 10537246859) (lf 10537246859)) (node (lf 31339638464533) (lf 860278797688422412) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990887) (lf 747674509863337996) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 120952453791804) (lf 3309861) (lf 3309861))) (node (node (lf 1253401) (lf 810733699934355484) (lf 1253401) (lf 1253401)) (node (lf 138001260109979) (lf 860288695038050342) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911055) (lf 7748461254658811691028) (lf 16040911055) (lf 16040911055)) (lf 3490139)) (node (node (lf 221199) (lf 136347495694376) (lf 221199) (lf 221199)) (node (lf 128657491869899) (lf 1098987168514957382) (lf 128657491869899) (lf 128657491869899)) (node (lf 70926621024345) (lf 990900775847247908) (lf 70926621024345) (lf 70926621024345)) (lf 138549404860432))) (node (node (node (lf 2483200005) (lf 1134992876326060048) (lf 2483200005) (lf 2483200005)) (node (lf 1400973) (lf 136347495694412) (lf 1400973) (lf 1400973)) (node (lf 121510733373595) (lf 7305739390291907379208) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067553) (lf 8707908135768241799218) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570207763) (lf 810731500911099928) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 1062954524816015372) (lf 1499191) (lf 1499191)) (node (lf 7047274535) (lf 1044912086343712780) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 8560235117180634153034) (lf 3309875) (lf 3309875))) (node (node (lf 720660063086346376) (lf 927827290380402716) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11658630518499585720348) (lf 1062954526560845862) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16577880243) (lf 9002902902068126203924) (lf 16577880243) (lf 16577880243)) (lf 3178857)) (node (node (lf 8191210140627507527822) (lf 837768493180338228) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5302214727) (lf 1044950569250971730) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315186360) (lf 765703200144965670) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 89620667432988))) (node (node (node (lf 22541129293831) (lf 1135006070465789968) (lf 22541129293831) (lf 22541129293831)) (node (lf 92487031319406406334308386) (lf 105014501302310) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725987057741) (lf 909801897425715208) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 9002902921859335503928) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465157) (lf 963853888912982040) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524279136309) (lf 81370236518420) (lf 66524279136309) (lf 66524279136309)) (node (lf 13282196222757368004648) (lf 9003074034455920082956) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 9003056064037875679324) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 819754091852234792) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 1098983324385181746) (lf 614467) (lf 614467)) (node (lf 13724936103172250566708) (lf 765703198936973348) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3277173)) (node (node (lf 319523) (lf 9298140896832749518900) (lf 319523) (lf 319523)) (node (lf 12470404365078690807826) (lf 134155384815704) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846250171) (lf 891803990382575654) (lf 16846250171) (lf 16846250171)) (lf 1135006073083625524))) (node (node (node (lf 11476770955) (lf 136347495530512) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 1004418174752014344) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827035) (lf 8117234002149041668108) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 8707854095871248138296) (lf 3277077) (lf 3277077))) (node (node (lf 12147990677) (lf 9298275989428408090648) (lf 12147990677) (lf 12147990677)) (node (lf 66524279021593) (lf 14965768228) (lf 66524279021593) (lf 66524279021593)) (node (lf 15772246187) (lf 8117315071340380995604) (lf 15772246187) (lf 15772246187)) (lf 3162451)) (node (node (lf 86322065875085) (lf 117653516058664) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 122610311200828) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712130791) (lf 1098976173398310948) (lf 16712130791) (lf 16712130791)) (lf 3383707)) (node (node (lf 56628003282983) (lf 102261024456762) (lf 56628003282983) (lf 56628003282983)) (node (lf 2007251) (lf 8117197971152999383048) (lf 2007251) (lf 2007251)) (node (lf 9445872513900345131228) (lf 8707908129171172032550) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 136350381572160)))) (node (node (node (node (lf 1138823) (lf 83567178874896) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 963883575726948428) (lf 57728185999369) (lf 57728185999369)) (node (lf 53332287348761) (lf 6789149491433807593480) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056439) (lf 909824986230259762) (lf 2056439) (lf 2056439))) (node (node (lf 5301739535) (lf 9297861658262689251352) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299813) (lf 891789698409218060) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990819) (lf 9002812825677532119052) (lf 1990819) (lf 1990819)) (node (lf 3375401) (lf 1044956066809086012) (lf 3375401) (lf 3375401))) (node (node (lf 48932092846089) (lf 6863008536317934354460) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004372998013082) (lf 891817740720455718) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2105581) (lf 8707691946493453205524) (lf 2105581) (lf 2105581)) (lf 3293533)) (node (node (lf 1319055) (lf 138546787123246) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212746) (lf 111057050468426) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 113643491687329514818043960) (lf 115454627168292) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 89620398997528))) (node (node (node (lf 4765048839) (lf 113254932480016) (lf 4765048839) (lf 4765048839)) (node (lf 15839084684) (lf 9150548944137946316878) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029675210) (lf 8117396129536604045320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 909828284765143096) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570453523) (lf 819738699360550936) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 122605478903828) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040911047) (lf 909804096448970764) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 8560280153176907939914) (lf 3424567) (lf 3424567))) (node (node (lf 828750302635262088) (lf 1116978477548535836) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 532543) (lf 1004411579963850794) (lf 532543) (lf 532543)) (node (lf 9224480056519836713138) (lf 8560235087493820203028) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309929)) (node (node (lf 4362346525) (lf 1135006070465888308) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998050958) (lf 1099000918718709842) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615723) (lf 9002776811174164250662) (lf 8389615723) (lf 8389615723)) (lf 10939269160))) (node (node (node (lf 9740061023700435124228) (lf 1116994970222805008) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816619602099) (lf 1004384089891045384) (lf 102816619602099) (lf 102816619602099)) (node (lf 12839492374438441861196) (lf 1062924286098604040) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3326217) (lf 8707773031077955321912) (lf 3326217) (lf 3326217))) (node (node (lf 10182836929063844724740) (lf 1134990677303197720) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772715033) (lf 1044916484390510612) (lf 31339772715033) (lf 31339772715033)) (node (lf 16712016103) (lf 81367887282196) (lf 16712016103) (lf 16712016103)) (lf 3260743)) (node (node (lf 1286173) (lf 963869282075574312) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 1004418177973239864) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104664576181) (lf 91265370996772) (lf 139104664576181) (lf 139104664576181)) (lf 3375481)) (node (node (lf 1400995) (lf 100060658925622) (lf 1400995) (lf 1400995)) (node (lf 14698602707) (lf 1099000919389798492) (lf 14698602707) (lf 14698602707)) (node (lf 68727732084829) (lf 1044926379994873894) (lf 68727732084829) (lf 68727732084829)) (lf 100066497495094))) (node (node (node (lf 11476885643) (lf 1135020364117164048) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 990866691188293640) (lf 31339638579237) (lf 31339638579237)) (node (lf 106390194929471084095537184) (lf 747674506507878412) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490073) (lf 909835981346619452) (lf 3490073) (lf 3490073))) (node (node (lf 5838675991) (lf 85767007567900) (lf 5838675991) (lf 5838675991)) (node (lf 136901614280857) (lf 12818513956) (lf 136901614280857) (lf 136901614280857)) (node (lf 1639370194860933196) (lf 765693304540315668) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3293523)) (node (node (lf 121506840682645) (lf 113254932774952) (lf 121506840682645) (lf 121506840682645)) (node (lf 15637995657) (lf 909835982755938374) (lf 15637995657) (lf 15637995657)) (node (lf 16577880247) (lf 990893079265738788) (lf 16577880247) (lf 16577880247)) (lf 10939367491)) (node (node (lf 56628540203047) (lf 9298140900131284402234) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443482261) (lf 6567707497755597504520) (lf 16443482261) (lf 16443482261)) (node (lf 1139548161054703836) (lf 7453313361573549899818) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 117658683621452)))) (node (node (node (node (lf 1335435) (lf 1116976278524854288) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 1135020364117164108) (lf 58827831894059) (lf 58827831894059)) (node (lf 1549291054346977304) (lf 8560036922513145774088) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2023663) (lf 1098976173398392882) (lf 2023663) (lf 2023663))) (node (node (lf 13892706443) (lf 83567984312344) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 945832893937762316) (lf 101716973740181) (lf 101716973740181)) (node (lf 7047258149) (lf 7748461250260765179916) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 1099005860212703292) (lf 3244331) (lf 3244331))) (node (node (lf 84628054252200188107194376) (lf 837755297698627612) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311931) (lf 945860936248999974) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852679251) (lf 945837291111677972) (lf 7852679251) (lf 7852679251)) (lf 3490145)) (node (node (lf 1269903) (lf 113256140750894) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 1062972121162809418) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905775456441) (lf 127550328864804) (lf 136905775456441) (lf 136905775456441)) (lf 819744752848519196))) (node (node (node (lf 13355786375) (lf 138546786926608) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 9150566962934502342742) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956382669815962) (lf 891787497708158984) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 1044936275599523896) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 9297996766251510611992) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1004403881905946644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15503777959) (lf 990868890010189836) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 9003074068540780544074) (lf 3277117) (lf 3277117))) (node (node (lf 3959660571) (lf 963856088607408156) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 1099000916034355242) (lf 1564859) (lf 1564859)) (node (lf 68727597867061) (lf 1044916484390453268) (lf 68727597867061) (lf 68727597867061)) (lf 3244397)) (node (node (lf 6509830169) (lf 98962489573428) (lf 6509830169) (lf 6509830169)) (node (lf 6510206993) (lf 127556167467096) (lf 6510206993) (lf 6510206993)) (node (lf 8255135803) (lf 8707664934791293583398) (lf 8255135803) (lf 8255135803)) (lf 138549404860456))) (node (node (node (lf 10201669766) (lf 117653516058640) (lf 10201669766) (lf 10201669766)) (node (lf 133603213615283) (lf 1004393985495842824) (lf 133603213615283) (lf 133603213615283)) (node (lf 139103053766813) (lf 9003056017858387312648) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293453) (lf 8560235107285029503032) (lf 3293453) (lf 3293453))) (node (node (lf 99516071190675) (lf 963853889584152600) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 1098983322371915796) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315742763) (lf 990873288056274964) (lf 7315742763) (lf 7315742763)) (lf 3195211)) (node (node (lf 51131384569877) (lf 100060658843688) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 1044940129259290680) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712114357) (lf 1098969576328445988) (lf 16712114357) (lf 16712114357)) (lf 3539321)) (node (node (lf 10773132748219717271556) (lf 100062001201206) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14698569875) (lf 1099005867393450088) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366077) (lf 8707773021182350671910) (lf 68727329366077) (lf 68727329366077)) (lf 102265520652346))) (node (node (node (lf 1155085) (lf 119853210615824) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 1062954524547579912) (lf 33538661834773) (lf 33538661834773)) (node (lf 876647) (lf 990868890009763852) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 111056580591676) (lf 3522845) (lf 3522845))) (node (node (lf 12282175639) (lf 1116978477548240924) (lf 12282175639) (lf 12282175639)) (node (lf 136351858475160) (lf 122610311200804) (lf 136351858475160) (lf 136351858475160)) (node (lf 1941739) (lf 801722101559345172) (lf 1941739) (lf 1941739)) (lf 3539287)) (node (node (lf 8117288054694580748428) (lf 136347495530536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033081294923) (lf 108858027212870) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150697582724241866934) (lf 108856349261860) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 98966985670672)) (node (node (lf 126455045701766) (lf 117653516156992) (lf 126455045701766) (lf 126455045701766)) (node (lf 48934106587207) (lf 8117233999950018412552) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056879) (lf 990885382684377130) (lf 1056879) (lf 1056879)) (lf 138549404860492))))) (node (node (node (node (node (lf 155653) (lf 1117010366271782998) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 113256140750912) (lf 57727112241189) (lf 57727112241189)) (node (lf 103367511432038939215052822) (lf 828737101985251336) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974959) (lf 1044928579018358826) (lf 974959) (lf 974959))) (node (node (lf 9887797112474236461066) (lf 702645107438092312) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33538930286629) (lf 1004384090159480844) (lf 33538930286629) (lf 33538930286629)) (node (lf 942115) (lf 6789149493632830849036) (lf 942115) (lf 942115)) (node (lf 3195173) (lf 115454627168316) (lf 3195173) (lf 3195173))) (node (node (lf 14429642887) (lf 6715425576528734748700) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232299) (lf 1004396186532397094) (lf 67624059232299) (lf 67624059232299)) (node (lf 1958119) (lf 828743699323617300) (lf 1958119) (lf 1958119)) (lf 3342681)) (node (node (lf 270363) (lf 1117010363385823272) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 1044957722384859206) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528306077785) (lf 129749620326436) (lf 66528306077785) (lf 66528306077785)) (lf 119857706909712))) (node (node (node (lf 2483101701) (lf 85767007469584) (lf 2483101701) (lf 2483101701)) (node (lf 15771984011) (lf 119853210615884) (lf 15771984011) (lf 15771984011)) (node (lf 104576584825608357357895706) (lf 8707664918298619166728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 1062947375842787378) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10035172900632860393480) (lf 1134990677302902808) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 990868890211549196) (lf 134152768102578) (lf 134152768102578)) (node (lf 7449944167) (lf 9002839847275296391180) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 1098987168514900038) (lf 3162419) (lf 3162419))) (node (node (lf 101715631349909) (lf 85768349941788) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311925) (lf 1004423674323501094) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443662547) (lf 1098959680723976212) (lf 16443662547) (lf 16443662547)) (lf 3260771)) (node (node (lf 1826967) (lf 837768491838160948) (lf 1826967) (lf 1826967)) (node (lf 7315496973) (lf 122609640079442) (lf 7315496973) (lf 7315496973)) (node (lf 9445854497302812360888) (lf 1062977062656868388) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 89620667269148))) (node (node (node (lf 13356032135) (lf 98961147199504) (lf 13356032135) (lf 13356032135)) (node (lf 32439150206995) (lf 9298276025712291807322) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725718605901) (lf 1044909887320457224) (lf 68725718605901) (lf 68725718605901)) (node (lf 3318163) (lf 8117459206319666413624) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 1116976278525181976) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 945837291984273428) (lf 1515577) (lf 1515577)) (node (lf 1621361843598311524) (lf 8707854071681992327180) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473729) (lf 1062977062656868440) (lf 3473729) (lf 3473729))) (node (node (lf 12550643867) (lf 1134992876326617116) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 105015306551346) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13724936103172250681396) (lf 8707908119275567382548) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3482023)) (node (node (lf 10805805208) (lf 963869282746941492) (lf 10805805208) (lf 10805805208)) (node (lf 1728595) (lf 129757338239064) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 8560118003799113007142) (lf 16846315739) (lf 16846315739)) (lf 98966985769012))) (node (node (node (lf 5033517067) (lf 117653516156944) (lf 5033517067) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 1004411577682149384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 7305577262904345001996) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 1062950674377670712) (lf 3178773) (lf 3178773))) (node (node (lf 99516339658901) (lf 9298140881439586730008) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953443865) (lf 122607492284452) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040943787) (lf 6789149498030877360148) (lf 16040943787) (lf 16040943787)) (lf 3244369)) (node (node (lf 85837127663781805736280076) (lf 1135009369000722472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503909063) (lf 6376063036) (lf 15503909063) (lf 15503909063)) (node (lf 8121147447) (lf 990889780730806308) (lf 8121147447) (lf 8121147447)) (lf 3506557)) (node (node (lf 1368103) (lf 1116994970222854202) (lf 1368103) (lf 1368103)) (node (lf 1810643) (lf 6789032397843495747592) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 8560280133385698639910) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 113260637044800)))) (node (node (node (node (lf 155655) (lf 138549404860512) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 136347495694400) (lf 31338833158153) (lf 31338833158153)) (node (lf 1108007568553853078) (lf 1044909887320260616) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 828760191998033970) (lf 2105583) (lf 2105583))) (node (node (lf 10470137994) (lf 8043483061248158040088) (lf 10470137994) (lf 10470137994)) (node (lf 64325255864357) (lf 1004393985764278284) (lf 64325255864357) (lf 64325255864357)) (node (lf 1892515) (lf 8117315066942334484492) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 127550328864828) (lf 3326245) (lf 3326245))) (node (node (lf 31337759285257) (lf 8043591149838238384156) (lf 31337759285257) (lf 31337759285257)) (node (lf 855786745484361882) (lf 1004403883113906214) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1958125) (lf 828743701202665492) (lf 1958125) (lf 1958125)) (lf 3539291)) (node (node (lf 86441664369572614215221262) (lf 138546787385384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119860593516682) (lf 1099000917913403462) (lf 119860593516682) (lf 119860593516682)) (node (lf 66527500640313) (lf 1062958370958917668) (lf 66527500640313) (lf 66527500640313)) (lf 819744752580083736))) (node (node (node (lf 1105927) (lf 98959536488464) (lf 1105927) (lf 1105927)) (node (lf 1941675) (lf 138546787385420) (lf 1941675) (lf 1941675)) (node (lf 138003542139035) (lf 7453313342881852227592) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067521) (lf 9003056040948131495986) (lf 8658067521) (lf 8658067521))) (node (node (lf 3422740499) (lf 7896017195049270280216) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796967) (lf 1062972117002059788) (lf 31339772796967) (lf 31339772796967)) (node (lf 6912794663) (lf 1062926485121630220) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 1044946171204403274) (lf 3326259) (lf 3326259))) (node (node (lf 828750302635278484) (lf 963856087936237596) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11658900736126696767540) (lf 1062972118746890278) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16846315731) (lf 909808494495481876) (lf 16846315731) (lf 16846315731)) (lf 3211625)) (node (node (lf 1318945) (lf 9297996781644673400884) (lf 1318945) (lf 1318945)) (node (lf 7449731143) (lf 1044957723190165586) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410180968632) (lf 7453250308979743342630) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1134996726765027356))) (node (node (node (lf 22541129293829) (lf 100060658843664) (lf 22541129293829) (lf 22541129293829)) (node (lf 92487031301390908245950482) (lf 12818571352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555702301) (lf 8560199052099731406856) (lf 53332555702301) (lf 53332555702301)) (node (lf 3227913) (lf 909828285704781880) (lf 3227913) (lf 3227913))) (node (node (lf 83417800140907063963435012) (lf 981868287690899480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558569) (lf 122605479329812) (lf 35737953558569) (lf 35737953558569)) (node (lf 1621361843598295080) (lf 747678904554389524) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3162439) (lf 9003074085033454960744) (lf 3162439) (lf 3162439))) (node (node (lf 12550627467) (lf 837768490630152232) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 1098976173398679602) (lf 680003) (lf 680003)) (node (lf 16712114419) (lf 828753594659684388) (lf 16712114419) (lf 16712114419)) (lf 3309941)) (node (node (lf 352291) (lf 1116991671688233012) (lf 352291) (lf 352291)) (node (lf 12470512451469747699730) (lf 1044957723861254236) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846119099) (lf 909818389160493094) (lf 16846119099) (lf 16846119099)) (lf 1135006070465912884))) (node (node (node (lf 13624254603) (lf 138546787221520) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 105012487979016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 8559955859918876213260) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 9003002001051137835064) (lf 3293461) (lf 3293461))) (node (node (lf 810733705035423890) (lf 810733698323644444) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107974297) (lf 122608834625572) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224444023324234301610) (lf 8707610881700160389140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195219)) (node (node (lf 121506572230805) (lf 6442975272) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442438) (lf 127558314950716) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712130775) (lf 101159096746020) (lf 16712130775) (lf 16712130775)) (lf 3408255)) (node (node (lf 30239321546759) (lf 1116994970222952506) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728661) (lf 8559919828922833928200) (lf 1728661) (lf 1728661)) (node (lf 1153060609606975724) (lf 9003056034351061729318) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 138549404860480)))) (node (node (node (node (lf 1204359) (lf 83567984181264) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378440712) (lf 981897974504865868) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 66526426882073) (lf 747672308961034248) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056431) (lf 990889780730888242) (lf 2056431) (lf 2056431))) (node (node (lf 3154239499) (lf 810731499300388888) (lf 3154239499) (lf 3154239499)) (node (lf 64325524299797) (lf 1004411577950584844) (lf 64325524299797) (lf 64325524299797)) (node (lf 133056612319394) (lf 828739301277106188) (lf 133056612319394) (lf 133056612319394)) (node (lf 3424553) (lf 1062970465587003452) (lf 3424553) (lf 3424553))) (node (node (lf 84628054252200188107210772) (lf 819740898383806492) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 1004411579695415334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2105577) (lf 9002839851673342902292) (lf 2105577) (lf 2105577)) (lf 3318163)) (node (node (lf 1564833) (lf 113254932774958) (lf 1564833) (lf 1564833)) (node (lf 6241755211) (lf 122609103208522) (lf 6241755211) (lf 6241755211)) (node (lf 113643749955258445145505848) (lf 1062964968028782628) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1116982327987077144))) (node (node (node (lf 9597689991) (lf 117653515862032) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 981897974907617358) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191345281055680184474) (lf 8560117987306438590472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 945857082320977976) (lf 2105597) (lf 2105597))) (node (node (lf 10134659219) (lf 819738700165857304) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 860278798225293332) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040911015) (lf 8117477196528920117260) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 8707854105766852788298) (lf 3506487) (lf 3506487))) (node (node (lf 1269787) (lf 1134992876326453276) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 105014769680426) (lf 516155) (lf 516155)) (node (lf 2007157) (lf 8707809040083765051412) (lf 2007157) (lf 2007157)) (lf 3342697)) (node (node (lf 6509830173) (lf 927840484519936052) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998018190) (lf 120959097602136) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615707) (lf 801731997163995174) (lf 8389615707) (lf 8389615707)) (lf 10939367464))) (node (node (node (lf 9740061028098481635332) (lf 1135009369000722448) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617462112403) (lf 105012487553032) (lf 100617462112403) (lf 100617462112403)) (node (lf 12839492372788972978204) (lf 1098953083654438920) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3178765) (lf 9002920936257845018680) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931262867980292) (lf 7896134288639582126104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136297) (lf 1044957719029415956) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040041) (lf 891794094777729044) (lf 2040041) (lf 2040041)) (lf 3293511)) (node (node (lf 15944730714125) (lf 98962489376808) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883271) (lf 105015709204536) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443662517) (lf 990883183660941348) (lf 16443662517) (lf 16443662517)) (lf 3424633)) (node (node (lf 1466531) (lf 1116992771199598646) (lf 1466531) (lf 1466531)) (node (lf 16309215443) (lf 1062977070374420584) (lf 16309215443) (lf 16309215443)) (node (lf 70926889558077) (lf 1062940778772791334) (lf 70926889558077) (lf 70926889558077)) (lf 981884785264377910))) (node (node (node (lf 13624369291) (lf 117654187327504) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579221) (lf 1004423672310235144) (lf 31339638579221) (lf 31339638579221)) (node (lf 843877) (lf 828739301008506892) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 108857557303356) (lf 3375389) (lf 3375389))) (node (node (lf 5838921751) (lf 963856087935942684) (lf 5838921751) (lf 5838921751)) (node (lf 101717040857240) (lf 6376063012) (lf 101717040857240) (lf 101717040857240)) (node (lf 1639378441399517260) (lf 8560054943508725055508) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3342675)) (node (node (lf 121506840682637) (lf 117653516156968) (lf 121506840682637) (lf 121506840682637)) (node (lf 1908873) (lf 1004413780866187334) (lf 1908873) (lf 1908873)) (node (lf 16577781975) (lf 1044936275599491108) (lf 16577781975) (lf 16577781975)) (lf 89620398407696)) (node (node (lf 88859811120682653817520134) (lf 1135009369001033786) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2007189) (lf 6789068426640514777096) (lf 2007189) (lf 2007189)) (node (lf 1153060609204256988) (lf 828755795830571050) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 119857706909772)))) (node (node (node (node (lf 1335443) (lf 85764591550480) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 981902372551442508) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1549304248486510616) (lf 8707610875103090622472) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2023647) (lf 9002902918560800620594) (lf 2023647) (lf 2023647))) (node (node (lf 13892706439) (lf 927825091356852248) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025331) (lf 1004418175020449804) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852630117) (lf 828739303156154380) (lf 7852630117) (lf 7852630117)) (node (lf 3260715) (lf 1099008059235991612) (lf 3260715) (lf 3260715))) (node (node (lf 84122774184073) (lf 837755299040804892) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064504349) (lf 1004418176765280294) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852679219) (lf 81369766526996) (lf 7852679219) (lf 7852679219)) (lf 3514795)) (node (node (lf 1564827) (lf 6863008549512073887796) (lf 1564827) (lf 1564827)) (node (lf 51132458688525) (lf 1098989367538212938) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303956283577) (lf 129749620555812) (lf 141303956283577) (lf 141303956283577)) (lf 837759151358033948))) (node (node (node (lf 11208351879) (lf 5100650512) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1135024762163822678) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 909801896486076424) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 1062950674377441336) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 83567984508952) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 122605479100436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076870068535266164902) (lf 1044912086343942156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 8707908153360427843666) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 981870487116922908) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 860288695843356722) (lf 1564855) (lf 1564855)) (node (lf 66528306044981) (lf 1062930883168370708) (lf 66528306044981) (lf 66528306044981)) (lf 3260781)) (node (node (lf 4362346513) (lf 1116991671688069172) (lf 4362346513) (lf 4362346513)) (node (lf 6510190609) (lf 127550328922200) (lf 6510190609) (lf 6510190609)) (node (lf 16980599027) (lf 9002812839971183280166) (lf 16980599027) (lf 16980599027)) (lf 10939367470))) (node (node (node (lf 1138699) (lf 6442975248) (lf 1138699) (lf 1138699)) (node (lf 133602810945683) (lf 860288693024784392) (lf 133602810945683) (lf 133602810945683)) (node (lf 16980353181) (lf 666609713080860684) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 8707809059874974351416) (lf 3326221) (lf 3326221))) (node (node (lf 10268876947) (lf 9150548914451132366872) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023605) (lf 1098959680724262932) (lf 66524816023605) (lf 66524816023605)) (node (lf 7181262891) (lf 1044916484390027284) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 51131384569869) (lf 1116992771199516712) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 1098983324787834936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980549813) (lf 990885382684229668) (lf 16980549813) (lf 16980549813)) (lf 3187075)) (node (node (lf 10773348927599102173218) (lf 1116992771199696950) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16309182611) (lf 1099008059235991647) (lf 16309182611) (lf 16309182611)) (node (lf 68727329235005) (lf 945847187119161382) (lf 68727329235005) (lf 68727329235005)) (lf 102265520750650))) (node (node (node (lf 15944059559947) (lf 1135026961187029008) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524299827) (lf 1062924286098661384) (lf 64325524299827) (lf 64325524299827)) (node (lf 942183) (lf 1044912086343516172) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 990902974870536252) (lf 3359007) (lf 3359007))) (node (node (lf 14429659287) (lf 1134992876326158364) (lf 14429659287) (lf 14429659287)) (node (lf 136351858458776) (lf 127556167467044) (lf 136351858458776) (lf 136351858458776)) (node (lf 2072813) (lf 801722103438393364) (lf 2072813) (lf 2072813)) (lf 3178841)) (node (node (lf 990879889489084564) (lf 138546787221544) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385855918146) (lf 122608834773062) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2039929) (lf 115454224334884) (lf 2039929) (lf 2039929)) (lf 100066497314832)) (node (node (lf 1035927981061849222) (lf 119852807848000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106587159) (lf 8559955857719852957704) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056863) (lf 1044928579018129450) (lf 1056863) (lf 1056863)) (lf 981897979403911246))))) (node (node (node (node (node (lf 286725) (lf 119857706958938) (lf 286725) (lf 286725)) (node (lf 31338833174537) (lf 1117005965339246656) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553951430) (lf 74770817515528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 1062942977796276266) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9887797112474035109892) (lf 6862891440528599253016) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538930286613) (lf 105012755988492) (lf 33538930286613) (lf 33538930286613)) (node (lf 106994141370981130044981282) (lf 747674507984289804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 990907372917112892) (lf 3227941) (lf 3227941))) (node (node (lf 14429905047) (lf 6862999529118679597084) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 860285396503117862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1958095) (lf 7305739396888977145876) (lf 1958095) (lf 1958095)) (lf 3359067)) (node (node (lf 270359) (lf 119853210615848) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 1062958370959122502) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306077753) (lf 134148203708452) (lf 66528306077753) (lf 66528306077753)) (lf 10939531280))) (node (node (node (lf 1409392645) (lf 85768349646864) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022219) (lf 1117012562409111628) (lf 129205167022219) (lf 129205167022219)) (node (lf 104576584825607806998102042) (lf 9002812823478508863496) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105473) (lf 1098976173398622258) (lf 2105473) (lf 2105473))) (node (node (lf 1204243) (lf 6715425574329711493144) (lf 1204243) (lf 1204243)) (node (lf 134152566751380) (lf 1004423672578670604) (lf 134152566751380) (lf 134152566751380)) (node (lf 7986815079) (lf 76971720015884) (lf 7986815079) (lf 7986815079)) (node (lf 3227955) (lf 8707908146763358076998) (lf 3227955) (lf 3227955))) (node (node (lf 101715094446217) (lf 1116978477548437532) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311901) (lf 1044940128051331110) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443662515) (lf 891794095985967124) (lf 16443662515) (lf 16443662515)) (lf 3309923)) (node (node (lf 1564815) (lf 7600896326860307644468) (lf 1564815) (lf 1564815)) (node (lf 59929625468941) (lf 990907373118521426) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153058410315284664) (lf 1099005860212703268) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 85767007789084))) (node (node (node (lf 7305658333200028598407) (lf 98962489376784) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225878470707) (lf 1135043453861691488) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398229021) (lf 1062924286098374664) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 8560181064089500958776) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 1134990677303099416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 1004418175557320724) (lf 35737953558581) (lf 35737953558581)) (node (lf 13282196222757368004648) (lf 8707908114877520871436) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506497) (lf 1099005860212703320) (lf 3506497) (lf 3506497))) (node (node (lf 14698127515) (lf 9298275991627431346204) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 1004423675128807474) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13724918087124272316468) (lf 9003056024455457079316) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3178869)) (node (node (lf 1335331) (lf 9298122882434240004148) (lf 1335331) (lf 1335331)) (node (lf 50033618214931) (lf 134153237332056) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315707) (lf 8707691956389057855526) (lf 16846315707) (lf 16846315707)) (lf 98966985867316))) (node (node (node (lf 9597722763) (lf 119852807847952) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 909832137216704520) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 7748299120674179547148) (lf 778327) (lf 778327)) (node (lf 3195157) (lf 1098979471933505592) (lf 3195157) (lf 3195157))) (node (node (lf 10537345173) (lf 1116976278525444120) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023593) (lf 105015708942372) (lf 66524816023593) (lf 66524816023593)) (node (lf 16846250187) (lf 747678906030800916) (lf 16846250187) (lf 16846250187)) (lf 3260753)) (node (node (lf 85837127663780156267462668) (lf 5100797992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430036103) (lf 14965997628) (lf 14430036103) (lf 14430036103)) (node (lf 7986667575) (lf 1044932977064558628) (lf 7986667575) (lf 7986667575)) (lf 3539325)) (node (node (lf 30239724216359) (lf 1135009369000771642) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443482323) (lf 630578718649188360) (lf 16443482323) (lf 16443482323)) (node (lf 114852565098911132447113276) (lf 8707854085975643488294) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 119857706909760)))) (node (node (node (node (lf 155659) (lf 83565568262160) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 138546787385408) (lf 57728185999397) (lf 57728185999397)) (node (lf 9076798001593970114710) (lf 1062924286098178056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 828760193877082162) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 702645111196188696) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 801717705861644300) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990891) (lf 8560036924712169029644) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 129749620555836) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 810733701276532764) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004372998078634) (lf 105014501015590) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1958121) (lf 8117396136133673811988) (lf 1958121) (lf 1958121)) (lf 3195229)) (node (node (lf 1319067) (lf 1135043453861691432) (lf 1319067) (lf 1319067)) (node (lf 128656686538890) (lf 1004418179181199434) (lf 128656686538890) (lf 128656686538890)) (node (lf 113643749955258445950943288) (lf 1098987168514752548) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89620398833688))) (node (node (node (lf 2617319431) (lf 4295294992) (lf 2617319431) (lf 2617319431)) (node (lf 15906201741) (lf 1135043453861691468) (lf 15906201741) (lf 15906201741)) (node (lf 138003407855819) (lf 7748461248061741924360) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 9003074055346641010738) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570224147) (lf 810731502253277208) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 1098955282677751820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577798375) (lf 1098955282677465100) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 1062960569982320714) (lf 3424565) (lf 3424565))) (node (node (lf 828746454143238280) (lf 981870486714155036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658900736126696718364) (lf 1098983323579875366) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16846315699) (lf 8560199058696801173524) (lf 16846315699) (lf 16846315699)) (lf 3228009)) (node (node (lf 2214830105) (lf 98961147297844) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998051014) (lf 1062964968028889170) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056315) (lf 8117333095634495160358) (lf 2056315) (lf 2056315)) (lf 98966985670696))) (node (node (node (lf 22541666230281) (lf 102258876825616) (lf 22541666230281) (lf 22541666230281)) (node (lf 92487031319405306755432466) (lf 860264503768612872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057693) (lf 945830694444744712) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 8117477220718175928376) (lf 3260681) (lf 3260681))) (node (node (lf 10182728842672787832836) (lf 83569326784536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 990873288258060308) (lf 35737953558553) (lf 35737953558553)) (node (lf 16712016103) (lf 801722100888141844) (lf 16712016103) (lf 16712016103)) (lf 3211591)) (node (node (lf 14698111115) (lf 98960341893160) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 105015708975160) (lf 1630279) (lf 1630279)) (node (lf 136905641320629) (lf 91263491948580) (lf 136905641320629) (lf 136905641320629)) (lf 3342709)) (node (node (lf 417827) (lf 1135006070466150452) (lf 417827) (lf 417827)) (node (lf 12470512453668770955282) (lf 1062972122370768988) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298289549712696230074) (lf 91265371176998) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 837769597188259894))) (node (node (node (lf 11476787339) (lf 963883575726948368) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 74773166751752) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 8707529812508821061644) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 8707908139066776682552) (lf 3326229) (lf 3326229))) (node (node (lf 1237015) (lf 837755296490520604) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 115455096930340) (lf 136901614297269) (lf 136901614297269)) (node (lf 1941613) (lf 9002758786880050085908) (lf 1941613) (lf 1941613)) (lf 3227987)) (node (node (lf 121506572230797) (lf 136347495432232) (lf 121506572230797) (lf 121506572230797)) (node (lf 1908935) (lf 134148203995196) (lf 1908935) (lf 1908935)) (node (lf 16712130743) (lf 909828284765110308) (lf 16712130743) (lf 16712130743)) (lf 3539327)) (node (node (lf 56628540153895) (lf 1135009369000869946) (lf 56628540153895) (lf 56628540153895)) (node (lf 2007261) (lf 9002641686692668473352) (lf 2007261) (lf 2007261)) (node (lf 1153060609606975708) (lf 9003074048749571244070) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 138546787147840)))) (node (node (node (node (lf 1335431) (lf 963853888912556048) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 113256140750924) (lf 1400875) (lf 1400875)) (node (lf 66526963769369) (lf 747672310840082440) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056415) (lf 1044932977064640562) (lf 2056415) (lf 2056415))) (node (node (lf 3154239495) (lf 819738698689347608) (lf 3154239495) (lf 3154239495)) (node (lf 64324987297813) (lf 909804096918732812) (lf 64324987297813) (lf 64324987297813)) (node (lf 7315726437) (lf 7305739392490930634764) (lf 7315726437) (lf 7315726437)) (node (lf 3506473) (lf 1098999263142838332) (lf 3506473) (lf 3506473))) (node (node (lf 84628054252196339615170568) (lf 819740899189112860) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026805) (lf 909832139229970470) (lf 35738222026805) (lf 35738222026805)) (node (lf 140753462198504) (lf 891794094777925652) (lf 140753462198504) (lf 140753462198504)) (lf 3408225)) (node (node (lf 1826977) (lf 6443073582) (lf 1826977) (lf 1826977)) (node (lf 7315497035) (lf 1004423676739420234) (lf 7315497035) (lf 7315497035)) (node (lf 113643749955257345633878072) (lf 1098993765584617508) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 89620666974236))) (node (node (node (lf 10134560903) (lf 6442778640) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 1117005965339394126) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029675162) (lf 8707691939896383438856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 101160975827000) (lf 2105593) (lf 2105593))) (node (node (lf 10403094675) (lf 9150404799263056248856) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1004393986301149204) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577781959) (lf 9002920912068589207564) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 8707908148962381332554) (lf 3359035) (lf 3359035))) (node (node (lf 1946378259) (lf 7896134290838605381660) (lf 1946378259) (lf 1946378259)) (node (lf 516151) (lf 122606955724842) (lf 516151) (lf 516151)) (node (lf 68727597867123) (lf 9002956945263654748180) (lf 68727597867123) (lf 68727597867123)) (lf 3178861)) (node (node (lf 2214797329) (lf 963869282075770932) (lf 2214797329) (lf 2214797329)) (node (lf 6510207053) (lf 120952655151192) (lf 6510207053) (lf 6510207053)) (node (lf 8389615675) (lf 7453286337776762372134) (lf 8389615675) (lf 8389615675)) (lf 119857706909736))) (node (node (node (lf 9740061028098951421956) (lf 5100797968) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 133602945179827) (lf 122604673597448) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980353243) (lf 8560280116893024223240) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 945857082723811384) (lf 3244301) (lf 3244301))) (node (node (lf 10182836931263069331460) (lf 927825092565123096) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279136281) (lf 1062930883168428052) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925227) (lf 945837291111481364) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 33537050976269) (lf 1135006070465789992) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 122607895248952) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980582645) (lf 1044926379994693668) (lf 16980582645) (lf 16980582645)) (lf 3449251)) (node (node (lf 29139809902597) (lf 1135007169977516086) (lf 29139809902597) (lf 29139809902597)) (node (lf 14430134419) (lf 1099005865245966440) (lf 14430134419) (lf 14430134419)) (node (lf 70926889492541) (lf 1098969576328626214) (lf 70926889492541) (lf 70926889492541)) (lf 100066497658934))) (node (node (node (lf 13624500363) (lf 1117010363385823248) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 1044909887320743944) (lf 64325255864371) (lf 64325255864371)) (node (lf 876645) (lf 76969840771084) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 1044943972181000252) (lf 3391773) (lf 3391773))) (node (node (lf 10268893331) (lf 981870486713860124) (lf 10268893331) (lf 10268893331)) (node (lf 136351858475188) (lf 14965997604) (lf 136351858475188) (lf 136351858475188)) (node (lf 13429788191944845590604) (lf 9002776801278559600660) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3424599)) (node (node (lf 121506572181645) (lf 119852807847976) (lf 121506572181645) (lf 121506572181645)) (node (lf 15570878600) (lf 945864779774967878) (lf 15570878600) (lf 15570878600)) (node (lf 16577781943) (lf 1062950674377408548) (lf 16577781943) (lf 16577781943)) (lf 10939072528)) (node (node (lf 100066766635142) (lf 9298276008120105762874) (lf 100066766635142) (lf 100066766635142)) (node (lf 134155184259220) (lf 666607515668217864) (lf 134155184259220) (lf 134155184259220)) (node (lf 1056891) (lf 8560118005998136262698) (lf 1056891) (lf 1056891)) (lf 10939531340)))) (node (node (node (node (lf 89070240874630) (lf 810733698323546128) (lf 89070240874630) (lf 89070240874630)) (node (lf 10994736881380117200906) (lf 117654187327564) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794139) (lf 9002758780282980319240) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 9002920932959310135346) (lf 2023615) (lf 2023615))) (node (node (lf 113259295359110) (lf 963853888912687128) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702322573461) (lf 105012756414476) (lf 134702322573461) (lf 134702322573461)) (node (lf 7315693605) (lf 8117396131735627300876) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 8560199086184591867974) (lf 3309867) (lf 3309867))) (node (node (lf 101715094462613) (lf 9150422815860589019164) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570860085) (lf 105014501244966) (lf 68723570860085) (lf 68723570860085)) (node (lf 7718199347) (lf 990873288056471572) (lf 7718199347) (lf 7718199347)) (lf 3162467)) (node (node (lf 1826971) (lf 819754092523339828) (lf 1826971) (lf 1826971)) (node (lf 59928551710733) (lf 1099000918181838922) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641238713) (lf 134148203937828) (lf 136905641238713) (lf 136905641238713)) (lf 89620667170844))) (node (node (node (lf 13355835527) (lf 113254932529168) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 9298276023513268551766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555817037) (lf 945830694041911304) (lf 53332555817037) (lf 53332555817037)) (node (lf 3227907) (lf 1098979471933276216) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 927825091357048856) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 891794096455729172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1908841) (lf 1062926485121859596) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 9003074072938827055186) (lf 3375425) (lf 3375425))) (node (node (lf 6107389979) (lf 9150566931048665137180) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 891810589130145842) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727329300533) (lf 1098959680724205588) (lf 68727329300533) (lf 68727329300533)) (lf 3309933)) (node (node (lf 6509830161) (lf 1135006070465986612) (lf 6509830161) (lf 6509830161)) (node (lf 184724396556364) (lf 127558314950744) (lf 184724396556364) (lf 184724396556364)) (node (lf 16980599019) (lf 828753594928267302) (lf 16980599019) (lf 16980599019)) (lf 10939531310))) (node (node (node (lf 2885787659) (lf 136347495432208) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 1004403881100640264) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553297944732) (lf 6124985642184786214924) (lf 138553297944732) (lf 138553297944732)) (node (lf 3375377) (lf 9002956965054864048184) (lf 3375377) (lf 3375377))) (node (node (lf 99516339626131) (lf 9298122867041077215256) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638497305) (lf 1099000914557960212) (lf 31339638497305) (lf 31339638497305)) (node (lf 16846266603) (lf 1062930883167944724) (lf 16846266603) (lf 16846266603)) (lf 3293515)) (node (node (lf 85835946946058649289785356) (lf 102258876825640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14430101703) (lf 122608834625596) (lf 14430101703) (lf 14430101703)) (node (lf 1135043461982863540) (lf 828760191729549348) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3219847)) (node (node (lf 10773348921001831055364) (lf 1135007169977614390) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361377491) (lf 5460866824533992112136) (lf 133605361377491) (lf 133605361377491)) (node (lf 68726792364093) (lf 1044926379995103270) (lf 68726792364093) (lf 68726792364093)) (lf 102265520914490))) (node (node (node (lf 42333143965709) (lf 136347495694352) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 1098953083654496264) (lf 29140480991253) (lf 29140480991253)) (node (lf 843843) (lf 1098955282677268492) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 1044946171204288572) (lf 3490079) (lf 3490079))) (node (node (lf 12282159251) (lf 837755296490569756) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 129749620613156) (lf 1531963) (lf 1531963)) (node (lf 7449960495) (lf 8560090972305744085012) (lf 7449960495) (lf 7449960495)) (lf 3211609)) (node (node (lf 990879889489084556) (lf 113256140750888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99739700883462732043010058) (lf 990900776048754758) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528440393817) (lf 5906071588) (lf 66528440393817) (lf 66528440393817)) (lf 102265520603152)) (node (node (lf 1035927981061849222) (lf 6443073600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 65426915254343) (lf 9002677715489687502856) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007735) (lf 8560181056392919564330) (lf 1007735) (lf 1007735)) (lf 113260637192270))))))
set_option maxRecDepth 524288 in
private def p24423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181a392c7690c0d121e39284868e471c8c24347218e42121a38fc71f090d1a0639484868cff1c9c243418d8cfe063233ec6810319191e33e818c8023191c00846438c86004231fc63f002118e631c80109e1f072424e8f0e860f0cd41834309866a0c22213c465084d108e23284228807119c201440588ce10121bfc34b06fd0e0e1a5838286fb0d2c1be43cf869a0f3a239c46308e53e5e0e08fa297f70cec5fd41fd83a207f27bcc46d1ef13d6e0e98f96897712ec7ad4f418c663d027bbc4dd1eed3d762988f5c9f63127c78a4f0383aa3c0a79fc3351e7d3cc61a48f309e8f11ac7a34ef186763bc2219c46b08650b2e0ea82ca876311bc1d843af88de0eba1dac46f07690af619e82bc85830cf416042c3867a0b0a18ac33b06290c3e19d830e861b0cec18641f983a207e20ffc1d103fd09960ea826484d3075413441f783a207da207c46d081d1036236840c881711b420542bb867a0aea15fc33d057d09b60ea826c84cf0754133426b83aa09aa114c1d30451101e2368406881311b4204443b88d610ea21bc46b086d10d62358434887311ac21c4fa585e23e9277ec46d1df9060e0ea818289f3074427c47198e3219c63ab86709f5f03ec7d6c0e7025507ee25d81fa9f57122c2af46958eae1a5237cc71d0df11ace3ab86b29f5305140bc46938d421a4a7d3c66d0e990db602284bb06d93e9619e856f01f60afa7d1c4630c6611ca7d0cbeb0a2d3e6e07e8f9a8cf71b2c33d4f9983823e625fdc5c3061d2fae28285030929256619e80fb05751d563ab8754916722cc4ac889905a2225a4acc2e905ae2562459c2eb05aa0b9c459495d92ba2fac0ad815d17bd2fae5fd815717d525765fb8be702b2310a45bc95d116d3e7e0a1808b02f13e7631a84fd0bd93e6e236857506ca10327ccc4630c6611cc7a283449f2f13ac24a4f9599d632340ab8dd086230cec18849d58072016a4aec9d505ca0b3c4ae49d592de0b4c4ea48b7916e228c16688c49f27005402d4f91829a0c4a0fec03903f93e3e25c84b50c4909360e7824c9e7718d479d4f8d895200c47c5c4cb00aa3e2639986518e2a19427c3c1d1096207e27c2c091047d0c4e19d83129f070cec2e183129f0318a429d85e29ef73dec7bf441d87f610727bfc1cd00be087a7bec4db039a017c7b2821f1ef71a6432a4f7981fa102a0c7c18f033204aa7bbc1cd00ca087a7bac18f033204c27b9c0ab00560a5c77f8f719df2034a336c7150cd93dbe28a850f0c4919be35e866e9edb122424585ce9dbf12ec76f4f6b8c5a0d0a2fac08b0bea00f400f4f69893a3d9e0128f109ecb017c78f4f1b893a3c6a7b1c51d0152034c12681330cc93d86237846d06d916862cd85a10c493d7e08780d28d4b019410e41338eba1a92097c12f032204ca7aec0c507c53d061998f4083f7074402281fa9eb70acc76f4f5980da0e327abc14702860e327aac6bf0d431dac35046778ec619da2dec5bf0b7a12527a9c1d103f53d46036838e9dbf074476f4f4f89ce0e3c1c5801b0b8a12527a6c5c108b617c27a5c13d08493d2603683909e8f17141ec84369e8b1b1c38dc71d0e353d0e19b82cd1e8307041a34f3f8b7604fc1834f3d8676172c79dc5030c493ce6235833b0b9a189279bc4d30b45060e29880c504d106060c0818f03053cd617282d313a53cce24d81e09e6312b4019835c9e5f01cc246848904523cb60a4801e9e57077c794c0530c971a142d6c75f0c9516a62d6860b0b513c9e31a85ea9e4b13d4791c73b0d0d3c8610881de9e3f00841d28f1d8142020a78dc5db09ed3c6624387370eba1c7a78bc5d90a9107760e481dc9e2b072401481e29e2713642794f1183923c3e14981e29e1b136c2794f0b838604b239dc7510e753c261498f078bb61522320c6410e961522782c123023a06aa781c52f0b9a09aa780c0ab01a93bfe250829703c53bf62bc810708153bee06a8ef98d1219ae3a1866a8db31b643ae86549def03cc2b181190b2a1d4e339871d0eb11ac619b80f10aca0ac42ca86b10ed61d4a27cc4b1056e01040fe44f589f211dc27a4ef589b20e6c27b4ef389d601dc1c74ef18b960c3a775c47b099102d605b80b503553b4e352875d0e8d1a3e778868e8beb05ac0b8808b035602d476945f38be618242fa4ed383a2023400f816b02e23b4a774c00900063ba21d9c46f07651b5638a86d48d9b1d7436c463b8c761b32003c007000a09f47754ef18eba1caa777c2311b391a663ae86989ddb1b3c36d46df89b61b7a378c6410de11cb6254835a8c7b18f43964eeb8602147412746a98c821aa2367c63d0d9d3ba626c83808dbf1cdc27b46458d3e191436f4ee78eba1a3a353c6a70d371d4434d47458956132a330c7450cc13b960808105003d3b8e08180ff003d3b8607c80f7003d3b7e02281fc868b0ccc1a242cb853602e413442c785960b7416382d912b90b2e16589d5059225ba165c2cb05c2256276ec191033205fa76dc8d11456104c5104ed98286051c1c84ed78326066c0bf4ed59cda0a4c6b941df8392077a13bced71daa09dc6c382731c353b5e76b828904e20a146b5427784ee0a346b04ed59daa3b5e76b827d0526357a76bcd7904f2384276acd6d1c1a0a0471f4ed3808206aa768ced11da600840128c5c9da73b445f8802917bd3b46011802700562f82767c1c10685) (q (ReplayFast.packedGroup 6 0xcf430f8273165e0a044cf894b03b22c2c17385a71091076619e906715c209cc59782810a3a076417a82f7021624140938ab5005622ca482c57d14b2009483b44cd8e521a22139cae103b20cf4482827f04e62ad458582f505ee049c2be859f14b22c9c0129069099a077a482d067120a2c3a4cec3ef1645241619e899f0676267430c8611032a0674180831b06322c0c4d08905045a08ac2f883f102f1229e17a8b0a912f41b417b41d983b22cbc2508ae083b32b840ec83f5156907668358a5920ce2c7c06481a3032a0cf4087812b112e0764453506ba0d60dd4593506b89362b82833d06f15c241c4835849b0942419a835c33d20e20bd48398127156a41e4570802b021641ac83fc0d320fb19ac34481e2a0f714742a3507986760cf405380a904ca2c1a839c33d20e20bd4570906f0afa41ac0d1833b032a29640958025203e2c1c8398b270b3e2cbc250851d20ef151c83ac74f0d1a078a839cae1004a41bc2be906b0936084438e84cd8d0a18f42665071a0de184430f85a7161641ac8399071059a2c7c4d8847107e70fcc5915071961641cc835907112aa41bc83580e70aae0fcc4768957089e2c8a839d06b161641c40d18195025941c683882cd05a622a2838c895059e253a837d06b067a212417b8b0b05a20b544a7506d8c22187c2d1506ba0ca2c1c5708279161d419619d833d20c941a6108828120cf2c9c2cf8b2ea0cb099c80f8527156a2cbc14b8ae0a0c70cf4830c03903ed100e20a8402a0bf0c943af505d8d92181a82dc3e1081d14ae297852aa0b326bc42183bd1361415e2db85e4a0ab00ac0ed44878de2121a829c025041a1284146864b80aa192c0f0505182a2173421b4fa39f460d1a183c13b0b6e0c1a2b3c56701ea0ac2827c44f02c9100e0798563080541363468680a097090429a82a6947f105c2098a3ea0930964188504785ae03c42b282b0a08b411473785891d9941162c2858d1ce1410e0ad815d18d1410612a8fcca07f1104449503d8376046281dc5630b2140e60a08178a06f105c76d40bf818602fc0d549418896113421f8940a06b0f4c2035033a066112c227888aa067234c2268892a06306e4192862d05b60d0a438d03110fe0edc4385031877a0ee451b502f8c5a16d42228fda9ff302742838ff8a05b0514189502b84de407c13b4f8583823e12814c0dd003d409e1e9840aa04b00bc0fa502383420b0a809d01302c54086810894308a228aa810c44f089624ca80fc0b904c94076083840ca03703f420650198c12183480bc439202b066c1d950138cf21ae2808c0fd1d9d403e0cd84388e4318f43904fe786763f9a806cf3b003d402e79d805a9e873d0c2395009988637441018d809fd713f47f550078ce21b0c1a350058d7a04f42da818d07fa108a801cc47200337541018d849fff3e1c7fecedf06ed3fee07d812c9fe708847f94ff986c60ed27fbc34502ca3fd633c86c69fe7097c00f4ff18282050c00f4fef828203840be4fed8c16184c2f8465d8cba1d027f5c5c30be13fa62b886249fcf171c188852b8a5618927f2c50104793f8e2658fe18c7a1a127efc5cb06253ef61938fbc9fbb18b47edc3450bca3f663a186c09faf036400f4fd581ce04ba7e9c63d0e713f461a1867302313f3e77182c09f9b03ec15f49cd8aa217aa4dec13f084921264e68849077a26f27e5c1931f9306840954fc781f60b027e2c0391ea53f0e2588f529f833e8c1a24fbf81e604627dec62d06893eee0a384389f7304f42248fb78b6a10927dac49f1f623ece79184f69f5f070c073817a9f5b05442e684389f47198c3634f858c660d127b9c12f01f60bda339c6730d8d3dae280823e9ec716d42114f5f81aa003c0434f4b834204c27a1c7430e2d3cee01a803703553cde070801e9e67190c33f4f178a0e0ed2788c01300b53c260e18fac9dff070c7d74ef78a0e145a767c35f08191d5e2da8756916f0314298826a9167073c7b1476f882a3bda3b6c0231ebd1ac616b86b08ed7127478b476989423c222dfc5bf1e751d8e19c8f848ec322cc45b475f86663daa3aec1c91ee51a9626e86a48eaf11947a5472d86921cb23a8c02b1dfd1d2e2508f108e3b072479947158c663d0a385c56b1e6d09260e7824883b707240ed434786660d1a11ec3390479087e0e6821e843b073410e435786920d5a1aec34906b90ac619b82b083eb072c0fa423f867208fa11cc33904710e061a58380855f0cdc157423b867208ea0f0c1c903c1078e0e481e284a3073c128424f839e093a125c1cf04951b2e1998ece86870ccc1a1434186660d0219fc333067d0f361a683cc86b30d241ac435b86920d6a1e4c34d07910f461a683d087970d341e5442588ca109233ec6cb0cf91b2636586c88d471b2c351418d8e3a063233cc71d0cf11af638e870a8cc71c7433146738e3a19ca008c6bd00211a3635e868c8cbb1af432e46538d7a194a356c6bd0d59190e38a86428e271c5438946e98e2a1ba232dc7150cb51bce38a86f28d5f1d5c35746f78eae1bda3a1c7630ec11c263b187088e4b1dac39246478ed6191a383c76b0e0d1ade3b586b68e531d0c3a547038e861c0a35dc7430d751c463a887108dcb1d4437246dd8ea21b7232bc7510cad1bfe3af86fe8dc71d7c371471f8eba1c7a31cc75d0c711bae3ae86ea8c0f1dbc30347278eda) (ReplayFast.packedGroup 6 0x25c83186b4961f02a414189011f4e1db2585c4171471240624c828312012c1e1ae847d07992c0e1ae83cd15c31bc43694ab589363f8c38e4a8b91c610fc47346418bba1902520c49909961cc43948541089611145204a598826290235ac6b5067a3e1c1bb4a4b882a105c43a487790ee206c209887e9327184419e861f1325275e24c85851f19274602a899d8b5a1a140ef499385f60bd42ad85a2922b02a413f90669203147411d47ef8c761cb23d0c6430d151da630c819d07d61aee1f784368d6b0cf476f46b18d621ad45e3858717751ad62c6858917ad1ac65aa8b5b0b0a2d722acc4d50b4507662708f48812f18640ce8097156a156459181d907420e8c1ca8b2b15162c5c03684e107220fb421b41d9812e2ad41fa86110ab22c8c0ec81a30c3e03a41f68b1f1636102c2388a1f119e0fec20a8b131db60dbc2d145d7893e078c7918ef48bab004c0464559812e0fc455a45438d0e1cec279432f9fea058a196c11300a90c0e2548356848f019426e8382812f1ac418186890e5207641378ae100561a2c33680d5065a025c1238b2e812f025c0ec826f13a215241938b0e848f2b8401586b103b209bc1238b2306061a2c33680d301aa1a0c0998097163e0444585829d161e2c1c18c824f0a3e0f9c58d432d95c2091c59184a107de2cba181cae1005607240ec826f03c61d4424d8b2f164e0dd4196424795c207241818b2f0ea22b84358802b03b209bc12343038d622b8401581d904de0c0c19682478d1619b4123432d94b22b8401580c903b209bc0d18195067a0cb424d8b2720aa0834585859f02560bea196cae103b209bc0f1432b8d16078a181c1d90346187c2ae83eb163e2c6c20586b50d622b8401581d904de035433286eb06e22c4c1fd8471143e0f2c2228a3c812f025c58742478d6a035211dc5850a8d025e2a180c9067606540ce8097160e0cac545817902ae24641808b03045a025c5838543019206540ce832b02f20cec545815712320c04181833d122a091c570832d164e126c0ec826f0056078c34486bb065e1e8448086830392292c1988b2b20de175c38f84a5094e08ea195c097160e0cac18087688657150c0ec8097160e15645978ae1065a2c9c24d826f0056078c34486bb0d0604cc358824f0656147c0ad8b1b07ce2c8a04bc0970ba91da61158b02812f2b841968b270936076413785430056078c345866d0d6203542ac8b2f15c20cb4593849b03b209bc2a1802b03c61a2c19080968bab0cec2ac8b2f15c20cb459381d9053a2c2c107895e8ab32b841968b270936076413785430056078c34487290d1619b4064853513a20a9c8488b1b1e02055c3b48a8b04622caa2a1c32d03b22ad42ac82a1164e175459789d105362c1c5878ae1093609bc2a18b030602421c1188a8b005241da2a1c9d115c20764137822b045a2a2c5958fb10bb61a2439485428bab07641508b2f0b0a2c7a2accae1065a2c9c24d81d904de0cec19e8b0b041e0774343873b0baa0a7c5878b070ab215f44af876106020394478832116062b841968b27093608b4595906f09e115662ac8ae1065a2c9c585820f0676257a2acc1d90baa0a7c5838b0b15c20cb4593820f161e0c043f7855912e20c844788b03032a067411583f102fd1fbe570832d164e2c2c107896e8bab2b841968b271616083c308861f165e16942c3896e865b0cb43588ae1005603240ec826f0baa11e42508b2f0fde035433286eb07de26742ae8992933b06540ce817c93272c8c49483eb1636249422083ce8fdf2b842ea84a1165e267419646b582b62c3a04bc66d03b209bc570802b0d62035406981af0392292c19d8331067a156c2ae8a110fde279c4eb8993208e04ec07886b5031a025c04a86428bab17545978ae103b209bc196802b03c61a2c33686b101aa2676587815b1339274628e908b160d1ac605580a91636424458345d595c20764137832d0056078c34487290d1619b484685d5160e02a428e8ae100560764137833d0a8e034c2be810b05f5175657081d904de0cb401581e30d121ca4345866d0d061bac25f833b067a422c8488b0f16363c043ae80ab0a92151c1e685d50642105435889d0a1230cec19e908f818a14c4136508d83b214d419680c90551422e19d833d0a32146c13680c516350cb655a8ae103b209bc19d833d065a2c1c14d829f01722c2c597826d0942146484681e30d121ca48458546a11b2b84012837514b1422e2c48b1e8c831904344506f89b641bc581508796562c3c30c833b0c222cbc2f685db13cd1a9e39d84f0865b0dd419643f38006001410f86a7049d0cb65708a59004a2c3c0ec826f210e08ac1188b0316560c0424f81e30d121aec19685db0bbe0fcc59750879516421c19d8a8b14b202844275089864213da843cb0f06022c0c57081d904de08b4595849f20de3ec4343873b210b0e94279423b8476420e3518606a1033e9c069507981a63e9c2a35073863226b2838c05f010d41be19d84d709b208a403b8b16a0db136c7bf506b8cae1a1a484c17902ae241e484890706362442834c5851091419e0698ef90e390be62be82f8a0cb00c41ae4905805622ce0698ef903c1229e28f80b3079909ce08880d283b30cec19e906715c2076458382670306407c832852716362ad44cf894b165e1d7408582e5114d076657090670c22))) (q (ReplayFast.packedGroup 6 0x2ee42c28b99069611b4235846f14660fec5c0836d06e22c9453a81cb005e082c265872b0e6618e432883c714b20152519c46d08d611bc51d8a3306f62882581cb99000200140108a7507da0dc45d48bb91702146c1fd8b02973311b423784ab09522e16592836d17012b561fa8ac307d62b4403d8197033e05ec1ce846b158e108455e815d125d2aa624d8f1494f3149c05c829f04d5223620983ca86a322341f58bad177e0d441fa8ad5021e29e41b88b8507f60fbc5e6846d08e2287c86e83a315512c2e01984ad06b5223e28d8fa71e012236447888d15520e641d28b99219a2f52446c88f06a2183c236861d08d611bc7ac8b99072a2f341f28b0b177e168c4468bad14f20dec1b88b8507f643745a4c4171465223e1a8810b207e2efc30e860f0b460d44085846d111d2c2e1a883f115aa043c5df49f38dba429a447d037143d22361a8860f08da18742358bbf0b46223452c8a3a911b11b4235841516151dbe175876e8cb300ec7b0435186a22eb44478bdb0cb213bc4f98b9910de185c307861d08d62efc2d1888d07e22f342f584210bb229142088a42911b0d448768bac86a319644478bdb093a27cc5cc84d90696223443781a508da065c2358f5d07da2d2456a81cf0a3a02a414183e5179a04ac1cd876b06e21d1c3a68b850d9a1c7c33683511dd2034a32cc65921e62aa25b6c39508e20eac50b46598cb2223e446886f034a065c1f583f5111e2eb232cd0ff179a0fc487e8ad517b62db432c50fd93e60e645cc4b6d82ae2db232cc02713e62e6403080870cb219ac87e50ff97b627cc5cc8061073a440c8808ad502b2021c32c866b21fd440e0138ad5220327cc5cc839d07da2eb4210846b177e11c451250ff804e056487ec0d7052a2db24f9c9f3175a11b4235846f071a0e2c00c90f5891e0f8a874c46b08de3d624f9c46b08de27cc7ac8aa893e743e444690f515aa43345ea90fd179a43a430b819f08d603a40738b6d0626177c0ae89f312220c5c49450e9a19a43a487ed0f507e22b5287dc07b046543e6235846f21ef01dc2758392a1eb0324876c88d10de06940cb888f977e04ac1fd837117092236446886f111e0fbc81f488f977e223486f90cd17320fbc44748e188d623841bd90ec91c311bc470488f90de183c30e846f111d437e310860f0a2d223e2d1888f06f6238646b841111b1223e23588e110de183c30e8bbf0b46223a81fc60f0c3a2efc2d186b4911b40fc4468bcd21be23a281fcbcd08d6223481f8197033e2db40bf85df21e708c45ea50f19fb21782877c46d08d63d722abc55705f943b6470888f8822238a446c88d0c2e183c1fa85ee911b2db45e68197033e11ac56a817d02b6223c446843f111543ae30b860f0aba17ba7d3cfa70a9143a630b860f0be122460cb819f08d6238c22190e7112140fe81f90e911c2113c47250e98886112447450e781d605f2872c0991fc94376236846b147211bc5188a1f1eb24372871c46d08d628742208a2290df11b423790e310ea21941db886ea1c711b423790e307760ef450950e388da11bc51883b9143d193632b864ca1c30fc409550df88e22efa86ec37b1731436e0e086330b6a1104192905f133b3f642f14057933a015a86cc46d08d6146428d8a9d01760f8a86bc4151389435605c80eca1a70aac12650d1852e0782867ca9506da2a32866c46b08de432e270838aa19318ac2f450c78b9a054418948b9864e0c8445c4fdb8c5a16d47ed50c5862e0a0c79f503f911a40fc4474a4b8c6e16aa43bca4b10ed300e24c823a97e719b437980d3082a0f325f8cbf305020a0c5f84bf397e60a5c60150c3873e13642a150c18cd6196285fc6f30d5542f631b85a32177186c28b50b98b0a106285bc29102ae3bec0f150b589c20e3a859c4eb072142c624b9067215f3f840ef50ad874a028404450ab80c20e7c0414b2389b22c8a853c06109b2429a854c2b303fd40962559024a14f0e7c1c050a5856609a27b8cf711f61428e087875ca14301d403b8312a13f08840a6830c849f02cc13c824f03df07bc0f14249a13e11e40ee86830d3204cc124509f84960fcc354868903b5427601583010152087c34e86990d521a0c127847903c5092612582490906003c10f4f338c620d0c3ad859083df04cc34141ed839607b40f78f329fef06cc7fb41f38166147c1e741f1812e072c19d81f303e21a0431c84d700ba08a284dc10f00a94266007824e8eb71b243ad49f393e627d422189208eb31ca439e43318c620d1a133c019011906be19d833d0a4e0a7413340638a3602ac1a6809703960cc4341868b0d121bac3368729079a0f3c78080d30a8e152420a856301e616d4224813d035e18a42ca876f0eb200bc35e818d0c72018c2124f078a363c1a84bc5870a8d425634681dca127150c0ee508d80a63e24264508b87560e02843c65b1e3d41be18083f2a0cf12a42644fd3892e12a42648fd309e53bb67768380a0c7188c3088516a08f02ac06945d78bbe175a7f1c0b904d93e362708f509e47123c2af42f982160be25ebc33b067a07dc00a826d091607e25ddc26704ca122c00a81fe965f017c0414b2b89d601dc1144b27804a0a0438e4b23872e13ca266c4cd0ed51c8639084ca963f3f842644b1b89b61c7a58bc6b5143e40dc4654b1389ba0e0235ac3f91db6104420a88ce812f) (q (ReplayFast.packedGroup 6 0xf1e1408474815f12ac25480af060a07bc25f8ad504fe0a0423a8a84815f40dc02484a90956069430781970c3a11ac25f80af059604c42d581130476163439988d107de2a2c5cc40afa06e012425484ab034a183c0cb861d097e02bc064810f02560f1c39985a30b0a228a1e3c0af03de149c1e3829115a90f1e25584a903de09bc251846d08de11fc58a82b304d2005485440af895212ac25f8a85015e0f1c23ac3f50e650f1e25f8ad5004a289c542903708ea11f42c281df0d121ca47d386f2860b11b423784a4847707bc1468ad483df12a425581ef147507f610881e083df0f1c25484ab03de1ccc2c283050c3a12fc30785a303fa2a1407483f1112107f61e384a9095607bc3998585060a187425f860f0b4608ec25180c90d5607f41f2889191ce22445cc41fd834a065c09582ed06e207f458a46ab878e12a425581ef0e66161423a847d0a8e1d34336848115aa02ac47043c7847612a425584a3078e043c35583f311c70dc458a84a7807242a21e3c4ab0952129c240861d097e183c0f785a30e661614182861708d6072c54280b101d60fc48748b990bde0f1c2108bbf127e114452244a788da11ac25f8f5d094e1aae25484ab03de1ccc2c2847508fa151c3a381330946043c1f98371162a2d040fe80a921a507be25484ab03de0fac24041ef847612a4255847508fa128c25f86ab15aa4374055802b021e0fcc1b88b1503fa0aac1598b4103de0932355c6ab15aa12ac25483f308ea12fc012821103c21a2c336865100aa003447146ab847612a4255847d094612fc1b88b1503fa00e485482ab16822b54059824d0d5619b4471d0dd11c300ac069458396be11fe1b68b10847712ac254858309020b2c25f823b15aa083c54281cb016211d423e90e9078e0fd4399847f0e8e1d3c375868d03c200141e784210de70fc45cc4583897e08ec253c3ed150908ee25584a908da11ac237823b015602a42408f5d094b2d041b68b08847706940cb80c9025a12a42558a3b0596044430e84bf0c1e16ac2c688e708da237423588e308ea11f423786b511c210fc1e38b991eb20fbc0588733004e420411d448188da11bc58e836d16f111fe23a847d212d0fce236846f14ca0db452d43058a6a12a4255860f0c3a12fc2d1906914750b2e236846f16a20db458640af815e437454281cb06a211ac251848108fe12ac2548ad50e6602c40ec83c705962c545848f61005a00ec7c58a5b004a2c9c341822f160a019431c80b307da2c72165c35108da11bc1b6822f09522d04140846b03b20f1c23e847b166601945af8301043e0fcc34c86830e9502c6236846f219d02be0e5835108da11bc16584ab0952433c1a882cb095643742548733094e129423e847f094611ec5448a8508d607641e3822f0936072414d90ef0c2e067c2308313203e0acc5248b1d162a2c145888f6100ca0a4c016803b1f16296c0ee80250d061a2c34486430d32194439480af01623ddc10e805500a60c1404881b70cfa181c2c1854685970d44544849b150a0a6c05c90ef21ba072c23582cb15622ecc0ec8b9f14822cc41028a6101da05dc5e98421045e43bc5d9834d0392185c0cf8b3b0626137413585190e3e19fc34186f303be00141e74a61840a126c085812715020094528c02f13a1290614d8617033e0acc1178313203d0b2e5448a8521ba183c30e8a4105660b2c24581fd0b462a14159829b203e185c0cf8313150a0a6c237846d06da02e40e58351032e067c11783f1152a05fc076810b14c2084401289d7154529065448a8503960d44520810b024e08c45284a6194e23b6c5304f8b840a084452d4a5189362a345518a51040a16147c54edb852641a2520ca890462437454281cb06a2183c236861d08d6435c86c8a8d040a168c551858514823b6a544c1cb04622a2256ac46d08de2b5286bca8503960fc45534f8b804a00bc7c548af8ca61b5a325c02f0c9522b645690d7115d22b62088417115943761fa8a8495b3049c4ea4a8583962a1486e823115b143b6235846f00da0e4a86ec4ef21bd2b1e5638f5d1571413639584c49637073424b8b1aa07f10fc5225037895612a451d4fa78bb21502790c51b0a8d289e236846f095612a45134ee9856607da5edd04d1759072e0e590f921f643340e54bd5963e077a5e6c3ab1615092e099824a975b126c7904b038936077a513cb8906da2cb20e5c1cb07e2289a56ac4ab09522b0e571836d15d929660e08633068e3d147cb4a2783962b0c51383510c1e18741f78adf159a168c2c283e514660fec5634a27958606940cb8ac106e2294c566812b01420e6440a886f082621a20e5c07b032e067c56a81cb15a22b0c0bd839d15be0d44307861d159a168c2c28a271266110c51541cb95aa072c52c8b03073a0fb4307861d0b462eb45dfc46d144e3b6c51580e7088624ca513c46b144d2eb61ce846b174a10845134b0383962b5452c839d07da0d445818585174a1084235846f142a0eac5be846b06e229c40508866960711ac5e58bb308422894236846b0822287252cc351173e2c0c52c858517292c0e307861d0b4529665ca83a308e228aa1e3c46d08de12ac2548b1906da2dd21a9c3c706a618e251dc46d08de2c841b68b7c8e6711b42378b3106da2e320e5cad506a22e5c5e9806116060d445e984990c1e18741f68ba90b46) (ReplayFast.packedGroup 6 0x10ea6b4ccdf050635a2876c52704d134061408d009e57009479550dd88be0f9421d50d99eba0fda84ec4e50451154e2a98f9c92430c5c191832512413fd622884491449057e0d98323213a3fd40af50d78c2a186c29983dd003d434e271838e9ec301a403381aa90673d8441983b71061433e083904f058542de3148417089611ca856c2e9082e11345c449b9889611044dc46f98df21b1a3a9c4590ea542a6306861b0ab142760d983230685425e16d8848857f115c7a34103857e0af40818f528e331c642395093828a094c188472783a2075415e47098e121c9a809c307064204ec8095085804a3ca4253508186be3ef2513c50b144d416e12d83108ea70f6453047118ea61c42827c1d50a62125281bcefd05f5409614a8d9ea03b0a0c6b14fd1893e077a2cbcee508190f561ea8f788b27165c2fc85929f7b0f542034fa787aa3bf27cbc09f03553d0e0da8822933703cc5d648419e86415a1e3c0ab078d116e22d8fba907f20fc1db8840932b26544cb83b9133526561dd83bd13293dc608382c29ec30ef454a4e2b8c1a186c2d14a45948a38ac7b08da6930b104c4c24f6185060a5c6b34f4584a60a9a783c44f064e2e2277dc19905853b6e2b184049c57291466e4b7980622de48334057804a015a5f8c5df0bb639b22c8c4170c5e04643a9859097b7041c16046a78d4e1a1a0c3c1b3064e1d7a0c2c7090d8105a65f88bff04fe309a0b3c167030a05a208dc02b03bd045e08d8187022d2efe02081fe975b06e47e8468f8d1e13225cfc75b0b292e66314853b0b211b5601c803705851a4634886d51e612e3e05c826897133e5c7a286ca96f33e240294b758b0e3b2205fc0bf07c5159607482a8811315942ca40858112000c0424b6d860238aa5afc0a90d552d6e0a080c68beb07442fa4b51893e424a127c51f049d2cee0148f70966709ec84e4a8d8ae22a32598c499212d29260de8a48965b127c5914b27805242c2590c49709912c6614a8f06962300848564b0d892e421248ac02b12292c260da904e9467030451941fd893607f2582c02903bd2b5624b90669587125c5914ab18416409254ec57120b50c1e19083068fc306cc7de46a5839a1a923a8c1c90ea11b2e31986ca8f3b2a743ce87e106321eb23cec31b064e1e7254ec7db0fda0c843cf4a9592e60eec4bc421d80be136c10e4a8d89263b9400f836708192a2e2bc901c951311641e98a61828e10da52dc199032205ea01fc03f0355292619f8f550ec529165228e2d052e33fa522c28104fe351a520c097040a08045ad4a33833e06743c8c52b04d51c460dc81148d6b1e4424a457d8afa1ad450f841711951bbe38886ee900b2014209880a944f142424a493f80ea10ac1c848e38ab616a20b1c1b502c523861f28bb8911f00ac14b888e8d571474126435381620d240cb819f08d611bc25f83eb11c21aac5518ba50396009c06483ef02f62ee40ac88e3126e2e5487c838d219a2cdc02e8bc5039a0e9c043892f12560d4c32a493788420e7449746ab87d61aac49b83ef175124de05883fb097e02c447086ab08da065c0cf846f07de0fd45538a8502f624fc5198a27076e24da519c46d08de284c310860f07562e5c8668516944f2a9c0ab8b6a915f22bc028493f88da11ac2378a1f146228e41bd8b97127343341d28bce8d5702c4470846d032e067c235843d0d560fec1fa817b11c624e450f8447147124e6236846b089a110c50e48e388da11ac4968939087e24ea355c43d11c20fac0cb819f097e2a740e580c90d5523861f580b108de43a41f788e1127e238c5b68b8e91a71104469493f9752238e1fd886e91c302c41f78bb921d22e541f58ba5084211ac23783ab072a2852459c4d709b243b45ca48918dd60f32379c3fb114d160e1dd8050890f149c2af43c780563bec0f043059642121c58c80b10c1e187425f83c7060a2c921e3c48716320f1c058430587de168c18283e50b0628ca243c0b1069202bc25f90f9160a07348748a8d03961bcc8668b2d092e136c1f783e516622c7405583fb0a36121c1e646f3897e43a454681cb01922c940cb819f21d22a34355c17b02b211c432cc3a31261160e1fd8b1c878f11bc5b643059662161459040b1816207be236846f158502c625f8305150a02c41f68480816312fc18281cb016207bc1f9802509360724057834d0b061ccc28d865917b6135c87683c716e9196618284bf039602c4236846f06da08c42c187330a360d3425f8305039602c40f783f3004a126c0e480af165a2f6c26b84d921da2c622c1c305097e4372182c3051475129e0128bac894b0acc17b430583de0fcc0128211093611b4237810f122a0c148778481015622cc148858288eb3be44704273804a1cd43468bac83df0dc45af837104e602c457681ef091612fc24d847484e70dc40f78489015e43b45768b75093608c45c48b230e821ce4346863d099209cc015829103c511d60e5847508ff00ac85b447588da11ac05380ab07c612021e3c4dd09b22ccc1178b8884e712fc5428b15041e2b64165423b815609ca0f7c6591f8a2c52057c4bf094612ac25481ef015e0fcc32c847f150a2b5411d83c7060908ee25f84a3095612a405783f30cb211fc54288e3059608ec23a447f895612a405783f303de128c58a8ad504fe0a2c18284a7059502be057821115a9)))) (q (q (ReplayFast.packedGroup 6 0x2abe2338463217129fe1188aa083fb0a5c0fe4a1d8a36119423383c88ddf1194233851b06fa1bbc1e4437d88ca118c1be44538a36119423384528dc301b400f44538dd60f221bec5d908a507ce0f98add06fa0dd453f846908ce118c5e4836f021e2e2c20d80310dfa18ec1ac437d8dc229fc0f98add06fa2ec45e4836b88ce118c087841b06d60e0e37586fc86fb0e0c1be46e197b20df40f98add0dc22ec41c1c3e517a20e8c1d083828dc30dc45c5830315c20daa1e8c7030da50dfe033806d07650df60f98add06fe29fc1be86e70e06119c2318bc9021e106a1bfc37f06fa1b8431d830306e22e2a181c46908ce0c0a1bfc37517b10dae232846701560f2a0f9d15303e62e741b586e106fb11a423183be86d711a423284670d9a1bac1be837f0906003c1e883ed176107ce1f883ed03e641448a9846508c628920f9c36b07da2ec48a9846508ce287437683c90a3207ca50ed15308d2118c8ac41f397622f745e8846508ce0f2c0f980a7169a09b45b785f31dfa177c511436b97a2454c232846709c20fb45d89155155e456c1e481f30a322d340ea849506d641448ae80eb22ad0dae2328467071628741b58575080d45762328bb103e62d3423383c90a320f2c053826d16de3bf40ae892ca2b711a423186ed22b31b8c1df515788ca119c1e583c903e6029c28c826b16994556270915308c601b47a8808d01c21fdc7fc801ea2a745548a98aaea2ab0e8c1f88bd0a2a70fc41188bd107422f721c1caaf04622f72126c51f04990ab626c83828497008402942498bb6127427841db84020ab40ed82490d06120c1255151867a15bc312514f89f612523b7c1b7009e1dba859c077216545362678494926f056449b514b8aea103283bc4a120ed14a629685290c49103e2b886250a5a103a291c5230a42189281dc1bd0c6240ec1a34f6b89aa145a5abc0991ed52d565ab8b550355452628081e70ec5451e2b58569092910161a78404a28b158c20a8594a2870bc47e34ecf86be3b3c8a0c1a1076944fe26a8a4a8db342ac36c90a69db703cc20a8edaa27b0ba47a0513b89ea1974042513980360e4289bc3271fed44d625b8624a26706f41a2508388d20ce42809083047d3be677c80cca26306f42c94fc1837a3f04052512f81ce05f25cfcb9f068d441626885bc86a703ec17e40d786a60d42068c0d7000a03423d0c1c9040600bc3d081daa2030c6c477504980ee2cac824801e92bf23c44b8832112bd247648e9100a00b263422488f8911f12844474b19893a2c627c8c2211f213ef631791049aeb15c47de41fd804a07f23a9c5c50ea5116e2e0845a87ab15c41ea4bdb8af22f6a54ec1011539315e232900497e702ac5f949d398ae35d44e98a009aeb0b3417389dc93a70b544e94c99874a0e5c64c48059aea44bc4028a00a25f0b9c17588bca25b18bc239512b87e20aa26b9cdc31cd208146b9480585ca234235ac6b5100a1e5235ac6b50f26105440146b5882e104435a51299baa36141028e98a19f433c77e5127824206aa879c98b130610544504dcf86be2a2a51bc415146d19ce7468dcf040a35fa08cc1190ce60cfa765c039224937260cc84369b8b146c68d4d579d36375c1028d8699673b2c6d182051bd1239e17388e69817302c6e282110406379225ac4b503f131666e78c41040635fa4c2d0f31419227e4c288a30822227a4c2c4171309256e26c84db1be50b3e44d8967059e256a62bc97b12ce0b444ad4c1d98a2305c1028c0898330e941cb8cb2981f303c6f58da504063162607cc19181e081460e4c198422355a589c0651625302e60c8c0b040a315a647cc7d0406323a5f6c20d040637225f1cbe3040a2fb2891cc7d041631ca6e2cda1041635526bac89b12f60ba44b34d579ab2082c6d24c358bda0fbc2f84c1b89363b32600cd571836303460082091809306e61a820f0402306a61ad1231869355e6ba8213040e08346ab4d759b8a35341058d749b8b08441018dc4a24b12d47a95123840a304a794c2031e51448628e8548a23f146c2a4511da23a311460382051829447688e8d830416353a88ec2030422374a88dc0e902554466150812aa22f30c46b882031b81444e18c91129e5300bc7945115893e125c6cd4f29804a3ca40f0511382763fda888cca30732394a73ace751d1a3a3c6538b271afd164e3188593068d43ce504841511852476879831b064e2472879c9f50632251281fc5b5027a112421149f7862e27da4a3d02708bd247e0a590f290c3218418d8327123d21864a3831913ed1886410886089cb188c31084e5045240fc03781aa88af115c2f5510f88a221a2886c31f13c1164e3ad859297331d6c5cc484390c20ca442141f5806607d2427c0eb0301208641088230642213a494c31d063e24a2885c325063e2792882c6312209208618d83271041442629d8629037a0b7482f903b8eb640ea883cd051c1a09fc6b645538c2a154c5f5481fa20e0c94193881ea20f20ac191884aa103186c8408a2690ef042c43b5013803602324e6c6150c1a27327f0c0df02f107767f081dc8487090c80951058c52283a7e8c0291fa121062278840a13b094c84f503f80e64272810d03f2041440e3188342a20324944f18321141d43f687e893521ff0c6c48d50fd9e0e0c644f75021a042291a81fd021145e408481f50f387b6) (q (ReplayFast.packedGroup 6 0x2ea41a685508ad72a9c1a580610aa315ac18285508ad700a40e4863f0cae3c722a8c3f515a10c1605580a90aa1035e1a8820f042208145ac8a7501ae0c145e9856b0bfa0a5c83b8585177117f656c8ad08ad7147428d8551968e43bc5d444cf8296031a0ecc54d092906260c4846908ca118c51a87ff08ce28c4267836508a60d9c0ec83d307de151e21b8521829e2402267c463031211a43ff8467146211941c48a3486d7070c09541898312182c1b584cf0c1207641e9902703321aea1b5c1890c6a06241b584cf0c12076429083eb14c114862338463143e0dac51e8a09127611441938b68899f0624232846708c607cc51c43d98bc63f64881418983120d7c0c481d907d61cc20c4c1d908ca118423384631472200c1b58189147a15442e08a27202e0e1424a83d9076a12dc3b4862487b3118c23381d9031228f42328a3906d617040cd83eb086d06261b5846308ce200c2328a3903b2180c0c485fd07b224ec3a981470832133c075817d0a0e064c1b083b4899f200c2838753028e10642e88535138a157c2b584cf1e723bdc4f884ef063e17843b386c9068a282220cc453092a0e1421c43d986d6118c23383d908ce118c5b48451143d0f661938a0886d70fbc0ec430382a2173418842bf8a46149429081a3081507ce306860b1d9d07663fe870508ce118c0ec81f306be0d8c40183db07b2007c513838701360eca0f9c46708c60f4c40183db07b20f9451386e7076a0e1c54141d98ffa1c140ec81f308d2119c539836b06de0afc5378ba306062dea15fc1d903e629cc15f86ed0d0a28745348aef16c212847b342bf88ce118c3fe81d90e0a07cc539836b06de1cc437f841909a2119c231880306de114c2a3846708c6200c1b78385070e12547fc846708c6200c00f814b1e8e0afc1f88a3d0a76271412e90d72282031a1b5c46708c62ef41bb8a7717560dac1af836306c22b4c401845307e21b9421b8387120129ce234846706e20dd45c18bab143a1bb436783571e62128c7e28b288ffb1c140ec846908ce118c51887ff0ffa29cc1e9838906ca0dbc2298bbd14ee2eac219836b171529ce3fe846908c61ffc2338a310e0a07641e9838906ce0d941b78453177a29dc5d5836b15a60fc421b80751203052c00f47fd8e0a11a423187ff08ce28c41b8838987a635d481a84090c2615d40cc8ee5092a0e2421d4749a2961252398c409080e068430d83b48e0b118c232880708d228d42338a390e0a2f64840914108111c3e89c84948e0b118c232880708d228d42338a3917b21c061eb90810ddf0ebc1da807115051b9e1d783b10c2a403a372c433086a185480a45c5a1863ec22a3c43b03360ec2229c5c50b9212521c1c50707650df625085dd0526447a181c031143a2b841ac41fd895e15c424a41d983e607640fe830317920f94539430383fa2ddc0f941fd83e60764234846708c607f4181838307421bbc5d18585077e1b9420c430383fa07640f9830317460fc45658a1d0dd61d1c58c8b64860707cc2c28499155e1bf438186ff0dd61cc43a48a1d098a11f41f88547158a0a5c57741fd83e611a423181fd0dce07641d081f303fa0dc41f684530e0a2aba0fec1d906060e840fe430383fa07cc0ec846908c60df48ac870e83fb0f945db41d994fa1c040f981d9087a0fc41f28b7703fa2abc1b8870508a507f65bb8acb174628741b886f508a61a340fe8af483b329fc0f987fd06e229cc2348465155e1bf437f863b169a1d2418183ed15262afc4808b3f03aa03142988a8f15f20f4c0ec8a15072a2dca547ca27075e0ed40368a83813a007a3fec1f315422abc37e86eb143a1ff41fb8a9b169a2f645678a8306c60d7c1b08ad7092a17147a38433016e01d400f4a8395f23d4421984350c26066420547fd83e62a8455786fd0c760c0c37f8749097e0fb43fe8aa515062a4c4808aff151e0e540ea8531152e138424a836506c22be23fec3770ffa2f641ed83d907a62be41b18a2706fe007a57cc46908ce118c51847fd88d2119456b835f07a61ff256bc46708c6200a550c4bf03e6119c2318bb7154229bc1bb8ad707da2bfc1ca8b9303b201b485a83db07a60d8c401801e95af2e8c50e86f50d1a129c57a47018e0207cc1b88ad715f229cc1f28b77969a1bf45578b7b17a22e8a5a6c63b0dd60c0c50e8b7694e72dfc5398bb695f31194231843d07460fdc512846708c60f4c50f4ad786e207cc1f883ed07060e8c8ad8a1d16ee2e8c539c30307a22aba380c1f308d2118c53983f107da0e0c1d1915b143a29a45d180a1155e0f04372c6e50e012b3e26f84e108650e0e5db8ba7155e0e0c50e4a7395ae07cc5c384530e0a2abc5db8af515960f940fe8b4d17451c1637e87050dd61a3450e8a7307ca2b3c0fe8af894e72b140fe8aee88a729bc5398aaf07ca1bf42298a68970f10f41d18aff88ce118c1fb8a1f08d211941af83d314292b5e25f837694fb2f0c0f9846708c6161420c86fd0c760c0c5c38ad706e229f256bc1f308ce118c2c284190dfa1bac50e8baf0e0a1a341f68ad703fa2bfa5eec0290e952f66234846508ce118c51c835f14692f4618186d30de2287236dc6e30db52f262348463074217641df86e30e7213d2373c3bf0dce1c0c5574bb18c6e145a5cec63b20992e2e1f88ad296df1cdc77a4b4d88a61a0a56ecee50811) (ReplayFast.packedGroup 6 0x20da5b0c20b0422354a5acc63709aa3e825a6c177168f01b40464b458956126c10284ca967f0a5c3a8802b1df12676316899d06812ce61928934966b171c2e5914c93670c844d94b299b9a0e646434b25836a06cc0d8885c964707540e985cd06292bfe0d981b10f012bee1de877695f3113c2f24af58fc60ef43c04af38ff60ef43c54aef83e63bda56bc1e71825156631b855895a71b345894ad18b863e72567c22b20592b2e2778fdc95931174562c6351fd50b7e16f82eb10912afe0dd90b6955f094c1514aa781220292552c32714112a860e18179033204b254fc33318ae1b1c3f04a9b80c2137410f42bd8ade0af254bc145061929be14982911a7d2486537892095273c0c21944ad804a127c2a181de83eb12b40fa4a8f8bae0a7a53fd1230422323a53ec0fd081129de28383ae94db29b44bc4a6f864e076a490c1db124241ca13ec27d05260a7a13eca6f19c209f46674a6f84f60a546b54a6d91e63c1c4be4a4d84a60bf216bc31b20ad03c620b80f105ae40f2502cf07103927ee7b08f9685c70b8c4a749e786ca15e486749ad9a7e33641408cfc93430a341428e90933f0a8417e499181be0a9a2d5c61b0c1a16aa4bfcb751d89247e19489e6910b23e447d84171109227e44f90f2923325e444d841712f5242631e8656920f247c22f48ff99ba09ec6b3483f877228123fec3651f4e12523e6c36507ab0f5424a472193fe10444fd4705877225fa1f0c36502020f82320c995107d0f8620583e1092917be1809099043d121616a899e885315e47b8432d805e0cb21b6c7fd06d90cb6103832c86bb139c214839080fb0fec254858500fa00345ce835c80fb146c254849d07f616141e686ed0c7a1312008c10f01560d34013803107f617bc242847d06ba1b5c33786530022033c03e80508bdf043c055802700620fec1e685ef0de9186614b8b3a8bdf19bc32980cf00fe01422ebc28105260a5c67d429f853e09fc1488e1a853f349413c8d02835f15bc8a1406380c62d8a08bc3ef02f9018e03186190c22045c0cec4fd0be1045e1f781ae80c706bc1f781171592018c19d8195033a2ed40be815b03b7241c4908929123106be08b8ac900c60cec19e8bc7052a2bcc01584a103b6078c34186890d1a1ca414f8bc10bb62c644d687cd134226445d09091168a02a428e8301035d0a7e08b8ac9178e0a540ed8231053d076e579811715922f1c14a86190c2217442f781db07ca2e8214fc1171592018c19d8195033a242454f4117822e2bca0f8c4ab0e41045e1fa811714dd06be0f88b34822f2f1c19d8063067a407c5a28279012e1864308811707e22ed208bc4a1087a17741be85ef134226443a781e72129018e04b81a3034e06540ce826f022e2d148488ba100c62ed45b181af15920a6c14f8af316aa2f1c100837d0942090684a874e835f2bcc08b8b4521222e840318bb516c6056c055826f012e068c0d38195033a00ac06a866b0cda1a243a6837d178e06bc5aa820120a9076e28d84a1005641d42a44063822e2d148488ba104de025c52681a3034e06540ce81db16aa06bc14d8bc715e62b24250802b03c61a14031863d0956081426441db858a0fbc895411795e6090453a8117176a06545b185d7166a0c0419d819d159205f40ad870511fd045e1fa81db004a29b40648bb50c222d8c2eb8b350602090430c833b178e0a942f785dd058a049c4f389f5117618cc08b41db976a06545b185d7166a0c0413780970346069c0ce81db16aa0a845e3851d0e96128432045d78bae00a41158a9e8baf0cec5958b91045a2f045b1824104de175c5da8a7587de29ce1f882a694df0fb45d04a6988da3fa251cc52b04d928d628d80ab20f1052e0a583db086928ce26c839709ed287619b80f10cf92826316813d08923fda4f8c57305820b0c12b82fc938b171c82d493b85ce3d022e2c49f0b8924e614d82fc849b1e3c00f4117822e06e480340b381660932489c4e10721020601481e320d60202480c3991d6d23be60c8cbf07323aba3fecefd1dbd1da654581fb17b51d9e12a82ba8e2318c4079871122891cd67f881788e0b025c19d833d11de079c48946e7804e055c04346e5893e150c7e846bb8642278232bc4ab0991180e19d833d053609922fec1b9037a20622b5c0fb067a18947e382c305da0c2c519455189b613da06bc0d715f50c1632e90708397073402f863881af035c24f849b179e14441a840d7839643a45cb80d70aa20d441828a75004a077c343873b0a222c8c5e7430581ae0c142a8c0af09921cac39a863b0d1a077c2538001005629d4568837107da2e045d4835d07f62ee206bc55106a2035c1088205041e00ac53a8b250bfa2d622a8c511039643a45cb8bcf072e136427987370d9a15441ba8a748aa3072c8748b9708da11bc1018b2506da2e041d58b1304562ce20e5c55114ea072c24d830586ea0d420e5caa70aa229d4182837503950c16182847f16d51546553855117a612842b58b970c0600a40ef868b0cb643e459c90cd1eca2f3a301c02901ae080c59284b108d611bc1c680131ea515ae2a88bd309422a9c236846f0ad6080c592836d17022a9c23780a107320eac431456b8ad600a40ef868b0ca2028402945518aa215ae236846f005e00c45c24551954e154449c8399172d1546553856b172e43e459c805f07d6))) (q (q (ReplayFast.packedGroup 6 0x4e62db81378fbe032e3ee83bd0efd02560038779038e054c3ce8081012a062c09d8139026e1f6c3d887710fbe1f842278f990d861b1c35f86c10d5e19e4350874302a218042d985b1047e08f40f381eb03d2087c3e7869f0d360af435a86430e460b143e181d70a7e032c14c41518c5a07540e987570bc613bc29a823300f6059c0648160812b001c0a9879d010200740e880950d721b1c3b287e10f661f6c3f481630b6e0c1c31581b5089e19dc2f187170a6a11cc0b2824f0f8a090c29d82810fa205443f5424f8ef207540e882a70d6a1f440f383f11ba1059629a81d501920a0c15387c482c7074c3ed87e90b6e18ac584871915f1025633c800702a61e7404080950fd2282458440958cf207540e987e10d821d0c04a87df089e2c240b1807b019208cc27790c90a6a058615387c30bae0a7c6b04095812a113c22887f682a3334c0d780ec812b1f8436087430c5a04ec0e982d70e323fda040caf31019001e0ea81d302a20c3c1868b830b5e04d40a280810fda1eec3ec88090f5a0b34003809502c2109204ac70d0d923d0440640078ef202043dd8b830fb2079c3f682cd03aa074c18681450f5a0544404813505fe0744003823300f6025419187cb02c2059453a8d5482cb19ec0ea81d305fe07440b28daf0fca108a0b2c49f1eee1a6439b8a3282c3110c4064095836607440e9833f1b56353c6ea86c71eee127c33c869916de0592003c0810f762e0c3ec81d503a60c340a287ad0ef2079c0e88231000e0584643400781021eec5c187d903aa074c18681450f5a08c43bc81e702a207440038c8102ba1f52003c0810fda07540e9830d028a1eb419187cb0f762e0c3ec82310ef2079c16681d109ba0194003809502c2320c6428c9116660a8462f41618ff601fc3c5409583a231cc6a68d5b02ae0a84666400785fe3ddc34c86830d3a1aa404087ed03aa074c18681450f5a0c8c3e587bb17061f64118877903ce05440e88535054e001c639815d08be1e6a003c1d503a21d2c0038029190502060ea81d3061a051409a8b830ef20b242fb867503ce02543cf82cd0102058411881d503a60c340a2879f064a1e640a8870708be07540e881d31b7236bc6aa8dc30cf6136c03285db166637a41508cea82c305440b087a8810307540e9830d028a0b242fb8b830cea02543cf82cd0ef205443d481e7026a0c3c2d782ff046602041bc81618f56110438a81851f6d02063cf83250f3207540e881d3010231cc6418c811912267464284dd00ca1a7434c8b330d521a0c62f82a11922001c3a540818f3e0c943bc87a903aa07440e981610f2e00a43f38dad1b6e017c7bf847709fe093c04084270ec61a8e351870c8fcf07440e98f770e0e1f5622f8dae8e0f1c1c3d4479783a2074c6a58f771aa105863d481d10d321a0c22f81610e0e35520b0c1d115521e9428884451bc902563bc81d503a60c340a282c90bee2e0c33a81e702a2074419387e7089202543cb87d502c228745048c72943b07540e881d3143a320c6408c8909ba019459983f118bd28761938a098fc601fc3c0499d83a2074c6408f7719111f560e9832702a21f9c224877903aa0c340a285f7170619d40f382ff092612440e8848d1b5e32347ca879b0d061a6454d870f1bb11e6e0e88d55191a00a43a583f51bd11e5e118867b82a207540e881d31ab236ec6d88de702c2376c26e806516660fc4676409582a20c9c3f3844906522e0c0ea81d3061a051433a85db08462bfc04a442383a2074c6d783ef1b6502560e880951aaa0fbc6ad416189261244246870e812b136c0e984ef046601ec0ea81d1093e02546dc83ef1b7902560a887e708ca07540e9830d026a0c3c2d782ff0ef21e5c211870d0cf60584599802b015202540f18a1d08e91e5e28f906f049d19d63e883270f3517de3d983270f2d0b263bc85f70592079c50445f783aa074c1868145061e16bc5c181510fa21f544ce879a859307446a781d51b6a2e0c504867504de0b24140827f1b7e375c67382f505ee167c2fb4a0983aa074c1868145061e16bc0a887b30f6e1e5c4cec1b30892282438c8fdc8ceb05440ea81d3061e16bc186814503a219d43cf87990f520b343838dd1133a1f9629a8a728e0f11043d5467583a2074c0ea830d03360c3c30a85af02a2124c248848d0cea1c1c3ab87e70fc61c3c6e6837b07661f923abc1b31fb91c1e0a887068ceb054433a8707889e1124403467582a207540e9830d09de08cc03d81350cea1f9c31691368ceb07540e9830f061a13bc119807b033618543bc8a09170a19d4350870716ae1d5c3f2837907652e1603d813515fe05925c1c1d503a2074c187830d0c263bea5c0c44b0f691c6627790fa8b2303cc31582eb0ac6164481e85dd0e312dfe16689590fad1f061038d528d6b124c0ea849103a2123421482bd05da0bbc35a42bd83aa07442148493092212344ac82bd0d691e564ac82bd0f291ebe3d782cd0f812dee31b8f6a96ef04ac07482f696eb371c73782051aed2dce6e082051cc52dae0e887bf94fe2f8c5f047bd840a32aa3bcc7790f7e0ef43de4b6983aa3a5c6c082811c290a7e0648283053d2c8e07582a68bef049c88e429f83aa0a7c6c3415182a22c8a2f4c5590b5215bc17a45e78bd217dc2f34b65836a113c896431584be0c52044c62f01112d8e41c88350822) (ReplayFast.packedGroup 6 0x10f40cb819f21d6439c29f45b390da110443345b193fa1104501457f92fa11044bb454f91a6233229fc46308d612cc5168a25089224c2259c48d126a1104497448d8886113c514447788c611ac232c2c9137d118e231839508c9118e866846288cb11941d18231153102c60178031016111ce4c6853b1315119e018830888cb0e841ca8b9a88c711ac2378f5907420e8c55644579596145a212c0931fc9059e5208166884722e4443831b111110166b482971a010d4e009807300b604a489343458a9e125219cc1fb15150c5618a84d50672236420888d48673104c5a443159462235c26a8a3686130fec08780ab08361bf431d86eb160d0c1e04d809d20510b5e863826c8487090c0808408859326e44dd844513910afe487844913910af61a982c2853f129c01286830d161a1477386510c7a2ac4155829e855f10544cd41878892061a123c2470d9a1b7a14fc4cb05f20152021cee1025500fe021803e85333dcc784426989aa17a2127cd8705063582126c2ed1ff5061e09e8f63030a061a121c407151615c4134424189420a341078241166108fe000800d01a508f630d860d0b4907d634881f4846f008c84d421b896644d210cc3dd0a4e031a0f5c2dd1732417a0f4c327030e3f642f341d7915a21220e3c02b20fd06d62838b7a831734441028cd0823306e408c4167812e2bf41048ae682c332141028ca0810306d40404151837a0d1a09cc46d057d04de2e0845681df052418a40cb838217f2056c0ff0ecd025605c8602810318ac420404d84224212025c317125100760a08fe0800f001c04a845d003a001c04a87b90fee124c24684910c6a13f47a6870f010204e4077401d800e18d404a84fd1e9a04dc04081610b76007421f83bd0f021ddc7c286c70272032a00ec1370102001c31a809509fa3d340e9823300f605842dd813f08c617443bc8339038e1e0c3f187730f6a02440df8f850d8e1afc331818d0d6e029479f8309009a012c00e80ad0432054427a41618f0a0ef43fa40ef81023a041d08e7c8103062c0eb818b010205843f14081826e07540e8831701020b1417282e70f2a0b1404a81d50f5e059c1514081826e062c3bc80811e821b0c35f86b30eaa1a840778633026e0c5c0c580070c6a07540e883bd07761f4c3f8842909fa3bdc3f981e909aa158c3fc41e9897e1f4c3e386b509aa16543fc40ef8122079c11c8763060218141574081826e0c5c0c581bd0ef202440038635012a124c248848d03a602043eb81e709fa08cc7a6807b0e1e1fdc3e480ef014a012402783b90f261ffc0e180e50a0e3f241d940ef837a197c33086a10d8a1d8c2fd8346810304dc18b818b000e18d404a84fd1e9a020409f8806810307540e884290102124c248848d0e1e1fdc0ea81d1085206f43bc809106721f2435a880301de191c33e83b90d7e1bec3ff83470a0e0ebc2fc840481df07540e88429100603bc07982bb05da1e4a0c5c137000e18d404a8779092612442468781062e1dec27e8f4d0e1e1e0c3c287770316079c3be81e90f0e10fc35a8a5883d307540e882c505ca25643ba418b8f0607540e8818b060236ec1cb8db683171e0c0e881d31b5a0e5c6d8413783aa074c0038bfb026d05961808e0e82c71a9c0f141518e7618fa04ac1d3000e13f480982328103119c2328800803700943d04007812a001c00d80810f661eec3db81630f6a1ddc0de8397205d020600d8095000e02040a8816503d20c6c0c541e98efe0ef43ef416582ca1f8a0a8c37902721f743f187830fea04fc3fb8779012206240de83390c5a44cc363818d0d7a0eec22087f11f32141c1d78f6306be0ff43f9413986f207441cc8397027208c46c28dd502a208141ba8e988273074c11985110435006e00d813883171e040b0c3bd0fd1054600e8c4680370204003809503d6107c0e9862d031608cc03d9013026e0c6c0b086c70d7e1b04331874300361fdc0f4839720ad006e2db831b0c5a070400d90570bc605447cc418b800e02540f58379002e13bc118851103160e645b5805b04361e7411ac14708b23eba10dc1d116521ef463b418b83a21f740b287830b6e06f47ee818b0fed07ae3bb81d78f6a0ef43dc40cb8d7a26f204ac007012a04e4065880d06361f7a0b2c7fb06361f72065c13915e60c6c06541638f760c6c3d84095812a04e657a87e8812b020404a862d02c21b1c36086630e8604e40b1816500f6075c00d823103d31de43c387f7012206f405283a1003b0744800401b887a1de400e8017003611040e0844b0fea1e0c0a38091014a013c12681c3225d059604a862d02c21b043a1813902ca075e3d5844b0f49062e238867282cb18b40b086c10e8604e40b1843d02c9059e17282d9059a1ebc072878c82cb06040e98233002e0744288911d01ce016a0b1cb810f7105860ea81d1068a0d047c281b9058a1ee45bf8792827318b404a80070ef207540e881d3027217942f184ef0a6a08cc03d81610f721eac3c38091037a44cc3638663014a012488e84d510163e0459187c882c3074c27782330c5a07047cc8f850d8e1afc33186bd019626f4809815188c6074c277823300f614d43bc81611b0237ec5b4815104362bec5a8416182c20ef422c87f482c311643c241518ef20ce40e881d31ba236046fd8237046a080c1028725014a3a4c2bf84d50f11)) (q (ReplayFast.packedGroup 6 0x1c1ff8fd7011914ae88c81308a53010401e81a88a47066c7ab8ed90a120ed2259c0c50a624292240c4990e890a0e1418b5e88ef067452c407380e606a2168c38f071a139c21b403f858e252c42482d1129d006e00d803e88df006c805421b8036086a1a9c01b06a511b600d89fa88d7006c51c4441803615aa207c01b081d107600d879087ff006c7b043f3803614a21f4c01b0a450eb600d915086ab006c782435180363dba1a5c01b0a550d0e00d900c867f006c7f3432d80363cea184c01b0b7d0b2e00d8f8e845f006c2fa41ef803616820f0c01b1e7902d600d80b48357006c31241a9803606aa0d2c1c314b604b205fc01b0a5202fa007c00f000a020a0cec9410965035e23d838081a700e47e1401b81a6183c20e861d00360dd42d1835108de21bc06b8585032f21c408aca1910d60eec51540d7822a035c00d83e506e210740cb8b8c81a7067411880d2833b045406b801b06ea0fc454283e5174a02ac1a8841d179612645518af708fe2d9a03ec49900f9065e1fd8bb281a7006c1ba90de81632b4c34140af979a0eac4f986d08037045406b83ef003629c40d48a808037187405782c50c1e10742d381a5032e04c408a80d708da11bc00d8113162e02c41f880d3075a236a058c0af033a08342c1811501ae1284829800d016200c4482835106de0fc4560419d8bd2295c0118af7015e044c2c1860315e208ec33286670c7616b437f832d03dd02be0ce8a7100372bdc012858308d611bc117801b154602840578b95219a0e345e2805d010641ac7d840af814208bc2c1811501ae11bc1f7886317960eac2508f291475006e5388af7004a07242c1811501ae43a41f7886f11c22e541f88bcb174a0d2c56684a10a3602ac00d8bc511660b2c51d8b7d04060dbc0f083510d0602bc38f42cb834a065c08a80d707e204ac8748b9515ee29c4117846f07562324431804f1529006e250834b004a07242c1801a845f00940e48583022a035c43783ef11c22f2c5d284a1069a146c1658aa321d22e541f88397159a2f14055801b845e2d9c59b84dd00ca1d2c341801b0e3e18e41aa8a3a859711ac23783a507322f148658b94833f1a1431e9066833b06740cf81a994ae12842c1811501ae0fc41f28a5314d600ac28d80ab03520f341fd8a6507e60dbc1a880af0b0a0cfc55a41a98b06045406b846b0dea1bac33787471e02447c0a985d108bd067e08a80d707de2a020cec19d022a035c18483f10352067c165811501ae11b406988dd021e0d0a069c583022a035c1f283ef17662c0456f80ab07f6009408780d2861306742c1811501ae0c2420a844107ca0fbc5d98b0115be02ac1fd802501a7034c39986670b5a175a184c1a9033e0b2c08a80d708da0c2446d810f07e2045406b834387de2b7a184c1a9033e0b2c236846f082e23541db8b16859706940cb911a833f160c08a80d7034a11b40cb819e833b06a42c1811501ae06942368197033a067e42490e1115906760cf84410596180c0d4846d034a065c095834320962c5c237889f033a0844101835107d23e1c1b78b15156e00c41fd8309021e0eb61db88d48687160c5598af10046043c05585bb0cca19b4375874d079a300c1fd8342833b180c8258583033a2acc5788ae50046043c15985bb15c6199419f863b06a2118c1ff419d8596180c82585830422080c1a883e906de0eb4055876d0cca1bac1e683fb033a0acc58a43ad95720acc23b43438c022bb2165c583022a035c23c83ad0a3a146c1658343021e185c1f283e985960d0c087802516862c7424082b31f0e0d4410889d6868711b42358ac68597045406b83e905362d0a0d4c4d50c1e187420e85a2833f179c52f8ae905960d0c0cf81a9034a065c5aa42cb804a160c165864f0cd6180c8238b528597045406b81a9034a065c0cf85d705962d5443783e507f62d4a30bc0250406192a301c11507ca035a300c36f06a117f617388608bf7146c58d45f98406077a2fbc025040629422c1c41d0b062c045b8829108822b7a2c1c5f70b05175e012802f040601522c1caeb052e110455e41ef83de175c01883590b06106a2fbc293052a17a62208ab28bcf045406b83f11575178e40c88170822206a2ebcaf107f607ba20ec11507de035a1e8c46307a21072220c11507e2035a15fc2bf089e110448645bb95e2411c55945b187f6118c57088a68a7f43d41c94501888223da23bcab70406294a231c3fb1e6111860149076884f12841409120875b146c28e83ad15e10ffe1b78aec875b43bc5724343821e044452f433f83ca3e2c1058a5685b70704208856303d506be1fd83ab07fe0eb43848426833b2d0c1fd8b40822b045430b860f087a067208ac1af0bae118c21e8197033e11ac23784b321c611dc0be80c901ce153c20981bb01e60b6c08a86710d8616c4818833594360eec43642db88d6118c0d784b3087a065c0cf817d01ce153c2eb847705b616c20d7c463087a185c0cb819f035e27ac19a853f159e05fa19ac6170c1e067c7c1822d0be106be231899708da118c50f85d7137621a40d78a2b0ac611ac51285bb066a11bc50b84610a0227fc18b81bd05ba18c482e8342835f118c4cb846308de285c049846b144a04fc19a85d7137611b450f84610a0227fc4bc8317037a0b6419f8a490d8e07940f3818d13b603cc0d788ce8baf) (ReplayFast.packedGroup 6 0x15cc2df4807900e0a4413c8cfe900f385c13f8d208fff27543ff480385660d2c3f648018c261fb23ffcf1100b616fc49c86d48ff706440bc45bb8c6e16ea39ac0070e69154624f8550891b1134246471185d21c423e8c5c70fa10c2e297830a8597079416547f988922a7a3abc3270ead1fde4f38a8a8e23105438847f583aa3fca3f9c7f30776286420b88c88fe7205420b886a8d6b215c35a89fe8fe320cc4bc47ed800e453c5f584bc8c570ee41de887111ae10545184591902a21b4435859110c902064df89a51376020448540f381e63ef4517862b145503ce15780f313f20eec42b47eb85d6217a3f4c291052634523f3c09f0351098e00f81498292098a3f2c7bb1c6d1f8e275879b209118960e18f9f0c491a5e05286630d2d1f7e8638f5c8faf423c111904e8e67001c39947d58e4228021a9c06f06a51dfe1768fc6859b3cd416646cb8faa1f5c1928327121d0b863bf86ca85b31f7c17082dd05b225ea170c96705c228023efc95105b226ba3eec75909e11f6e40282c68fb30b9c17288d88eff1dfc17282eb14191b2e4b6898b05d22282079cb8901e640ca157ca2b143e27fc15788ce81e71b2c5d686c701e61c6c5118a2116ca24b23ebc9b1065224923eac945141e0c8c4e74727a16a432c00c8f0287b318a41ec45bf8e4e3f3a21dc43b07ca16fa131c00704c60c4a3e9c0c103511eee3dd891c8fa3096c187465da156197478942cd917a0b3445a440f81fa103c80d47bba1fa1eea207c61f081d1f3e3e7895f064e0c644b247cf91fa4404478475f8c5a43c43af42638446098c18847cb9366268a025c04b123d1f2659589c51eb51f1e772840a8e672fac39947bb93c2248c1908a028d8b1b140d545c38b861eea3e2c32101011f0e31a85f08f7b01d41c647bb8aba1dca220c56b0ae611023dcc1fb0f691ede1b0841885b30b6417388488f6b30745b08ddf0406366a109c7b50426360c1068c448427083c1098c068f6b38ec6b6821118511e863d08d6d1a9e08246c147a18f42083c1008dd28f672fdc673820319a50d06318834083fb184c0fe40db81b6007a282c5170a0614140ec47b18a06141437d4207812e1ec4103820114a91ec604b8a5d04062b9a3d7cd711cc608446184345841a080460b423d8a0614141a2823c8f5b07940fc82cb812e0b2a3d5c9cd17d50ce619c84288f53182430a85168e13141438447a19b7e081471d45218a4210d2216cd8118860844749414d89160534216801f02923db23cfc43f089a23da392c44b0e490c2e18580c104d9053e4d289ab076e269a0a6c14f029a173a3cecc77074636023cdc5210b05026604c90828f3325b44c5896311f218c48894749930e111c47c472588a223e2207c40f0e910b7e16f872505b20b8446247258f322122080c1010e491af62ba86bc8f330bac17388a882c3058463a411981e60462163ca6d12cd03fe12a80fe807f0b1c01f47978c6a145c30a8c348d1f082c255868f15611e5624d864e8f27182c85d4791858229341614787893600943c3478d9dc63b8417d464f8416193a3c5c89d13020ba44b44789840a31da3c3c21116f10e4e03a852107251e161b3801e8f07137403283ab1dda2f323c0c007003d040e19e84950ae60d2c08146db937629644d743c38756429c36d83c28eff239c461477d993244423bdc8491156105c4dd4779912a226416e88a2890b366c1098c08807f00fc42482e7090912be257857a8eef108c4494775808e3fc23b9c6350bd91dc61f4834b054d0f1e24d83c68ecf15cc7e647658342064c096474593b627641dd884c8e6713b424a472587ae10221f0ca8d07c22a7236fc9630b6e26320f0c33b0356078436f47238c3e068c20641fd89da07f238cc0e3003d1c5e85f88a68e1f184c3874715a28e168a387c4ed0ae51c361f4855e8e13140c0ec90a88213004c0844587997a161c66047078a5207da37fc10f186d1bf62b981aa8df738ac2d5834505e90d0e47e8971114a263c4c690ad12f902d605a83428487060c12144df89be1b7e2e384948d8b29a42ba84948a6326b4298901d1b3d1af61b284bc8d730ef435ac3bb13f106ee0dd88128d5f41144bf4577993a161465045738aee15cc24a45e390ee178a354c5210871139e27381aa82130064084410d8226043234fc06f013d1a6e34d869f1d361624746469f8b0e1634748469d838605e22d2d1470b491a6e71f8e3b0b0a38da348c0070c6a44142f6410d821a347233ec3e5187d19ee0cd819302f919e64b6896f082225aa33bc17502de06a233ac259003d199e71f82971a0919862aa82a884c7098c24a465f825204841ff4655825204840d4464f805e12ac846428f851e361a325d1471495191e7f881a88c873dec597463f8b7a17aa31cc33b04b20ffc00f46259dc23c2a23ac47520a9187622984328c2f009c336865b1ebd183e055823b07f622443324603894200ac86846018c02342c1f28d0e8c030fc41f68e588beb127c2508d488bd3414459545e780ea01c41aa41cb965e072c32a45d7852e3a42043c15d03b501860308159004e021c86080d08b7f114c21c45bb86762cd40d545ad916e3eb47ae45a187561b62298c9ad052e09fc7134123829a3cb208ec11d02460ffc298808d02d60cb22c1c075072103fe07f80c68ad70cf407d81a8849f2a3c1278cd28a63))))) (q (q (q (ReplayFast.packedGroup 6 0x3772497c3070769243e48782f6912f0cf444b492983360ed41c9452d8a5a101a220c2fd08820bda00dc1710035111e51684471485139659584e484c7001c595807704c5249e045801e923f022c48f40df83ca025c06f492185662eea48fc1c31fae010a487c57305791f9e1d883af013a4492294c529056e1f9a486d09f0df123de863909f072123ae4fc832712551f2e62d82031bd9076e6c18d7f0b0a361a025c7cb03b6248402547cb92421f2c0ed408798164474043827d0d96431c4a040879816447404387be91bb026c541408191ba020218ec9af12460c744f048e981ce06023efc41112e91e7e3ef88b68e931e7c3a444bd8c1a12f215ec2bd05ed102e2c1840a91cf14bc81646f99dc60b0a331c6f91db50c7e331831f064a0c5c4fa46638cc626c2167c98d059e25b2470c2c9139d0c2e5eb81f90e0e0c2c16548df9822369c1058d5a91bb26fc48583211349236e2c28c7c91b339dc1028dca8d8b356c5858d8e88ff02ac23f44df85e603ca0a6c007061e0c340a684de8b07184c30d861f0d891386270858291730bb4079487f90fe01fc4a147d98fb2281c17588b888db05d40b7846c91af13642a147f18b121634664433f867e1fc444945bd8b7a17b236dc43d0db5229646b8b4e80e701bc0394893867e224a172c2e511491416003850491af2b9c13c8b3c91ab25b4192898c91a72fc473885dd1cd516ee31b80070b761072466c4db0a85210e0bb808c904720bc41b8a051075207e40f884310452076417881d064e20ea463c50706fd154e00386350aa51f164bc897d11e61f144b048c580e206a2460c36509be1b1200dc0e102d6006c00f48bf87b62982280c44f0a01192e28884fb0c9522ee46f88e9082223aa33acf910cea0c3a40dc26701d916ae31b85ab0a2d204e1ff808c8fd701c404f4543893e150c0f142e590260b943f5481390260b9c40d48b98fb222fa276c4ed01191fc611184948d6b0a947f182a881bf037c11744ed80da089427642af855e1ad22a5ca8b0a950b764c5896d05ba2552382c7050fe122d61d28c528e0b20cc382883690c30aa445846a78d4e077a399c00706760784309873306960c3a3bbc91d0846105c2ce442388461ddc463831911751676430859c8fff39442c28e5485ab0b5445a47b18ffe1ec2459c97512f610444bc48ad81fa2a2c8a581fe915706540d181309153064c7a548a792a6212420889548f830ed404e8fc2868b0d1488b47af8ae60b02242c7af090a083c3e048a5901e20e4174882e91273f7c24a487385a6277242cc04f10d118ae3158b1690a307ec1bb40bd817a09b241fca47082a28f22a5cbbf081915162a584790a8915de2bb8ca48f8308346284345868a1f0240ccefd1dbe101c20484b9177d0eb631b83ac820b1da40fb81fb03f204148a547c18f8230223ffc9a11afe0a246cf46678cce35b23d8cd711c6e0a4c7334791875e0ec430d90228f13289c1d7470b88620fda36ad10d1405198e4d5831b139d168e18b832513dd167644989e5064228422c8d09d1e5a0c32079c0f3067a0bd417d855b01e60cf417d86110c3e0dd42d1456d9c4634e413f8d988ad327bc501831912690c7e4f1831f141d03ce07983710ad20bf414e82fb0ada016c36a83750f2515b600384fb0ae61b5402d4569800e167c2cc859d00b600e42b4851716b21ec429386d48ad315343f641f58f12321a08cc3fb03e903ce079826905f903ce1b880f30232095e54582fa823303cc788800706e215b42cb40f386ea15a417d8f11000e0dc4162870b0f261ea47ce80f300f6275402d8ee31ff21e444f88257055e18ac02480cb10e23ef408c42af855e0ef41db8858855f20fc42e4119868e1b1c33185910ffe0abc40c811910e91ffe1db8a59089621ca2c8c0a501222652157c8810636214212bc7a91f3a016c7fc822b00f63c440248b170b222d1c3e985230c4e11bc35a81ad068e095c157459193aa1ea43c9800717d612f439942578d8e198c12b80490fe205cc553859084af27ac18d8a2c81e70bec3c987ff058a016c7fc825701e623bc315c62b0bc503ce3c987ff00922c5c07947d38a2e3bdc869425784660a9c1298b2a81e71ea47ce800704660a9c10b825704a62fac5958517075e189c35a87d3087a06043dd80f28fa7032c3e9470b8ad20dc4289850d05f6001c27d85730ffe200c15342af8d6a04547de82af0e160eec464811914251c2e40a811910c9154e27e85530a2d15a626a85598c6e001c384870b0a2e15642b4914e82e7265441e416d82e605b423748a398fe0814648439987323ad244ecf2f1f8922661028e9284fb22644d7890b064e26fa127c27d049d226644c8a030652248a44cc323167122564038d829127218449348919182104446247fb83321fea3e9c34714b21afc3508869132e109450b40f3962e03ca387c61b0e1d02f605e87d28ef33eb445b44e789c6139a0d5d0d303550b8e5a2849b215d0b7e16f877905c60ba484b42e385c625ba272c3b1075e064c0d084e491130e941cb8cb4910f1c8c36246fd867a1bf20d5cf4f035521de65d81571a7121be2ef815d2275219e30986090b4520364068b2a909b42cc1818b2a9083176c7924817876a14ce30d86150a66289a406c30321ed0b3e18d8962859b0b34167422183a603148478221003d202e51383b49013) (q (ReplayFast.packedGroup 6 0x1e61168231007e018428984fd09f614342888081000e16640ec854d05e20fbc03c837120c21fb203cc3f50302001c7e5837702ca07ec03c4081858a001c079899306ee0fa41fa83ef03f612540c086bd06c212dc043829d0ab6020417d4087830201e6043870480c300fc1628231045a13bc003851309fa13ec28685110e2a018403c810b01d20bb415380bf03f61f341b8818f0d3a028c863845f21b102fe003822d007e13ec28880610462144c27e850d00f203a415382ed02161c5416284ef06ee103c094805920c21cd405187d1100219d2051d08f07ee10f405f80a30b3a24740968411016e1c844f483191259028e6ab8673029a07d42c2813902c2028c5178a0113da16dc22b4161877a21fa0a6cd211b061d74744413990be214c44188290b6e1d5a096c0b70f7502fe3e780bf11ea2d8c45980c180fe0ef43cc40bf9d223a146bf875d1a3901e6003871501e60bec1bb87f70ae61bf40fd899305f603cc16280bf1e8a1dc42e7807908b2213a05fc2fb01e60b14003829b01d60206486807980f244743bb87b480f3227c3e78c41194e02844114061807e13ec00385130a221c5428684fd058a08c411684ef05fa0bdc44b810b0fee03ec2b986fd0b5e030403c8049025201641b887351006093c487884903ca3f142458115025a0f9405f85cf009610bc82c83410d861a5410a80810b0a3a0c6928caf00c23a5a040c39d010102fe863830d033602fa096c24f10923ef4277800707ee10f422f814d099e012c37782af06821b043a185e51096273c1de89be822b20b44a883bd12a901e6003871505ee225c06086fd0ae60bf407d83771f963c240c781fb057a0d2c24a836106d21c9c03c801f04be012c071d11d0e090306003871505fa0494073812707e221440438441060e1c1201fc0e3007e08c411684ef000e03a41548aa1025e0a8c330855b0aba016427d850d0a22453c7cd83ef07d60dc408a90610fda184c33a826d01ee030409684370326059415787050f4224742fe819d1ae50456074812f06e20aa41f7855d0ab614d41518aa1000e15cc129877f04aa09340f286ef035a04e40b087d502e604543828fbd05ce0d1c35f86a116ae24ac50d88e703d105863e282af022a0b9c3f24139855e21c438282e7016e32541d18e3882130eec2088a1281c7099401f8231045a001c28984fd09f6143428880e30aaa453c1fa83ef07d60a8c0c08365038a059c3b0830b0272431c08488210e0a35cc0b088e704ed04e63b0826d02723e4c3ed41678302001c55781030272059c3ed4139913e0d0a081c2e1100a0ef417240e38a22143427d84fd0a26099401f8231045a001c15482a501d6038c1f881c502061d841858139218e042441087051ae605842238277833a1962084d0c706760e2c460810882730a9413786b508d614645ae86b1152211845734103800e040c09c81679e222754404413986ee07ec1b08c010e0902de48e83bd0c4100fe05b80070a2613f427d850d0a22192c2438fab0abe1c34081813900c6059c01f88a5114d0996003864a816f08c411680070a2613f427d850d0a22169405b82770cce2a84132884884ef08b4118851309fa13ec2868511016e001c2d280dd01ce0994424827708be40844b1896105120a146d1427784ee431c78186fd0919099634d814f903e09f41de86ca816f02dc0a7416586c2202a0a7c0070b4a0b7c3338849029e15dc34d818112820e8c13e414f800e169433388490d360b7c0a7845f218e012a0a7c0070b4a199c42485770d361fec1f2840b03ae398c6b88d0d1cce395c24c847e816f001c2d283f107da053c076896b21aa02dc424830d10a9053e00385a505be038476e840b063627541b887af0dde099413b8a971092075c0a7869b02ca37d218dc2df06ee07ec60087af113e09943d88e37152e0c6a1c5d0c7067623dc489838b069601c4405431b929a255c18d894e8e3b06047458ca71d0a39ec49b8d1c89971c7424d8b1e80ab1944006805483bb126c0ee84ca891b40ac3334447891a111a2bac3a111110d962ba836488d3116445f429f84160a7a0d7c469035d07f630d81fc8877114c21d463983aa18e23fcc1b30ff11abe16286ae92df1e241d8825d11b925ae33390d504ed25a63338b8f04ed0d8e1b186ee91cf1dd40ae815b18c11dd66828e3902b23252132c0b9171e239c13243e3881a0f8a084c4e10212244a270c4e1118a244a0bfced71dba1dd40bf422f83ca025c11748e5887e23924b0cd81051a3a5a3f4c9bf135e0c6c4d246678cce0a3e4b087e9051e334a3f4c289050e3382333c6670fd235e414a8cd092cf016400f45838c16160a3edc85118010d0e3e787db06861c9471c4965837e3d0a4b1ced51c7125861458285051a34923ffc7ff1c9925067368e610b0a39a242ac04b0d351fde3fb8a8b09760ce22ebc5d714de409466c44479fea111a1b2c365080d20863e8825912811886310882110aa0c64415495f9ce639e470985b11b99236646c8d7a92b332a40508c428893286c495844914290afe15f89c68a170d8428583ae8baf34742eb8d7e92a726ec20889b692972f845ef829717dd250e33d808c91f7006406383db07211e6e0cd879b076123d647c88fb082223d23f3c1fb0fcd250646e8a2707650e766538e7b073a3a2a030c39d00c124e66748de30eba) (ReplayFast.packedGroup 6 0x2b6c342873903c63c342798cf709ae0d4c114801f20c2097c127411389521b3c31e86e306ae131420883be813f044c106809e80870f94036835d06de13542688007011a2b740b7845902ea0e441c68043091e3fe478b889f06a23d4c0638bed056a15ea222c22b19ed0d6e24d83a51dd61b92139c35b160502d6677802f04e602d4638427399de082c25582311a9209cc590435b92121a120f2c4ab099501060f280970baa00f4020867682f7066c0c9817a81af1b3431d80310756035c1ad443f8a9e112c47242079c6e38346df8e350b6238c204ac43f09aa0fd421f8375040e025404b81e5067a187c17d80e90579081e03181a30c22065430f85a7040e04c41b78723113d10fe30886230462145a1e1c8d31c7e38e42ec8e3c8643001c48f431d8386001c34e903912ce063a0bec1c3000e05f40c0818f00d205044b341458386039c0a28179063a219c567431d83860514073811686330c644c6844512f10c6621f857e85c7048c18842cb840a2c9a0f6c4db1e323c320e7c51d039e07b434086ad0d550a7e014820505c509a63338848833f184c30582cb08c9037e31882e7173d034e06f80d30ad215740cf826901a61a442b4426981be034c2a98568833f034c27e856881bf0c7406f891b062e242a06fc31906462692069c0d321fe248a069c3270d75014e0cb82af05ce1c12019c839106e2d8c20b901b101d00b6255849b005e0a7a006cd6b001a36f40168e2d0066309c0178053192602d6050804c80a735ac0168e2d001a36f410284ab0066309c11884a71c5e1a1431e8b20806735ac0198029192600ac6818001000e00346de802d1c5a12ac102849b16961324395863b06e238745e6835b1c3e0ea40368b47006a148c0b880b4806735ac0168e2d001a36f410284ab09362f52016c02d06de3872016c00d1b7a0dd4613802f1ad6080c012802d1c4e00cc02986490c76118c1f68e20806700b41ba8c270142324c1f88e29001a36f46b58203004a08c4717849f0456077c6f88e1b0d0e136c2ef873b074213da016c36f001a36f470e80331ad6340c1ba8c27040600b43458651046e389a016cd6b0a2238bc24f811b1a0500360168e2d1ad6003461380cd03f63872006c00d13a9033624d8211033e129a006cd6b005a38b424d810b03f6387406f8c271f8a418425c80d31a0600ac006824f03c500360fd8e1d005a38b46b5810b01be309c0e88fc520c212243b384b901a6340c015803f1c5e04a407d849b0d061a2c34386990c7619b432d873b04d2002c00683c3192608ac70d824f1be2033426d821f064213c21e1c3a50dce386a134c1fb1c3a41847658039095207445a5835b07520eac70f8929118a14a20f0c49b033e046a06fc49b042200c404f40d3824e3f32016c02d0786324c1188fc304560a9c06f854c805b034c613850f0a2a074425881f91f8600b402083c3192635ac1188e2f093e09a470d85bd0b32042c04f820d1c2211940f0804b01460daa2ccc2fd05be3842134cfa504d10f0e0698c2707860e942888e2e878700fc03d823303f638747e18015007e38bc0e8858f101a02841e18e1e8b1f143c377424b81423d94326824a8b07028432745738cbe3c422a6c5d504650ca62a68329064e253a2a6c8ed064a23c229fc60b0579143601f850d0f2d14b61d783b306e23f2a185c59706161e1206cc0d916b5144e318858e8a1b1174003863509fa44142f8450b8a521c1a27dc6350a2d138624f86a682ff001c0bf44cf984a308c2ed8c26897b0d342fd444d8866113225bc5270929123619e8760843f136c10f409f804a274201ac035013d11fe0cd80c688cb0ae40fc44618d3e06a222bc3d3027109de13b904310ed09de68e8ca702b23a2a061c0c304ed113e30686150bd9113609c8c0a880b0ad4257427f880a38bc6d4827f1a9111260e88045003d102e778840a888328544fc8187143510c640388ff112910ae21587bc885f1f7c4bc4423818601d4218853e881f103c6d2849d1b4d103e24d8499092e36a2205c7d109290f5e1cb8b128377316c5fe82971819032e06581ba86cb032c1b281b710b9031e0d080c711b90e764a988488717168c36a43698a2a139a1b2c0cb0376230a1b0c75308310d0e42b8a5910d10d0622c8f58863703ac046430b80320f5c3e342439516090a164c35f0f110a2646d8c7e837706fc0dd4277920e0fda0b0c16111c109962c1852d110d09361dc83bd138108be02c804283eb21a4208886483d3113c226886c838b209c412844b1055067600c81490451059e30584bc82c31194164843f1395053646a8954817f1c9405f88fc8273111c0ce8931128a111449e40a5837a3e8c052412d824a047c0728812810f021c43d812d10d1021e04385b2825b111444040bf889a2632051c0e1045d021e225843f10f902064da83bb137501e65fb8d210422334a030c423009e188201fc03f058a08c4116800700c2144c27e84fb0a1a144404083f500f20bcc14e855505da12547cd83eb07de0604051812900b204841b890610fda184c30f830f017e151c27080870e3a257c38288d90756038c1ca844881c7374444c8d80817f142c377879b11f5028e0c08f9b058a001c7e5818f06ee059418681fb01c6021e2ce891d0c4204b420880b7077623ac51140798a1a13f42898061007e01e4386833d05ed))) (q (q (ReplayFast.packedGroup 6 0x3cda13cc0630ae60232138c12505f90946031850f0b75077617491028397018c0e18646834f001c312414584be051417b41a383861cd2086c2791e2902be28387c0813f01e469080af013e334c01f8d231a320e5c1b78d170756127c1158cf307ae1b3439b8f12813f018c03c8d21021a12c4057803f1a46334c24f836f168e0dd468b8bf71a3a00c404f8d0509f23c240d18d1f06ca19da0d1c3a108e2233c0cac85912f1043603c8d21015e00fc6918cd3093e339c1ba8bf70f660094017836f1a2e08ac67984db03be3cac34184ad0c760ee458540af80f2348463180af06ea2fda057c0791a4211140508cd3007e348c0578fd1041a341402487b3005201e4690819519e604342d08d18821b12c40868f5a832b00c41a480a1007e348c1d28cd3015e3f441068d051f6209bc02487b30052136c7be81cb05fe248467d410d80c62cac0cf85c706a102be024803f1a46334c03c8d21093e1a0c34581330cb60e9405090c31e3e3d940078d19001633cc79587b3021a12c47ad8f871656146415582b305fe094467d407999a606545fb84a7097e065403c803f1a46334c24f86850c7a2b5432b80ae833b0e5c256419586e2347401f8d2319a6127c68b84a9032a2b5426282050b0a339c000803907de016c4568d1f07d60e842388d1b07f6287a0cac4a9069200fc6918cd3093e1cac397873b032a33cc7868b1b0742347c1f783e51b8a00020cac0630e5e1cec0ce8d0519a600fc6918007032a08141a98ce700723f14830801f165a122479782b3056e23ec68c419599a600fc6918b2703290676669803f1a46083c2c68b2718c6067401f8d2319a6083c56a872f0e7612a424f8f0d03ba0e8414783ef1a3d06761158cf2832b08ac631412b800e125411485c7033904360248d05025e0834086880e815f345c0fd8ce6812f0a141388287199d015614b8054812b0e942a14063832a0a7c1ba8097012a068c09580630c3e0dbc20681a70c460ed426a83150bc60ee458b4097807e152455590630a9202bc0248097152222ac26a848c812f15240578097067a2a1c26a849f05f6042c2fb4549815e028405780490346188c3088195067a187c01f851706de1354031840d0bc62ddc45540af8c461844057836f067700fc28b40af815e152452740af8c460cec308854d165608b405783750a2d02be04b8a6314ce02bc53d454d807e08ca2a4c375053f00fc83142458b0a0a7a0e5c643048a072a2a0c12701e512f639e87290e6e126428d84bd09821502294ca1f10ea0ee4518418b83163392285c2430f3d120646e83b082bb142c6918c6f02ba350211bc02f046e16147c4820b0901113e22784fa8a17142c0ad81571989142e65681591d2913de3ac854489eb06cc1984099892e0262265c471145912e628d846489271a64099851d0bdd119624e87dd0a9111161b78d1685a70b4c0f3821487c70cf42bc830887c30e941c7cc7d0742330c1f083a119860f8c1c78c6d088a1d421c7c3a107e2330a038c07111ba0e3a230c00503c5111624f836319790f8e1f78cc887c30f9465c40558056180c48280550d150efe24f83be86f718ec375835906f60f221cdc39707350efe1b1875087370e84759839b07e234ba1cdcead072e0e8475983ef1d720f947558e7f0156146c14a8b190e8e1d34375866d079a1db41fd8c4d06e23a7a1b1c6890e521a2c01582970a362fcc790424b891e092a00bc01706c50e4e1d3886e823b025408e40d981ee03621b2c03d1ea5032e0658364838307044b2438b83a61f8a1adc1d512dd0d5e003890c867f001c4494329800e0cfa15ac0070ce9092e24983e0848f0e2c3f4421d8052150a101cd7b03f301f46be4113865225c44ab832311f903be4738775193e055c68740cd83a641445958520816b10841cd824681330eac1cb8ac302261ce2021c211094e00ee342863d06b500ce1cf865c800300cc01f8d4900022ffc01d8c71004233842fa81df0d161a1c32d873b16220e94050815309ea174440e8d248077111401f8d49006600045ff803b18e20e940508830807700cc01d803f1a92136c0008bff15b6338405a84ad1a8e0e841cb8d431a62010c69f403b807e352426d803300022ffc0fd8d2b0062092c6388ce1019a12b46a383a11f8601046a1403380022ffc0198d15041a3382019c0331a8e00045ff81f919de080c670403380022ffc1088ce0800333841ba8d47000200e467782050076004c003803f00b21e4c69f90bd0b2e227a000c3751a8e338424d83711a5600fc6a48d3f000231c459383a5059602641078cef02260ad468a400186e234ac1ba803f00b61e4c80d90bd1a7e1ea46a48ce11a8e001c56d822b1a4a1dcc67b84db0002083c1028d1519de15cc0fb801f11720acc077800d049e0c7c1808849082226a2000c49b20ce42c40198fd30e5600041dc87ee83f307e42888d4883f312c40fc82b3001a0aac7e1801503f6119427c81d106ea2ffc56d850f0a2a0d44670824f004a127c0f18683026602cc69b83f308a60f8a04cc3a500520eac69883a906920d3c0e48adb097e12a485882cb06ee083c0038cef1a2a00e415a805b0c7a04a409084c50b1616041ab8b0d0e6e1a6438f839319ee087483685b901310e4e01c805b02520d4c76584eb1252142a1abcadb09ae136c1c9846119ed0ad601c80070052) (ReplayFast.packedGroup 6 0x8ac28785151b3a381c012874b0d0618ec36681ef0926389418a80411d5e2d1c0368f59035603ac1548389080901061d58bcd00ca0e046f083951f86010476041ef89ae13747a88eae83bf076426b84d909b63d441158e0083b312742ed84f108ca1cdc39f874108fa147428d863b0e261a340ec8c09189e1d441f68bf883b3176c7b48d891ac6364c83283e507da0fe46cc8cd91eba0e840ad841f08a9062e1b7818b06de29dc1b781d5000e2d1c03680eb054e095412e80c50202289c1fb845906ba3d240f784890af60da20eac0070b1d062e15482a506b601b418d40ef8e2e02ca06fc48320ed03368a4869305a502161828f0c801f1a0c08d4005800e003c63080051a120214077818b019a343c1b78375025e34341c480df162e0e841188d1281bf0e1426980df03b21c2a0c5c0ef019a003c63080051a1202141b78f49091e12445a3867b101503be06683a9001e318404280051a120dbc683837517ea00c4686843d07de180400083fb0a360d6436986f10de60f241e68cf9083e029c0ea8f4909c61bba066c00f18c20014684806d071a033422c8b46819b003c63080051a123d44248808506de01b41c683891f1a344c1ba812f1a1a343c1d084d5162d00160428d0d000a003c630836f1a0e0eac0668005010a0dbc68383ab01de343c2388379179a33943f38a16821b001c30e40ef800a02140078c6107ca0dd41b78d0d1a162fd4683803107560fec1ac80cd8da21b7458980cc800b02141ca83751a1e18045fa8d0d06de0fbc6838d05000200c41d583fb0a360d641bd86d30d061bc41e680050e963342042c00f18c208c4688818b07de0ba4000400f810a003c5fa803f01310216007837517e9003e16d8d1319a20e4c68483a503be3444050802100f6001c682823309d60434341868b0dd6194432d86e91e3e0214007800b01de0f946858ef321660ea420f8d0d00a222341e0410d893e00841b18f0f021a33940008cf9096212da1c9c2db1a26077c68880a100421b641d5836f1a0d0b6e0ef85111a21077e050802119a21e1c3ca8d0703f633920c5cd131a1e0e8416d8bf5031631841158cd119e23414012821109b6177c0ef42db897e02620c5c0a107263412066c22b19e1026668883711a0e343468984150132342420b8c611a1a341c6888cd10a9a0b6c59390b30002062c1f7803907d6033220bcd1104562d1c67882eb09b627540c58fd2882b0e8468783ef05b600021b1c49f06c50ba625f8d0d05b714d433382a905b5067626e821103390b6e29a8d110b5241a2158c1e70ec6181415842278142127c5828f2b0d16002c84341bf88be04e43b08e38817b123c0cc81a11dca02f41138312836f001c2aa8bea81e3135408140df9e8e037c269841881bf1edc1bb40db9b9e15f2044c461011224b407888f3104a036c4458415009e06dc7df86710d860cc449140db807e022449680f11262248c7a086c30d6623cc2308563104a0ba40df80df01b6082c2b38917077624ac28384bf14b240ec27d893505b6176448582ed1cc9036e23082e911e602244968563104a248c49880f1077624ac7fc850714b210f40df80df0986130425f8f410d9240ec199862f0f4a1e8c3d3803f1dee13ec49a847712060b6c2ee85d90a6e174c80c83870122242c7e0854f01b613fc69e86170cfd0ba6044892d08c2104449842e789fa08ba078c92305ce1182044c461104a24c449185a511160ba420b913d0d860eec3aa892b1b9e245c04484bf104a24c449184610b4a222c1dd892b06be44f4361867101e201241bb446188c224ac2d3893288c3118441245a7807e06d2173c2e711e51696412800708c224ac808835f0c36040437744998c6a18fa230c3bb1261015624c821100a908de105823688431a9432283d6879f0a4c250851b06fa10843a3874f0dd61a3423083ce8b4706f479945a18896261a2cec0070e1116667ab82d089ef176c27b82488b2b3de481b458b893e180c2ec8fb286d724bc1b542198432157a2c0c0930ff115fe7de859486ab044437f426586aa206a0f4c48f04c907160e281e9221e22021efc453086e0f7c20c42298032097c11445738b3e0bf22b4c00717d5104e5b180a50cf106364c288910826105c5054189831206322a7c1890c0d15261f68f75086d146615987ac888b0d2c24a401b800e006a1b1c0250bf10d56046811f024a0d52184c4a106c505be0ba816f06121112175c11d034d0b361628805059a15bc89f42d58a320bac16a451990e6234227cce9916da382a213c5d9084d139e61b83a517c90dae7e583b4845f1ea47934013802608ba0bcc02b1df2078a0a1c69d02860c72072c0e501f30dac07c818f03860c840bc41df893e3ecc0ef442b833610ac49f848f10150826104848d8402083c6f542099b4a08246ac446f98be31741028c6c80c7018c32a40bd80c602f21b4c06306d111b6031857288d7018c2f3444580c611b2039c06300e504b6031812c883b018c409401b80c6006a0b6c06302d906ae03181aa87ff018c27343f380c611ba10dc06304350d4e031835287d3018c23543b980c610721aac06307fd0d4603183f28697018c1f4433d80c60d52196c06306a10c56031834a8613018c19642b780c60c220f7c06303dd06a603181a8853f409c1e98dc880f301e4690428f900a1dfc4e942878136)) (q (ReplayFast.packedGroup 6 0x13641cb820f1fa501e613c808d1e22019c034833d000a0dd403c808d04f201a47888067067a00fc1ba8005168e08342d5884905b2163416d420d811a0dd40348f1100ce09e419e820d000a0dc45a383b100a5097600282911c7901e6142807884b7134424a422384460c3a116c50f0889083626f88e28417146c1fd83cc80eb237400f80750765009e013802b005231aa013cc7b004e336a101c5270ad107e638483ac83df12fc26a80530b26065a0b7c511186e0dbc6158c39180a30a434882930bb605bc0308b47185a29dc1d589c282df30dc5f284e710822f72071cfc3224a145a03ac0750351031e274832c818715d41528cc480df07ec25a83b480c701bc0b780c7007e08cc779820d01860fbc1fa818107d60dd438287a904ba1f0c079803502720164031889d01c505be06380c307de0fd413c817d01e5030e0638541018e08340378375007e030c0b78278837f0acc105416f800e42f4079878d02de05f2061c0c7041a01bc1ba803f000e08cc77990bd089e1ea4079878d006a0164094831d0352030c00f40c786ea031c06bc03f0b55031e0378375018e0fd434d8196818f0dc40df8375007e08b40ec83eb07de06040378375007e001c06387a900b21f0c2a380d6837f01bc1ba803f03b20fac1f787050f521e5c3d081ef13aa05f406bc13900a638e2063c62b0f26101a047c19b0326052c1f9406f86e23c5c06b8371000e066c46e806f018e0f941ee83db037e096c3c4406f807e0dd41b880ed000e052c06b80590336068446e8275014e064c085809f018a080c339806f04f2054c08b81f880df0dc40768007029600fc04781b500dd080e00388dd018a00fc1ba837101da052c04780a70342064c0cd80d7036a080c20e837100df1534272806f05ed080e085809f022e09a417b826f08ea360c6c282031b0d023e1b880d701da01640cd81a1000e23740a58275058a029c047803f06ea06d4085809f01c2012417685071dee1ea427d8a770c4e059c29f821904c603142a6826900f609e40a9841303f344a446c8d57167e07e46c142759f8a1f9c0fb8489056623ea12dd0b30a9903b67fc805a81c31c0439840d786e2001c1fa83ed01ae09d407088dd0dde202c284825b01da1d4c8598f490a99096e1b8800701c20fd41f688dd102e202c13a80eb04b62d1c272854c81c3001c1b883f507da09d407080b904ce21342a64275875e120405c853281af016406e80d7090109a66bf8e910eba3a12116c0031d1a35fc1078e7484531e241d885250a4e11fa0ecc2a903b108361a9846d0a9901be02c81290242001c09182590c72018c00f806f0a99082e02c81f683b31a6c2d4826882eb027c883828b04ea35820a5c3070ec904460a58a9281bf0b14106821302ea312414684a103b208c406f83f1022200ac04f41d982ea3124250828d17ce00a4088851101bd044662483f1013e31042c48111146a19f20bac3f502ea0fbc5f38c430746074a0bac3ef0462037e6238c430742127c0ba8c490be60a342ec89bf00c22f9c62080291f6a162406f417587ea027c145802b20fa05d20e9c18112ba02220bac3f5013e31041f5823b187d035e235902881ab001c1838382805f07045928924800700bc61880d5000608c4732800706e20e841cb8e611c9a2d1c21582eb02ea0fca001c00301ae3982001c0d51c6e08ac6fa82311cca35c42ef85510e6e1cf434c872903a6000c015821f000a0bfc1808e0f14f2399c1be83ed1cad074e6b880d5045637d41188e650aa21d04346849f1c6e0c140f140d7805e30c41ba8e6301aa08ac6fa82311cca136c71b8d7107e20fbc1f28371000a399c72b8e4303c23c6c2ed84bc81ab153411680d51cca0e9464e40d581aa35c42a6822d1cca127c64e802901ae15341168e6503a635c464e8029005e30c401c8fc520c2016c244848b0ece08a43fa8b2b04d6393413788d681af398c6b88dc116e609ca06ac02f06ea30c2017c02f1cc60124032402f807e399425f804906ee00bc6e08d71090a009402184a7193a1a2c34386850cda1cec31e8ac31642393423d806d168e12b4224815301460e8405380051cc203541f787b0805f12ac017820b1ae20094581804d0d0a028431e8c9d16420ba2010c021092e160a032c319193a14447328d71093e0dbc7218c31045637d426d80651c9a2d1c036852301ae0fbc1fa83eb037e3c5c16840d79c6e14447328e670f620762032c3971e26019406b87368633144473283191c9a0e7c61880210142197424f8d70863301ec2888e65186202841d2836f10620d1405783159de61532182c2910f620fd400242e98462399216dc39b1a890b4e266860282e719040b942a58aea0e6212ec433045a1ea20f7c43314c22d1a0efc31912ee16844c441bf80ce250a0d5ca770e09062e1488293000100ee01d8fd080c30dd402080e9054e04bc176822b046203e45a3826709a2143c28a873307d10106020800703160dd41b784d50a221344348862b1aea0e245f5849515161c1402982fb00c203ac154406188be04e427681bf1866172c03040418a22062c1ba826f00823a3c620822b1afe37e401288cd072e0e8473d81ab1d150106288818b06ea09bc0208c551d9208ac6cf8e09004a23341cb83a11d623b0c0d5c341168d0106268851109aa001c0c5837506de09bc0ef8ea318a6) (ReplayFast.packedGroup 6 0x78e44f8777200618ac1d0838508be40220eec59f03b9077e1b7859f04ae2c5a0eec0071f563c8c03741bf8ae606fc2cf829d06720bea0dfc3ef0542167c29a867b06de3c5c065862b037d075e7f682b6837f07bc15741b983ae000a0bdc8b70579050e0738142813b0274143817a836332f463c81e5191506a607381a28297012c031412382460c4a037c515045900f60fb803d00dd02be0a5880a815306e43318330803f07ec057400f9b520dd40d48e71003e049c000810b1d9a003c0548dee83530b141ba8ecd02aa16a41078068803f001c0d4801f1bdd06a60d480011e2206c4045808c83530dd4766820500563a7414881e4801f36a40908127025201640008ec906e20dd47548ecd039a0814007863b16163cc45e6846307520fe475d8ebf08461fac0d441b186ea3b346d481b11bde08140e68ccb005209ca0d8cad9000236a41ba8ecd13aa042c054c1bf001a09fc0548ad9036200020e8c1550b5201a20e6c49f1835071e600889e8363126c0e3414d8f96237a05fc0bf0a1a005e0a6843d017e06c422581df0e0a0e842d38ff9039622844b6862d002e0b3c18190c720a217348498220839703ac0be414d887a02fc0d8844b03be25b441b81bd000e25540a685ff0b5e3eec2348a890396169c38241cb80d207ac44f80e7038608d400986e0829b06c4225814d12aa25b441b81bd0e0a0e842d3847305ba1d7a0d8c83b077a263200bc069002e1b0c36086f70e8606c482886df0bc214d4239895501d60fda05fc0bf087a1d242e0803f0f8506c61e283d30806260a00fcf931e2200e400f41858fc206147dc41af8aba156c0348535104606bc47c896d131a06cc19385a30bfe0f6422882c6835f208c1de82c6806b001c7708059006a072a0d5c4d50145069e3b082fb00050696003870e82df17a485941659092442c42489f71421022e07380eb01160bf4051c6370462141485e408b81d6039c17e859b05ea05c40bb8fef000e022c05182510df1004e003801282bf039c0d340f981ce03e20aad0450d5e000a0a3c3e5188504f6003823d176104ee7cd83e307a904262b8824a81f7172c11140178372077200ac015002d03860e681ec81b70ef408440d784a61642066c20916e902c6003840a814b09bc4b440998776284a048c1d1091607fc24785270ecd023e31a84fd0bd501c61c78cc680d3262c41c83bd12f5019616688cf00ca20541dd88c90a0e01a401f84fa80d31e3c03288cf117a01a452c843d102a0eec4649033087e051c7a38ff9007e1ea4354836108d20e14038816480d3233c0328069162e1fcc01f8aee80d31e3c38486370676019626a88cf102a01941dd88c880cb22f444d8815119e234449d86c30eaa201425f878f09a21444034808f226229640328535087a18fa047c8d101b60bec01b406991a218d403281f3162d019646788bd0f1e15fc52c8563087a40cc21f88cb028e0f7a01bc03f006e0dbc3c9807903f601a4032800280d30a3c16c406580f200dc1b7837103f6019448c8b170ed20d7c3f98173119e065456b89da80cb04bc1fa803f0f5201e407383f10a9208bc09c8c01128225ea01bc079006e0dd40348065011e04bc45480c907ea0fc40748f1707da039c0cb82af14fa02240b7863100ce0e74050810902be04f409d8a2520a227aa047c03706ea01e40348065097e001c48c8b17151603843f988cf10d2285c0ca89db019a265a034c2cd00a622a478b403786ee0dc400380370e0a023c78b403786e2001c03c803f0f2600dc02c901b0122019c05881970212287c50b809300a6035c3b28099014a03dc07d89db066e01a40aa83ef034a0fec72d85851cbd069672385851c95055650b87a90a8e28940aa808902b204f451681390c5216d40d78e4482b31eac27d4155924e0692034c03f07d60f941178068814b01e40cb83710092001c15783330c6206f405283470d8e072c044815902aa06241fe84011c8a0f9472040d78f520fd41f683f101ce25042a3822f027102c60a58f16812301e41b8803f0f2600dc003800301223b2c02989d305b241043774091800601e47e389d2806f001c788805b0b2e00dc01c8b1705820b54001407989aa035a034c3c31459019e0fa886a80bb01240468b4704f201ac03380691e220cf401f837506e20ec403c802b00ba024424d80b11ca637cc26d80630522078c2a1868707421cec727824907de3952058c49b00560dc408580b11c920eac12e81e30d061a2c31d866d047e1cb2058c4d900560e5c2a1829100c5024603d8e6f1bee3944723839b0f060eac04489730842218c10a81b101221a5a02ecb4704f20234035803f06ea01e4058837100ba06ac107820d0d061a1c10086990e76380c75b849f0736087c26d806321120222106c28b0056078c3a88479093e3b3475383eb0c1e3af2100cb47011a0dc40d5820f06ea00fc035805d0d061b341008e0b1bfe0e6c26c908a840301e4145802b168e09e4046806b1e2200fc1ba80b10d1619b411d86870e761a0c366869906e206ac107820100ba099c3528f7705fe083475e848d1f8a13e424583eb0aca09aa106c49f07360f5c5198089055a2d5c351903e816300ac1b88003051606ac1078ec51c0a3a84756849f07360eac05881e280f30dc40468375007e3c440338069067a09e45a3800500f234f46968d271a76)))) (q (q (ReplayFast.packedGroup 6 0x3842638539023900f661084db09de029424d81c907420e946218be707ca0fbc61f8c4918820d3428d8585048230a401e911d03e2305201ecc49014a126c01e82ab0566308c14080d9016500f60528edf187612a41a48c49007e311c61084db09360724026803d013e0a6c611851d0e3e1cac02b403d9892301c14b803f188e01ec5f382330b8a30f401e8ef280f7312460387510d0a18f476f803f188e015c030804c80af30ec24e80a5095213142c28c40809b00fc623822b180e0134624849f00ae027c3a886830d1204cc394807b010630fc2598c230a3a1dac0a340838ea21a243948f2105f21d7203dc2ab05660a0c6114057845601341f68c3f1882015c6118fff055603bc1fd81fb1875015e0458c4107da206461f803f056612ec80f8c3b07e2431c1fd8c430be60afa026cc49007e09bc14082971846027c159808b203e0fc48638c430be604e2005c4bf00c6002c01d802390a24472005c03f005201ec24d8063188e0844050812300ae0134345800b0cb6020c1d1802301da3a52091c49b094e2c145f3411d87ea3122084c1090197007c06541098196037e01f8690819700fc3cb40b58a0e0dbc1da819303420dd409840ab8936125c6c2405183662a940c28327073e3f6a021c477145900c616984830b15008e6538e8f00863102010c021007e3612010c06300460ddc01180a5006231dc0318c07004207ec6a740318046018c1bb805107de0fc40184051804613bc6bf8063180e360402883a100c60fd41f5809f021e01940be818f168e022421a8797088d01466c083a1004613bc6c381db0be6176485e8a2e8063361c0528d7f00c6301c04f81d9046e2c3c6a784bb1ac1008e6bf8063180e0dbc6bd8031016a36041f883ef07ca027c6c38d7d0046043c233851b01560fec1e686f50dda194c367805107760d6205acd7f08e20e8421e84ef003e361c2f985d9145902960318d83007e3a6424f8c45004a02d40658233014a0e6c1d0806d168e3a4c07c87d310860fbc31b82a705fa0762065c03f1d3208ac65580a10066213473f40a5816a00fc74c8d83188a00946fe84db119a12b40528430816b00fc74c87a9188a360c05a8cab045637f4065839b07422d1c7498e8d02ee0f941f7809f1d12428c74d40cb89b6009446684ad04de084c88e84a50c6e146205ac03f019638ec05a911d008a3ba2065c03f1b0601ec06f80ca81db043c1f8809e819732ac05acd831d32018c1138c44814b084c01f8e99093e44741fa83ed07e23a3474d8e89103210b42f985d9014a32ac1d381fb1cee0fec51140a5811600fc74c822b1bfa02d45a38e7e812f001c11581228073057c01c807905be01e401c803f1e223e4c076800302c6025c3b4816d023a0fd408480f1014a1dea04bc003055e032c286819702c60cc43b486c7012e1c6c09e877b049a204455f8846812f025c876866682e30cd4516413d939e270c1dd884a807304f401c80071f8a41844ea84890ece09540738927034504f6075815f1e223e4c003803f05520a8c00f8371040604f43c985970dde16fc3b0816282d700fc3c9411d823a05c40b583f282b300fc003815882eb092414990950e81025e0ba8097000a0a4413d8d5e837300fc5bd84d507de38aa0dbc5db018d06be0fd8fc306ed06b616f81b8831b107c8028501088623f20aec8bb147e20fa022c039008a0dda082cbb1040642f2080c3eb054d03ee15990608023139c07883e500220fc400240118046043c0088c9b192e119c1fd8031076e0ef4457835881e303c41d283a31cd503c665183a1193d00461d28e490022397206cced320f6133c2a2406f8aea057200fc5150a1e0d2c26a8013003e01bc2af83f5054502b63bb820680df14541f780070a1e0d2c12d851103ad007e00984d501b201bc00f810501e2058a037c3ef09aa0dbc28a850f0696001c288806f0abe0fac0d6810101f602b2080c6130af2040456e8f9104d902b600980030ac20364065836f09a21454287834b000e135429a84bf0af6063405681af0b1e065a0d6c4d50a2a143c1a5800707d6004c1b7825b01b20ffc203878901f6058e315800281f703c406cc37500260fd4097406fa20a1f0a009c163054201bc009817d00de001c0b1855504b606dc268801303ba0a8414e826f0b3e00fc07d80d902720dbc1ba83eb06d6077c0cb809f1d163a1c74a8e151b0200ac28f8bf3093e0caa06cc1630aaa004c03782ed0542001c2cf845301b20f4c257832c81b310dc1ba818e802701bc003816303ba004c2aa825b08be1344229859f07ce0bb41628535097e0cb42b0857b14fa03f40df83730a5606b415781af032d004e1f3816305420a7403780d90386001c0a18013124d07762ae8162837f0e1416441af8a261d6c1984163800e00fc0ee910507de1f0a058c47f1e2d01be268800700de14542b9829d037e02c401f82c502c609e42ea80fb01c60fbc0eb81af18b2077e05b80d282c700fc0df80b10ae60a7415084d1000e01bc1f78277011203ec1198b2b11dd031e24f81628163167c17d82fd053a02c406384290aaa267c2688f5b000e0dbc114862a818f155400384b10572031c24a40b1800e167c268851505f602c415c806f07fe0d941c1836f0a9618aa058c59f05f60bf414e84d101621574003806f01e6077c0df803f0852078c1b787910c55) (q (ReplayFast.packedGroup 6 0x170a013c02706ea0392013c37509aa3bfc17b401d81ce0a6200cc03f1761005e59281c1036600ba00ac5770fe2161a008c0830ef20442005c50301dd0006008800b005a0dc478b8765007e0dd42838517027e03dc57787a90f2613ec296810b036a005403b81670076007400b80b1003201ec66f8cd719aa000403e8cdc802f059c053803f07ca0f741f583db018a3d6c05b840f0a7e135c1378991168e04e400b802718f632cc6c58d651aaa36846ae805f069212a40e74019858a0dc478b819b0032029c01f837515de06d41d480b100f60fdc21e802908d20e4426b840f0056013400786c51b2e363c36986d107f61bc4381873b08360f2c27984f1077a436c42d404d852a018a015c153081e00ac06886650cd21bac39d804d0492018a026cd8d04163652014cb47005100ae00786c51b2e363c36b86d30da20fec33786f10e061cec20d80d1079613cc27883bd00a2216a00ec3711e2e064c0cd8019014e00fc1ba8aef036a007413c815308d219ec031811707220f940c584d700562cfc0e68178805700fc000802b0bb613dc23285850a3634ca015cd451a5234d4676858507a100760cd837106ea00ac00e802980b6013200ec1930032054c2348149013a00741c890b302f60fbc17b84d7000217d41558085005201fc6a2824519d902162378c5f18ce0464632407f80fe01a4453853b09c101fe23783a5010a338c1028cf48057029c1ba802b00b60bdc15e8219009a09840a980b7019e2cfc26b86690cd6003c0e6873b0d1213cc08d83a511460f8202dc7c90a99013617b82bd04be052a01dc3711e2e066c07b810b007e06d40268b4700b601fc6f0803b1915016e5a38d9d18f20e9402d808880ff01fc04d803b1d8a0254751409b997a32c404ac20503c100ee03f80a7167618641378219007501fe66c8c691a7a349c69d82cb19d101de0cd80f706ca03ec24488fa80b7336463c815700c501361b88f170032029c08584690722135c24483650286054c0c9819b007e19ec03181170bae0f94026805b1dde364c2ed84b880b700fc49c8b3f094234f469d820502e9013600780011b3e44540bc403b99823a940078de31b3e0b2c763402d807e06d400580110a0e0054296803b1f963c5c1b7814303f61ea43c984fb06be04bc162805b057a053c88e8115005a0b1c411804d077a015c0508473198100b608a806911ea2d8c217807b077a01fc23980710512252c0168c9080b70e2c2a6401780d223d45b1842f07160ad400b80c080770c845a34011807e06d4283801500222bbc01d805b06ee07ec0e3803f036a040c001403b802200fc0798377069e06d41628aef0a0e002c00a82fd05f609bc03b8ed103f600ec58b803d113d00ee3da8069036202540508c0918a200ec6294095901e20bc054883480ef00fc3c9850706fe1e0406c825503f60b0a008c03f036a0dbc00882fb00260bf40058507027e095415340419b323b0404a8cba80230044005803f036a0dbc78b81030136250c03a4011801600fc0da837506de0f9439880370206000c00883ef0082199c0d64075807e03c401b400b816a01dc056800b00ea18d4304803f036a141c00a813303e6053c1f683f100c6057c09c8e8b12b2178a05ac075001601dc05686350c1200fc0da85070032026c09f838306be42841c381df0272117c6548e95074a2c5c7454077815a02d404d838300ee153205ac507002a05ba056c507002a0dfc0b7808c8017141c07380b50a0e005403a8635015a039c30480e901c204f406a838706de428409c804b001502d61bf808c815b039c22f80e1070e035203ac03f0a0e145c03a80b500ea00fc0da85070a2e00547e1801f0d2213441b78f1703aa066c0d0809b017602e419482bb0ec2069c0b780ac80eb00fc2838517003e13440da807505fa0dbc0308f1714ee07542a6809b09d604aa03ac125023e141c00a80dd00e906ce0de8826800f001c4b3409d800e02720d1c007061502c600380b0815f001c057413b800e04ea0c6c00703f10616003825a80eb001c03a40bd800e02f20c0c00703d105f6003849882ef001c493416f800e3cda0b6c0070d51058e003852082bf001c2a34147800e243a09fc0070ddd04f6003892e8267001c38c40d7800e035a098c00715b9048e00381fc823b001c21d40ef800e1bea076c0070ff90386003902881b3001c77140b7800e1252059ca25027e27aa041c18d131214044c3406f8fb21e2a02bc3eb07ea0fbc02b803f01e2004c03d8181007e001c3d4806f00c6016417181de80df0604085818f086e04e4037407b853a121a037c181062202dc04f80a50f3a3854216891480af00fc1f783f503020fac078801300ae23bc037857501e60ddc0fd8c0f1109015e0b78232809b22d45f4403d8f7e0e94607400b804202940058ca88013301c01e8009009a2f9c00f8c49074a13bc03d83f1188617cc02b8c4080f72f9c00f8c49074a027c0e98c41077e19f2026c03f188e002400f8c4900c20dbc620804d013e1d4434483090e5230fc115850b07ca308c2138c42809b31040268c4909de0fc462185f300af1764265404d98820e8462183f107ca0fbc04f8c3f077e3122004c0a5001208ac0058be68013002401ec03f188d0026610803d10a2029424d84db09e61ce431e87410d1a447460a8b5102362c0c255809f0012) (ReplayFast.packedGroup 6 0x285a010c02501120084013809f003e15044bc80130f720dda013c01f00b6004c1628a591e0e10f400082e702e100961fa80250042027a012c089003e016c162829d013e034c19380290606010a010c089003e016c16280d304fa0c8c36d8ac48033008404480650026007c162800900b600640ca800114b220cc21e804f00763eec04385530aae023a00cc013003e009400c82fc804b002400f80f304de0092010c021000b18dc009800480230bd400980108043007c01082fd04de016c0798065058a00240018025004e085c2a640278752009c43580511eaa13d2013c04f00d2252427a8f550849008600f80f300410096001803f18a62fa46258c0909b20872010c01300020ddc3dc8972802700841f880210192007c00984bf0012000426884d506de00ac1f68197021a009407580e9027200b403282af05f61c445458a130a520eec43240258012008426883ed021a007c009802b09aa0004012801f05ee09c40cb80c9058a002415782fd01ce15ac09c8017029e04d40168331065e0222012c01f00421354138800909a20fb4086850f0a2a0004382801300560dbc1ba800303360d940bf83290272077c804402180020dbc26a84d106ea000c76885150a1e007c0098009004200941a883e5030a00ac26b80270c5600c401a80370272213c0b04037803e00242e4843902da0cb40cc819b033e011a01ac26f0b5a14c2018c003007e010469c8d99052e3b0a013c50f0a2a00941a8818509ae007c268801307ca00ac1e2802109aa00041ba80031da20b14004803f031e009c157811d02723d740168089088200c42b680408063065c03380db0a5228942c08a2c805b000c01f80c2804b00842688375003e004c00483f7004a063c013811d01be117a012c43d000213540cb8705097e007c1628009000600fc31588ef00ca0abc1a1863114b21dbc294402186de135428a850f003e004c545818105ee061401084070812184c01682a68043007c26a836f15160bdc2688013001200fc010901b02461f5c1534021803e13541b78256803f00dc0008009000600fc3be807900a5006e0a78022801300040044015800600fc01e401180760632004c315000706ac00140058b3a0cea001c00306ea000c00280010092002403780148013001400180590072042401d809700ba077c0104005800603cc00182790006000423680348007001426a84d10006004c01f806105ee0bf40138b4700be08ac13385d5031e143c28a81a501c60cfc1dc82bc800b028c00d800900060014008817700020ddc38283670c561ed200dc00900060014008804502ed0046051814101160bec17e8255020203fa004c003000a002405182fa801317540d781090baa000c046806b168e0aac0048011000a00fc3da801b05fa012c082856f06ad006e046806b0baa042417780d70eed004608980d70f9d002601f8009014a008c01084a701561a3c342863d0992128c7a98dab1baa06746e640058036000c02f80050212063c008401b8006017c00282ed0212006c0e5818f0baa099c09c8b471e8e08ac0b182d70201006e0068003000a0bb47fe8c0a8023017c17683ef01ca0a9c133845f002208ac29782d6801b00043824005800a156400e800d0036063c084803b00232d1c86e400d8036000c00e818f000a042c0848b47003e008404f8009014a084448a800d00aa3a5a006c09f007e02fc008800d049e00c470c401f968e044c0258fad0272302c11584a50619006e0268002800b000c08480a31f563c8c00e85d500f63d4c0a3400380f2000c0028053118e0232002cfd50205000e084803f003600946bb8e3d1ca601b4002801f07de0f940018e711cba0d543ae401f807e35dc12e80051c7a01dc735815b00e2007c1f58e6f1cba08441e3407180ee00fc1e182a912223f54038406d87e20fb41fa8e6b1cba0f3c738401b80ee042401f8b4700da3f54001807307e20fb41fa801b078604c40ae4073800601b45a38109007e0014087807300ea0fac000859880eb199c1e1886080e701b45a3845900020e32012c0770456256c0398d6f1c66009403a80050522031c0db808280eb38cc01f83f107ea0f0c72a8293018d01ce1cb803680df0b9417083bb00dd01c6458884b009e255a028c83d21ca218a017c39b120201c2003c5d7049e199c13780f300ea0bc40398efd07ee0dd40318059000e06a4028814e800f09bc236808d000e1174017831f02ca091c20883bd10b60c9443c4073849e199c137807d018a22dc079812102523d748638073000d01f6127826f06e2090a03ac66704de0bdc0c181b907ed005603b807d00fe00541ba8075006e0e841cb8e4f07de1ffa03ac039168d00561ba803700ea0e941f7801480ff01fc03b40838bbe39541f78e4e80ff00041ba816b1496065a03ec077007e0dd4001807f13aa03340e883ef00f901fe03b803f06ea01fc2d481550002065a03fc03f00b20dc4001837507de39ac03f8471019a22b40488e4900060fac0578e5d07f614a203fc003007e01f67358471017e25e203bc037007e30dc1d0839709ce30cc61683ef07ca2d1c5a68c39185e054c00280090bb6223c602405f825a013200cc59d0031016e42b89ff00021ae2016c1070059014601f844e809b022c132403b807e1ea2017c259028900b60c880bc805700fc0be4029807e))) (q (q (ReplayFast.packedGroup 4 0xc76880050b0a004c00f803f037614f452284bb14fe303c0508032800f007c0028013024e0484000837102d615642068197001e001c1ce400f800a004c0048003007e00bc2c2800f074a0e5c65b4005800a00fc004800311dd0016002801f00320b140018021068610f4474801f058a00841a1843d002605640e240218032007c162805b0002065c013802101fa004c001816b007616541e2802502e2050c0448947030e0a7c5124025803e0b1400c805b0002065c0138021037a0cc435f86a102760092013c01f058a006402d8001032e004c0018a59087a05ac010859511d2056422b40218002008404c8a1e8043007c00c805b037a0b141988001004200fc81d8535005a05c431a802b0112009c5688137006100ae00c80010042007c02d82c50012000c22d8ac9005600c635f86b70d8e06f41998a17144a27ac0598093218a06244dd80f505da276a016c01f0032016c0de82c50662000c884802d02860222016c6bf0d42006400f805b058a3c1c4dd82ed0049008602d80210c6618c45154021803e006402d82c5000600840e180e71f5200ac43489eb02a21afc350802505da26ec18b809e8057296421e88e88043007c00c805b00260b1400b8089068e1afc350802105da009478380010aa605c2012c86912f2265c4ed91490002) (ReplayFast.packedGroup 3 0xbb4009800b06ee3b7c00a400b8006007c003800905e60b1400780cb00ad0026004800500160004315400b803e0bec001803f0af22a2c0768233044a068a004c007003e0bbc26f8637002600ec1bb833b0436002a003c01f000e004417e4007800e032c001800900c6050c0a74009802603e400d800c800f003400980070012214400a4009800e004c2ac801d0002004c00f870506ee008400480250032053425d8a448033004c00f801903f6237a00cc21102d2081425d8c1e80130084002801306ee15640cb87050012161401280191a5e0a5c6c8402580260ddc01d800907da0fc41b682e70899008604088448033)) (q (ReplayFast.packedGroup 2 0x2c02d80050286008c00b808901a60c9c0148a2f1436277c43683310466024c35f8999042e1a840f38238800b007c004800b00b60004006800705da0bcc0028013058a0dc40b581970e8a406c03380db0a5206f407a83310d861afc35986a1056205ca005c0090002007c00382f3032e003400f80070012) (ReplayFast.packedGroup 0 0x6801f000e002417682f300260b14001803f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24423 : (runProg 6 (evenMask 217) (s24423,get4 s24423 0) p24423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h82 h84 h86 h88 h94 h98 h100 h104 h106 h108 h112 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u86 Z1212 86) 88) 120)
  have u96 := (R u120 (R u88 (R u86 Z1223 86) 88) 120)
  have u72 := (R u120 (R u88 (R u86 Z1224 86) 88) 120)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,(R (R Z5723 u96 96) u102 102),Z972,Z972⟩,⟨Z2198,(R Z6748 u82 82),Z2198,Z2198⟩,⟨(R u63 Z3238 63),(R Z7463 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4900 u72 72) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1297,Z6028,Z1297,Z1297⟩,⟨(R u49 Z2517 49),Z6917,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3467,(R Z7710 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5091 u87 87) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R Z6232 u82 82),Z1452,Z1452⟩,⟨(R u63 Z2826 63),Z7105,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3727⟩,⟨⟨(R Z722 u94 94),(R Z5290 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1894,Z6588,Z1894,Z1894⟩,⟨Z3079,(R (R Z7244 u82 82) u94 94),Z3079,Z3079⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4756 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),(R Z5805 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2300,(R Z6782 u94 94),Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z7622,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4933 u84 84) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1330,(R Z6083 u108 108),Z1330,Z1330⟩,⟨(R u49 Z2550 49),Z6979,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R Z7788 u108 108),Z3536,Z3536⟩⟩,⟨⟨Z599,Z5137,Z599,Z599⟩,⟨Z1510,(R Z6276 u108 108),Z1510,Z1510⟩,⟨(R u113 Z2940 113),(R Z7125 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3767⟩,⟨⟨(R u79 Z751 79),Z5520,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1938 40),(R Z6654 u108 108),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z3115,(R Z7287 u82 82),Z3115,Z3115⟩,(R Z4147 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4809 u72 72) u87 87) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R Z5864 u112 112),Z1235,Z1235⟩,⟨Z2351,(R (R Z6834 u94 94) u108 108),Z2351,Z2351⟩,⟨Z3324,Z7654,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),(R Z5006 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,Z6136,Z1392,Z1392⟩,⟨Z2656,(R Z7030 u108 108),Z2656,Z2656⟩,⟨Z3615,(R Z7844 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z645 79),Z5186,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z6416,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2986 u42 42),Z7168,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3817⟩,⟨⟨(R u15 Z768 15),(R Z5562 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z6682 u108 108),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u127 Z3153 127),(R Z7338 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4858 u72 72) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1277,(R Z5988 u94 94),Z1277,Z1277⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨Z3395,(R Z7678 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u106 Z492 106),(R Z5047 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1409,(R Z6170 u82 82),Z1409,Z1409⟩,⟨(R u113 Z2732 113),(R Z7052 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3689⟩,⟨⟨Z693,(R (R Z5249 u84 84) u102 102),Z693,Z693⟩,⟨(R u100 Z1797 100),(R Z6511 u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z3018,(R (R Z7216 u82 82) u94 94),Z3018,Z3018⟩,Z3874⟩,⟨⟨Z888,(R (R Z5654 u96 96) u102 102),Z888,Z888⟩,⟨Z2125,(R Z6714 u82 82),Z2125,Z2125⟩,⟨Z3199,(R Z7390 u108 108),Z3199,Z3199⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4706,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z979,(R (R Z5739 u96 96) u112 112),Z979,Z979⟩,⟨(R Z2237 u108 108),(R (R Z6759 u82 82) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7482 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4910 u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1301,(R Z6036 u82 82),Z1301,Z1301⟩,⟨(R u113 Z2530 113),Z6924,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7720 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z562,(R Z5104 u96 96),Z562,Z562⟩,⟨Z1471,Z6244,Z1471,Z1471⟩,⟨(R u127 Z2846 127),Z7110,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩,⟨⟨(R u15 Z730 15),(R Z5306 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1917,Z6596,Z1917,Z1917⟩,⟨Z3087,(R (R Z7260 u82 82) u108 108),Z3087,Z3087⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4766 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1075 u87 87),(R Z5810 u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2329,(R Z6818 u94 94),Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z7629,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4968 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6092,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2597 49),(R Z6988 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3559,Z7796,Z3559,Z3559⟩⟩,⟨⟨Z608,(R Z5147 u96 96),Z608,Z608⟩,⟨Z1519,Z6283,Z1519,Z1519⟩,⟨(R u113 Z2952 113),Z7143,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩,⟨⟨(R u79 Z755 79),Z5526,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z6660,Z1977,Z1977⟩,⟨(R Z3121 u108 108),(R Z7292 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4170⟩⟩,⟨⟨⟨Z141,(R Z4824 u72 72),Z141,Z141⟩,⟨Z1256,Z5890,Z1256,Z1256⟩,⟨Z2358,(R Z6838 u94 94),Z2358,Z2358⟩,⟨Z3351,Z7658,Z3351,Z3351⟩⟩,⟨⟨Z459,(R Z5021 u102 102),Z459,Z459⟩,⟨Z1396,(R Z6150 u108 108),Z1396,Z1396⟩,⟨(R (R Z2670 u36 36) u56 56),Z7035,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3619,(R Z7848 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5213 u84 84) u87 87) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6440,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2990 u42 42),Z7172,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3843⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5577 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2104 u42 42),(R Z6687 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3164 127),Z7342,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4406 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4872 u72 72) u102 102) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1285,Z6007,Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6896 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3415,Z7682,Z3415,Z3415⟩⟩,⟨⟨(R u106 Z501 106),(R Z5053 u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1413,(R Z6188 u82 82),Z1413,Z1413⟩,⟨(R u113 Z2744 113),(R Z7063 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3694⟩,⟨⟨Z697,(R (R Z5260 u84 84) u96 96),Z697,Z697⟩,⟨(R u100 Z1801 100),(R Z6519 u94 94),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z3045 127),(R Z7225 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3880⟩,⟨⟨Z923,(R Z5674 u102 102),Z923,Z923⟩,⟨(R u106 Z2169 106),(R Z6726 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3203,Z7394,Z3203,Z3203⟩,(R (R Z4538 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4737 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R Z5752 u96 96),Z986,Z986⟩,⟨Z2248,(R Z6763 u82 82),Z2248,Z2248⟩,⟨(R u127 Z3252 127),Z7577,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4919,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,Z6054,Z1305,Z1305⟩,⟨(R u113 Z2536 113),Z6931,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R (R Z7726 u94 94) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z581,Z5114,Z581,Z581⟩,⟨(R Z1496 u94 94),(R Z6252 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7115,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,Z3745⟩,⟨⟨(R u79 Z743 79),(R Z5430 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6610 u108 108),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z3094,(R Z7269 u82 82),Z3094,Z3094⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4775 u72 72) u84 84) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5824 u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2339,(R Z6824 u108 108),Z2339,Z2339⟩,⟨(R u63 Z3271 63),(R Z7634 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4978,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1366,Z6100,Z1366,Z1366⟩,⟨(R u113 Z2624 113),(R Z7004 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R Z7811 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z5161 u102 102) u112 112),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1553,Z6292,Z1553,Z1553⟩,⟨(R u113 Z2958 113),Z7151,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3797⟩,⟨⟨(R u15 Z760 15),(R (R Z5538 u96 96) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2025 u104 104),Z6671,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3125 63),Z7305,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4845 u72 72) u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1261,Z5956,Z1261,Z1261⟩,⟨Z2368,(R Z6875 u108 108),Z2368,Z2368⟩,⟨Z3357,Z7664,Z3357,Z3357⟩⟩,⟨⟨(R Z482 u42 42),(R Z5027 u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1401,Z6156,Z1401,Z1401⟩,⟨(R u120 (R u100 Z2679 100) 120),(R Z7041 u82 82),(R u120 (R u100 Z2679 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,Z3645⟩,⟨⟨(R u79 Z660 79),(R (R Z5226 u84 84) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1782,Z6460,Z1782,Z1782⟩,⟨(R u106 Z2997 106),(R Z7180 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5587 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2109,Z6699,Z2109,Z2109⟩,⟨Z3177,(R Z7349 u94 94),Z3177,Z3177⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4881 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1289,(R Z6012 u108 108),Z1289,Z1289⟩,⟨(R u40 Z2465 40),Z6900,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3434,Z7687,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5062 u84 84) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,(R Z6212 u82 82),Z1430,Z1430⟩,⟨(R (R Z2775 u22 22) u56 56),Z7070,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3703⟩,⟨⟨Z708,(R (R Z5267 u84 84) u96 96),Z708,Z708⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z6532 u94 94),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u127 Z3056 127),(R (R Z7233 u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3927⟩,⟨⟨Z934,(R Z5694 u112 112),Z934,Z934⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6731 u82 82),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R Z3227 u94 94),Z7422,(R Z3227 u94 94),(R Z3227 u94 94)⟩,(R Z4590 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4747 u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,(R Z5794 u102 102),Z1037,Z1037⟩,⟨(R (R Z2263 u36 36) u42 42),Z6775,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3256 127),(R Z7586 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4926 u84 84) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1314,Z6072,Z1314,Z1314⟩,⟨(R u49 Z2543 49),Z6974,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R Z7730 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z590,(R Z5127 u96 96),Z590,Z590⟩,⟨Z1503,Z6264,Z1503,Z1503⟩,⟨Z2912,(R Z7120 u94 94),Z2912,Z2912⟩,Z3760⟩,⟨⟨(R u79 Z747 79),(R (R Z5480 u87 87) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1928 40),Z6620,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3101,(R (R Z7283 u82 82) u108 108),Z3101,Z3101⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4782 u72 72) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1150 u24 24),(R Z5853 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2345,Z6828,Z2345,Z2345⟩,⟨Z3317,(R Z7639 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),(R Z4991 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z6120,Z1376,Z1376⟩,⟨(R u113 Z2635 113),Z7024,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,Z7816,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z620 15),Z5178,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6336,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2969,(R Z7163 u108 108),Z2969,Z2969⟩,Z3811⟩,⟨⟨(R u15 Z764 15),(R Z5554 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z2034 40),(R Z6676 u108 108),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3137 63),Z7328,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4851 u72 72) u96 96),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1267,Z5966,Z1267,Z1267⟩,⟨(R u106 Z2381 106),Z6881,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3376,Z7674,Z3376,Z3376⟩⟩,⟨⟨Z486,Z5034,Z486,Z486⟩,⟨Z1405,Z6164,Z1405,Z1405⟩,⟨(R u49 Z2706 49),(R (R Z7048 u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩,⟨⟨Z689,(R (R Z5236 u84 84) u96 96),Z689,Z689⟩,⟨(R Z1787 u36 36),Z6480,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3004,(R Z7186 u82 82),Z3004,Z3004⟩,Z3863⟩,⟨⟨Z879,(R Z5617 u102 102),Z879,Z879⟩,⟨(R u106 Z2115 106),Z6707,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3194,Z7373,Z3194,Z3194⟩,Z4466⟩⟩,⟨⟨⟨Z244,(R Z4893 u72 72),Z244,Z244⟩,⟨Z1293,Z6020,Z1293,Z1293⟩,⟨(R u49 Z2511 49),(R (R Z6912 u82 82) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7706 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5069 u84 84) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1443 u96 96),(R Z6219 u82 82),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2779 u22 22) u56 56),Z7095,(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,Z3722⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5281 u84 84) u102 102) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨(R u127 Z3063 127),(R Z7237 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R Z5717 u96 96) u102 102),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2189,(R Z6743 u108 108),Z2189,Z2189⟩,⟨(R u63 Z3233 63),(R (R Z7439 u94 94) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4614 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4678 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R (R Z5724 u96 96) u102 102),Z973,Z973⟩,⟨Z2212,(R Z6751 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3239 63),Z7465,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4903 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1298,Z6031,Z1298,Z1298⟩,⟨(R u49 Z2518 49),Z6919,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R Z7711 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5093 u87 87) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1454,Z6234,Z1454,Z1454⟩,⟨(R u127 (R u120 Z2834 120) 127),Z7106,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3729⟩,⟨⟨(R Z723 u94 94),(R (R Z5299 u84 84) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1896,Z6591,Z1896,Z1896⟩,⟨Z3082,(R (R Z7245 u82 82) u94 94),Z3082,Z3082⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4757 u72 72) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),(R Z5806 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2318,(R Z6807 u94 94),Z2318,Z2318⟩,⟨(R u127 Z3261 127),(R Z7623 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4935 u84 84),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z6084 u108 108),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2594,Z6980,Z2594,Z2594⟩,⟨Z3543,(R Z7789 u108 108),Z3543,Z3543⟩⟩,⟨⟨Z602,(R (R Z5139 u96 96) u102 102),Z602,Z602⟩,⟨Z1512,Z6278,Z1512,Z1512⟩,⟨(R u113 Z2943 113),(R Z7126 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3769⟩,⟨⟨(R u79 Z752 79),(R Z5521 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1939 40),(R Z6655 u108 108),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z3118 u108 108),(R Z7289 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4153 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4815 u72 72) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,(R Z5865 u112 112),Z1236,Z1236⟩,⟨Z2352,(R Z6835 u94 94),Z2352,Z2352⟩,⟨Z3325,(R Z7655 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5008 u96 96) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,Z6140,Z1393,Z1393⟩,⟨Z2662,Z7031,Z2662,Z2662⟩,⟨Z3616,(R Z7845 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z646 79),(R Z5188 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z6428,Z1629,Z1629⟩,⟨Z2987,Z7169,Z2987,Z2987⟩,Z3823⟩,⟨⟨(R u79 Z785 79),Z5565,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u40 (R Z2053 u36 36) 40) u56 56),(R Z6683 u108 108),(R (R u40 (R Z2053 u36 36) 40) u56 56),(R (R u40 (R Z2053 u36 36) 40) u56 56)⟩,⟨(R u127 Z3154 127),Z7339,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4868 u72 72) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1280,Z5994,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6890 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,(R Z7679 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u106 Z495 106),Z5049,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1410,(R Z6172 u82 82),Z1410,Z1410⟩,⟨(R u113 Z2738 113),Z7053,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3690⟩,⟨⟨Z694,(R (R Z5254 u84 84) u112 112),Z694,Z694⟩,⟨(R u100 Z1798 100),(R (R Z6514 u94 94) u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z3024 63),(R (R Z7222 u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3875⟩,⟨⟨(R Z889 u22 22),(R (R Z5659 u96 96) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2135 u97 97),Z6715,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3200,(R Z7391 u108 108),Z3200,Z3200⟩,(R (R Z4518 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4714 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z5741 u96 96),Z980,Z980⟩,⟨(R Z2238 u108 108),(R Z6760 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),Z7486,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4912 u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1302,Z6038,Z1302,Z1302⟩,⟨(R u113 Z2531 113),(R Z6927 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7723 u94 94) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z565,(R Z5106 u102 102),Z565,Z565⟩,⟨Z1492,Z6246,Z1492,Z1492⟩,⟨(R u127 Z2849 127),Z7112,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3739⟩,⟨⟨(R u15 Z732 15),(R (R Z5308 u84 84) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6599,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z3088,(R Z7261 u82 82),Z3088,Z3088⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4767 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5812 u102 102) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2330,Z6820,Z2330,Z2330⟩,⟨(R u63 Z3267 63),Z7630,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4970 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z6094,Z1341,Z1341⟩,⟨(R u49 Z2598 49),(R Z6989 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,Z7805,Z3560,Z3560⟩⟩,⟨⟨(R Z613 u108 108),(R Z5157 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1521 u22 22),Z6286,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2953 113),Z7144,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3793⟩,⟨⟨(R u79 Z757 79),(R Z5528 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1978 40),Z6663,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3122 u108 108),(R Z7296 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨Z147,(R Z4825 u72 72),Z147,Z147⟩,⟨Z1257,Z5891,Z1257,Z1257⟩,⟨Z2362,(R Z6858 u108 108),Z2362,Z2362⟩,⟨Z3352,Z7659,Z3352,Z3352⟩⟩,⟨⟨Z476,(R Z5023 u102 102),Z476,Z476⟩,⟨Z1398,(R Z6151 u108 108),Z1398,Z1398⟩,⟨(R Z2671 u36 36),Z7036,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3620,Z7850,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z657 79),(R Z5222 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6446,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2991 u42 42),(R Z7173 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5580,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2105 u42 42),(R Z6688 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3165 127),(R Z7344 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4874 u72 72) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,Z6008,Z1286,Z1286⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6897,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,Z7683,Z3417,Z3417⟩⟩,⟨⟨(R u106 Z504 106),Z5056,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1414,(R (R Z6192 u82 82) u94 94),Z1414,Z1414⟩,⟨(R u113 Z2745 113),Z7064,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩,⟨⟨Z702,(R (R Z5262 u84 84) u96 96),Z702,Z702⟩,⟨Z1808,(R Z6520 u94 94),Z1808,Z1808⟩,⟨(R u127 Z3049 127),(R Z7226 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3881⟩,⟨⟨Z924,(R (R Z5676 u102 102) u112 112),Z924,Z924⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6727,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3224,Z7395,Z3224,Z3224⟩,(R Z4546 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4740 u72 72) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R Z5790 u102 102),Z990,Z990⟩,⟨Z2249,Z6767,Z2249,Z2249⟩,⟨(R u127 Z3253 127),(R Z7580 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4920,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1306,Z6067,Z1306,Z1306⟩,⟨(R u113 Z2538 113),Z6970,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3508,(R Z7727 u94 94),Z3508,Z3508⟩⟩,⟨⟨Z585,Z5115,Z585,Z585⟩,⟨(R Z1497 u94 94),Z6258,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7116,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,Z3747⟩,⟨⟨(R u79 Z744 79),(R (R Z5463 u87 87) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1923 u97 97),(R Z6611 u108 108),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3095,(R (R Z7278 u82 82) u108 108),Z3095,Z3095⟩,(R Z4106 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4776 u72 72) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5826,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2342,Z6825,Z2342,Z2342⟩,⟨(R u63 Z3274 63),(R Z7635 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4980 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R Z6104 u82 82),Z1369,Z1369⟩,⟨(R u113 Z2632 113),(R Z7011 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,Z7812,Z3575,Z3575⟩⟩,⟨⟨(R Z617 u108 108),(R Z5163 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6316,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2961,Z7160,Z2961,Z2961⟩,Z3799⟩,⟨⟨(R u15 Z761 15),(R Z5541 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2027 u104 104),Z6672,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3126 63),Z7306,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4847 u72 72),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1262,Z5960,Z1262,Z1262⟩,⟨(R Z2369 u42 42),(R Z6876 u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3359,Z7665,Z3359,Z3359⟩⟩,⟨⟨(R Z483 u42 42),(R Z5028 u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1402,Z6159,Z1402,Z1402⟩,⟨(R u100 Z2681 100),(R (R Z7042 u82 82) u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3647⟩,⟨⟨Z671,(R Z5229 u84 84),Z671,Z671⟩,⟨Z1783,Z6472,Z1783,Z1783⟩,⟨Z2998,(R (R Z7183 u82 82) u108 108),Z2998,Z2998⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5599 u96 96) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2110 106),Z6700,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3183,(R Z7350 u94 94),Z3183,Z3183⟩,(R Z4434 u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4882 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1290,Z6015,Z1290,Z1290⟩,⟨Z2477,(R Z6901 u82 82),Z2477,Z2477⟩,⟨Z3437,(R Z7697 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5064 u84 84) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1436,(R (R Z6214 u82 82) u108 108),Z1436,Z1436⟩,⟨(R (R Z2776 u22 22) u56 56),(R Z7071 u94 94),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3704⟩,⟨⟨Z710,(R (R Z5277 u84 84) u102 102),Z710,Z710⟩,⟨(R u100 Z1854 100),Z6571,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z3057 127),(R Z7234 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3939 u102 102)⟩,⟨⟨Z935,Z5701,Z935,Z935⟩,⟨(R u106 Z2181 106),Z6735,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3228 u94 94),Z7426,(R Z3228 u94 94),(R Z3228 u94 94)⟩,(R Z4598 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4749 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R Z5795 u102 102),Z1038,Z1038⟩,⟨(R (R Z2264 u36 36) u42 42),Z6776,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3257 127),(R Z7587 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4928 u84 84) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1317,Z6079,Z1317,Z1317⟩,⟨(R u49 Z2545 49),Z6976,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3521,(R Z7731 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z591,(R Z5129 u102 102),Z591,Z591⟩,⟨Z1504,Z6270,Z1504,Z1504⟩,⟨(R u49 Z2920 49),(R Z7122 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3762⟩,⟨⟨(R u79 Z748 79),(R (R Z5484 u87 87) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,Z6624,Z1932,Z1932⟩,⟨Z3106,(R (R Z7284 u82 82) u108 108),Z3106,Z3106⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4783 u72 72) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1151 u24 24),Z5855,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2347,(R Z6830 u94 94),Z2347,Z2347⟩,⟨Z3318,(R Z7640 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z441 65),Z5001,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z6124,Z1388,Z1388⟩,⟨(R u113 Z2636 113),(R Z7027 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,Z7817,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z621 15),(R Z5179 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6348,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2978,(R Z7164 u108 108),Z2978,Z2978⟩,Z3813⟩,⟨⟨(R u15 Z765 15),(R (R Z5555 u102 102) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2039 40),(R Z6678 u108 108),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3140 63),Z7330,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),(R (R Z4853 u72 72) u96 96),(R (R (R Z188 u66 66) u72 72) u84 84),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨Z1268,Z5968,Z1268,Z1268⟩,⟨Z2384,Z6882,Z2384,Z2384⟩,⟨Z3378,Z7675,Z3378,Z3378⟩⟩,⟨⟨Z488,(R Z5043 u112 112),Z488,Z488⟩,⟨Z1406,Z6166,Z1406,Z1406⟩,⟨(R u49 Z2707 49),(R Z7049 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3663⟩,⟨⟨Z690,(R (R Z5238 u84 84) u102 102),Z690,Z690⟩,⟨(R Z1788 u36 36),Z6482,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u106 Z3007 106),(R Z7187 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3864⟩,⟨⟨(R Z885 u22 22),(R (R Z5621 u102 102) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z2116 106),Z6708,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3195,Z7375,Z3195,Z3195⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z4894 u72 72) u112 112),Z247,Z247⟩,⟨Z1294,Z6022,Z1294,Z1294⟩,⟨(R u49 Z2514 49),(R Z6913 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R (R Z7707 u94 94) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z544 79),(R Z5071 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6220 u82 82),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u120 (R u86 Z2783 86) 120),(R Z7096 u94 94),(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩,Z3724⟩,⟨⟨Z719,(R (R Z5283 u84 84) u102 102),Z719,Z719⟩,⟨Z1873,(R Z6583 u108 108),Z1873,Z1873⟩,⟨Z3068,(R (R Z7239 u82 82) u94 94),Z3068,Z3068⟩,(R Z3994 u72 72)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5719 u96 96) u102 102),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2191,Z6744,Z2191,Z2191⟩,⟨(R u63 Z3234 63),(R Z7440 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4618 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R (R Z5728 u96 96) u112 112),Z974,Z974⟩,⟨Z2214,(R Z6752 u82 82),Z2214,Z2214⟩,⟨(R u63 Z3241 63),(R Z7480 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4904 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1299,Z6032,Z1299,Z1299⟩,⟨(R u49 Z2522 49),Z6920,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3489,(R (R Z7718 u94 94) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z556 79),Z5102,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1456,Z6236,Z1456,Z1456⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7107 u94 94),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3732⟩,⟨⟨(R u15 Z726 15),(R Z5301 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,Z6592,Z1911,Z1911⟩,⟨Z3085,(R (R Z7246 u82 82) u94 94),Z3085,Z3085⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4759 u72 72) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1059 86),(R (R Z5807 u102 102) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2319,Z6816,Z2319,Z2319⟩,⟨(R u127 Z3263 127),(R Z7625 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4936 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6087,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2595 49),Z6981,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3553,(R Z7790 u108 108),Z3553,Z3553⟩⟩,⟨⟨Z603,(R (R Z5144 u96 96) u112 112),Z603,Z603⟩,⟨Z1513,Z6280,Z1513,Z1513⟩,⟨(R u113 Z2946 113),(R Z7127 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3771⟩,⟨⟨(R u79 Z753 79),(R Z5523 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1940 40),(R Z6656 u108 108),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z3119,(R Z7290 u82 82),Z3119,Z3119⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4817 u72 72) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1241,Z5868,Z1241,Z1241⟩,⟨Z2356,(R Z6836 u94 94),Z2356,Z2356⟩,⟨Z3326,Z7656,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),(R Z5010 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z6147,Z1394,Z1394⟩,⟨(R (R Z2668 u36 36) u56 56),Z7032,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3617,(R Z7846 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z647 79),(R Z5189 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),(R Z6430 u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2988 u42 42),Z7170,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3830⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R Z5573 u112 112),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z2083,(R Z6684 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3162 127),Z7340,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4870 u72 72) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1282,Z5996,Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6892,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,(R Z7680 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z497,Z5050,Z497,Z497⟩,⟨Z1411,(R Z6184 u82 82),Z1411,Z1411⟩,⟨(R u113 Z2739 113),Z7056,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3691⟩,⟨⟨Z695,(R Z5257 u84 84),Z695,Z695⟩,⟨(R u100 Z1799 100),(R (R Z6515 u94 94) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z3025 63),(R Z7223 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3878⟩,⟨⟨Z917,(R Z5661 u96 96),Z917,Z917⟩,⟨(R u106 (R u98 Z2167 98) 106),Z6719,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3201,Z7392,Z3201,Z3201⟩,(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4718 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z984,(R (R Z5748 u96 96) u112 112),Z984,Z984⟩,⟨(R Z2240 u108 108),(R Z6761 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),(R Z7567 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z4916,(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1303,Z6040,Z1303,Z1303⟩,⟨(R u113 Z2533 113),Z6928,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R (R Z7724 u94 94) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z579,Z5110,Z579,Z579⟩,⟨(R Z1494 u94 94),Z6248,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u120 (R u88 Z2889 88) 120),(R Z7113 u108 108),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,Z3741⟩,⟨⟨(R u15 Z741 15),(R (R Z5309 u84 84) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6600,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z3091,(R Z7263 u82 82),Z3091,Z3091⟩,Z4070⟩⟩,⟨⟨⟨Z88,(R (R Z4770 u72 72) u84 84),Z88,Z88⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5813 u102 102) u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2331,Z6821,Z2331,Z2331⟩,⟨(R u63 Z3268 63),Z7631,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4973,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1343,Z6096,Z1343,Z1343⟩,⟨(R u49 Z2610 49),(R Z6990 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R Z7809 u108 108),Z3561,Z3561⟩⟩,⟨⟨(R Z614 u108 108),(R Z5159 u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1522 u22 22),Z6288,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2955 113),(R Z7147 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3794⟩,⟨⟨Z758,Z5531,Z758,Z758⟩,⟨(R u40 Z1983 40),Z6664,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z3123 u108 108),Z7299,(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4186⟩⟩,⟨⟨⟨Z153,(R (R Z4829 u72 72) u102 102),Z153,Z153⟩,⟨Z1259,(R Z5935 u108 108),Z1259,Z1259⟩,⟨Z2363,Z6860,Z2363,Z2363⟩,⟨Z3353,(R Z7662 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z480,(R Z5024 u102 102),Z480,Z480⟩,⟨Z1399,(R Z6152 u108 108),Z1399,Z1399⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7037 u82 82),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3642,Z7852,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z658 79),(R Z5223 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6447,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u106 Z2994 106),(R Z7176 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5582 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2107 u42 42),Z6692,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3166 127),(R Z7345 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4419⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4875 u72 72) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R Z6010 u108 108),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6898,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,Z7684,Z3418,Z3418⟩⟩,⟨⟨(R Z506 u66 66),(R Z5059 u84 84),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1423,(R Z6200 u82 82),Z1423,Z1423⟩,⟨Z2750,Z7066,Z2750,Z2750⟩,Z3699⟩,⟨⟨Z704,(R (R (R Z5264 u84 84) u96 96) u112 112),Z704,Z704⟩,⟨(R Z1817 u97 97),(R Z6524 u94 94),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z3050 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3882⟩,⟨⟨Z925,(R Z5678 u102 102),Z925,Z925⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6728,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R Z3225 u94 94),Z7396,(R Z3225 u94 94),(R Z3225 u94 94)⟩,(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4742 u72 72) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),(R Z5791 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2252,(R Z6768 u94 94),Z2252,Z2252⟩,⟨(R u127 Z3254 127),(R Z7584 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4923 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1307,Z6068,Z1307,Z1307⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z6971 u94 94),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨Z3510,(R Z7728 u94 94),Z3510,Z3510⟩⟩,⟨⟨Z588,(R Z5116 u96 96),Z588,Z588⟩,⟨Z1499,Z6260,Z1499,Z1499⟩,⟨(R u120 (R u88 Z2903 88) 120),Z7117,(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩,Z3756⟩,⟨⟨(R u79 Z745 79),(R (R Z5473 u87 87) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1926 40),(R Z6612 u108 108),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z3096,(R Z7281 u82 82),Z3096,Z3096⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4778 u72 72) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R Z5828 u112 112),Z1141,Z1141⟩,⟨Z2343,Z6826,Z2343,Z2343⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7637 u94 94),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4982 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z6106,Z1371,Z1371⟩,⟨(R u113 Z2633 113),Z7012,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,Z7813,Z3578,Z3578⟩⟩,⟨⟨Z618,(R Z5164 u102 102),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6330 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2965,Z7161,Z2965,Z2965⟩,Z3800⟩,⟨⟨(R u15 Z762 15),(R Z5551 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2028 u104 104),(R Z6674 u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3127 63),(R Z7321 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4218 u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4848 u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1264,(R Z5962 u82 82),Z1264,Z1264⟩,⟨(R Z2373 u42 42),(R Z6877 u108 108),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3372,Z7666,Z3372,Z3372⟩⟩,⟨⟨(R Z484 u42 42),Z5030,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1403,Z6160,Z1403,Z1403⟩,⟨(R u120 (R u100 Z2690 100) 120),(R Z7044 u82 82),(R u120 (R u100 Z2690 100) 120),(R u120 (R u100 Z2690 100) 120)⟩,Z3649⟩,⟨⟨Z676,(R (R Z5231 u84 84) u112 112),Z676,Z676⟩,⟨Z1785,(R Z6474 u108 108),Z1785,Z1785⟩,⟨(R u106 Z3001 106),(R Z7184 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2112 106),Z6704,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3190,(R Z7351 u94 94),Z3190,Z3190⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4890 u72 72) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1291,Z6016,Z1291,Z1291⟩,⟨(R u49 Z2509 49),(R Z6905 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R (R Z7700 u94 94) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z531 15),(R Z5067 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z6215 u82 82) u108 108),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R (R Z2777 u22 22) u56 56),Z7079,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,Z3706⟩,⟨⟨Z712,(R (R Z5279 u84 84) u102 102),Z712,Z712⟩,⟨(R u100 (R u98 Z1860 98) 100),Z6572,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R u127 Z3061 127),(R Z7235 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3974 u72 72)⟩,⟨⟨Z941,(R Z5704 u112 112),Z941,Z941⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6736,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R Z3229 u94 94),(R Z7429 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩,(R Z4602 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4751 u72 72) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R Z5802 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6777,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3258 127),Z7604,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4929 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1318,Z6080,Z1318,Z1318⟩,⟨(R u49 Z2546 49),(R Z6977 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3522,(R Z7732 u94 94),Z3522,Z3522⟩⟩,⟨⟨Z593,(R Z5134 u112 112),Z593,Z593⟩,⟨Z1506,Z6272,Z1506,Z1506⟩,⟨(R u49 Z2921 49),(R (R Z7123 u94 94) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩,⟨⟨(R u79 Z749 79),Z5509,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1933,Z6627,Z1933,Z1933⟩,⟨Z3110,(R (R Z7285 u82 82) u108 108),Z3110,Z3110⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4804 u72 72) u87 87) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z5859 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,(R Z6831 u94 94),Z2348,Z2348⟩,⟨Z3320,(R Z7641 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5003 u96 96) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R Z6128 u94 94),Z1389,Z1389⟩,⟨Z2645,(R Z7028 u108 108),Z2645,Z2645⟩,⟨Z3613,Z7840,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z622 15),(R Z5183 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6402,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2980,(R Z7165 u108 108),Z2980,Z2980⟩,Z3814⟩,⟨⟨(R u15 Z766 15),(R Z5557 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2045 40),(R Z6679 u108 108),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u127 Z3151 127),Z7331,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4334 u87 87) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4855 u72 72) u96 96) u112 112),Z194,Z194⟩,⟨Z1271,Z5982,Z1271,Z1271⟩,⟨(R u106 Z2393 106),(R Z6884 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3380,Z7676,Z3380,Z3380⟩⟩,⟨⟨(R u106 Z489 106),Z5045,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1407,Z6167,Z1407,Z1407⟩,⟨(R u49 Z2719 49),(R Z7050 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨Z691,(R Z5245 u84 84),Z691,Z691⟩,⟨(R Z1789 u36 36),Z6490,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u106 Z3010 106),(R Z7198 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3866⟩,⟨⟨(R Z886 u22 22),(R Z5623 u102 102),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u106 Z2119 106),Z6711,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3196,(R Z7383 u108 108),Z3196,Z3196⟩,(R Z4478 u102 102)⟩⟩,⟨⟨⟨Z249,(R Z4897 u72 72),Z249,Z249⟩,⟨Z1295,Z6023,Z1295,Z1295⟩,⟨(R u49 Z2515 49),(R Z6914 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z7708 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z545 79),(R Z5072 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z6222 u82 82),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u120 (R u86 Z2794 86) 120),(R Z7102 u108 108),(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩,Z3725⟩,⟨⟨(R Z720 u94 94),(R (R Z5284 u84 84) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1892,(R Z6584 u108 108),Z1892,Z1892⟩,⟨Z3071,(R (R Z7242 u82 82) u94 94),Z3071,Z3071⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z967 u84 84),(R (R Z5720 u96 96) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2193,Z6745,Z2193,Z2193⟩,⟨(R u63 Z3235 63),(R Z7441 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4694 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z978,(R Z5730 u96 96),Z978,Z978⟩,⟨(R Z2236 u108 108),(R (R Z6753 u82 82) u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),(R Z7481 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4909,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1300,(R Z6034 u82 82),Z1300,Z1300⟩,⟨(R u49 Z2524 49),(R Z6921 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R Z7719 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z557 79),Z5103,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z6242,Z1470,Z1470⟩,⟨(R u127 (R u120 Z2840 120) 127),Z7109,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3733⟩,⟨⟨(R u15 Z727 15),(R (R Z5303 u84 84) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z6595,Z1912,Z1912⟩,⟨Z3086,(R (R Z7247 u82 82) u94 94),Z3086,Z3086⟩,(R (R Z4034 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4764 u72 72) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1069,(R Z5809 u102 102),Z1069,Z1069⟩,⟨Z2321,Z6817,Z2321,Z2321⟩,⟨Z3264,(R Z7626 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z406,Z4966,Z406,Z406⟩,⟨(R (R Z1339 u82 82) u94 94),Z6088,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2596 49),(R (R Z6987 u94 94) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3557,Z7794,Z3557,Z3557⟩⟩,⟨⟨Z605,(R Z5146 u96 96),Z605,Z605⟩,⟨Z1516,Z6282,Z1516,Z1516⟩,⟨(R u113 Z2947 113),(R Z7140 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3773⟩,⟨⟨(R u79 Z754 79),Z5524,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1944,Z6659,Z1944,Z1944⟩,⟨(R Z3120 u108 108),(R Z7291 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z4822 u72 72) u112 112),Z139,Z139⟩,⟨Z1248,(R Z5871 u112 112),Z1248,Z1248⟩,⟨Z2357,(R Z6837 u94 94),Z2357,Z2357⟩,⟨Z3327,Z7657,Z3327,Z3327⟩⟩,⟨⟨Z455,(R Z5011 u96 96),Z455,Z455⟩,⟨Z1395,Z6148,Z1395,Z1395⟩,⟨(R Z2669 u56 56),Z7034,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3618,(R Z7847 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z648 79),Z5192,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z6436,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2989 u42 42),Z7171,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3842⟩,⟨⟨Z811,Z5576,Z811,Z811⟩,⟨Z2096,(R Z6686 u108 108),Z2096,Z2096⟩,⟨(R u127 Z3163 127),Z7341,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4386 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4871 u72 72) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,Z5998,Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6895,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3413,(R Z7681 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u106 Z498 106),(R Z5052 u112 112),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1412,(R Z6186 u82 82),Z1412,Z1412⟩,⟨(R u113 Z2743 113),(R Z7057 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3692⟩,⟨⟨Z696,(R (R (R Z5259 u84 84) u96 96) u102 102),Z696,Z696⟩,⟨(R u100 Z1800 100),(R (R Z6516 u94 94) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z3037 63),(R Z7224 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3879⟩,⟨⟨Z922,(R Z5662 u96 96),Z922,Z922⟩,⟨(R u106 Z2168 106),(R Z6720 u94 94),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3202,Z7393,Z3202,Z3202⟩,(R Z4534 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4734 u72 72) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z985,(R (R Z5749 u96 96) u112 112),Z985,Z985⟩,⟨Z2241,(R Z6762 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R Z7573 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z300,(R Z4917 u112 112),Z300,Z300⟩,⟨Z1304,Z6051,Z1304,Z1304⟩,⟨(R u113 Z2534 113),Z6929,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R (R Z7725 u94 94) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z580,(R Z5111 u112 112),Z580,Z580⟩,⟨(R Z1495 u94 94),(R Z6250 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7114,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,Z3743⟩,⟨⟨(R u79 Z742 79),(R Z5312 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6608,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z3093,(R Z7264 u82 82),Z3093,Z3093⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4773 u72 72) u84 84) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1112 86),(R Z5816 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2338,Z6823,Z2338,Z2338⟩,⟨(R u63 Z3270 63),Z7632,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4975 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1363,Z6099,Z1363,Z1363⟩,⟨(R u113 Z2622 113),(R Z6991 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3566,(R Z7810 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z615 u108 108),(R Z5160 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1526 u22 22),Z6290,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2956 113),Z7149,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3795⟩,⟨⟨(R u15 Z759 15),(R (R Z5533 u96 96) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2024 u104 104),Z6667,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3124,Z7303,Z3124,Z3124⟩,(R Z4198 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z4838 u72 72) u96 96),Z158,Z158⟩,⟨Z1260,Z5954,Z1260,Z1260⟩,⟨Z2364,(R Z6869 u108 108),Z2364,Z2364⟩,⟨Z3355,Z7663,Z3355,Z3355⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z5025 u102 102) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1400,Z6155,Z1400,Z1400⟩,⟨(R u120 Z2678 120),(R Z7040 u82 82),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3644⟩,⟨⟨(R u79 Z659 79),(R (R Z5224 u84 84) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R Z6450 u94 94),Z1765,Z1765⟩,⟨Z2995,(R (R Z7177 u82 82) u94 94),Z2995,Z2995⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5583 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2108 u42 42),Z6696,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3175,(R (R Z7348 u94 94) u108 108),Z3175,Z3175⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4877 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1288,(R Z6011 u108 108),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6899,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,Z7685,Z3420,Z3420⟩⟩,⟨⟨Z512,(R Z5061 u84 84),Z512,Z512⟩,⟨Z1424,(R Z6211 u82 82),Z1424,Z1424⟩,⟨Z2753,Z7067,Z2753,Z2753⟩,Z3701⟩,⟨⟨Z706,(R (R Z5266 u84 84) u96 96),Z706,Z706⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z6531 u94 94),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R u127 Z3051 127),(R Z7230 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3886⟩,⟨⟨Z926,(R Z5679 u102 102),Z926,Z926⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6730,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R Z3226 u94 94),Z7397,(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R Z4551 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4745 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5792 u102 102) u112 112),Z1023,Z1023⟩,⟨Z2261,(R Z6774 u108 108),Z2261,Z2261⟩,⟨(R u127 Z3255 127),(R Z7585 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4924 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1308,Z6071,Z1308,Z1308⟩,⟨(R u49 Z2542 49),Z6973,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3514,(R Z7729 u94 94),Z3514,Z3514⟩⟩,⟨⟨Z589,(R Z5118 u102 102),Z589,Z589⟩,⟨Z1501,Z6262,Z1501,Z1501⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z7119 u94 94),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,Z3759⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5477 u87 87) u102 102) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1927 40),Z6616,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z3097,(R Z7282 u82 82),Z3097,Z3097⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,(R Z5833 u112 112),Z1142,Z1142⟩,⟨Z2344,Z6827,Z2344,Z2344⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z7638 u94 94) u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4989,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z6108,Z1375,Z1375⟩,⟨(R u113 Z2634 113),Z7015,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z7815,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z619 15),Z5166,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6332 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2966,Z7162,Z2966,Z2966⟩,Z3810⟩,⟨⟨(R u15 Z763 15),(R Z5553 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z2032 40),(R Z6675 u108 108),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u63 Z3128 63),Z7324,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4850 u72 72) u96 96) u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1265,(R Z5964 u82 82),Z1265,Z1265⟩,⟨(R u106 Z2380 106),Z6878,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3375,(R Z7673 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z485 u42 42),(R Z5032 u112 112),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1404,Z6163,Z1404,Z1404⟩,⟨Z2700,(R Z7047 u82 82),Z2700,Z2700⟩,Z3651⟩,⟨⟨Z688,(R Z5234 u84 84),Z688,Z688⟩,⟨(R Z1786 u36 36),(R Z6476 u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u106 Z3003 106),(R Z7185 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3861⟩,⟨⟨Z878,(R Z5607 u96 96),Z878,Z878⟩,⟨(R u106 Z2113 106),Z6706,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3192,(R Z7352 u94 94),Z3192,Z3192⟩,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4892 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1292,Z6019,Z1292,Z1292⟩,⟨(R u49 Z2510 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R Z7702 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z539 79),(R Z5068 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6216 u82 82) u108 108),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2778 u22 22),Z7081,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3719⟩,⟨⟨Z715,(R (R Z5280 u84 84) u102 102),Z715,Z715⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6579,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z3062 127),(R Z7236 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5707,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6737 u94 94),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3232 63),Z7431,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4606 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4754 u72 72),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z1048 u22 22),(R (R Z5803 u102 102) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2295,Z6778,Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z7611,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4931 u84 84),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1324,(R Z6082 u108 108),Z1324,Z1324⟩,⟨(R u49 Z2548 49),Z6978,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,Z7773,Z3524,Z3524⟩⟩,⟨⟨Z594,Z5136,Z594,Z594⟩,⟨Z1507,(R Z6274 u108 108),Z1507,Z1507⟩,⟨(R u49 Z2932 49),(R Z7124 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩,⟨⟨(R u79 Z750 79),(R Z5510 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1934,Z6628,Z1934,Z1934⟩,⟨Z3112,(R (R Z7286 u82 82) u108 108),Z3112,Z3112⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4805 u72 72) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z5862,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2350,(R Z6833 u94 94),Z2350,Z2350⟩,⟨Z3321,(R Z7642 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z447 65),(R Z5004 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z6135,Z1390,Z1390⟩,⟨Z2647,(R Z7029 u108 108),Z2647,Z2647⟩,⟨Z3614,Z7842,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z634 15),Z5185,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),Z6415,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2983,(R Z7166 u108 108),Z2983,Z2983⟩,Z3816⟩,⟨⟨(R u15 Z767 15),(R Z5558 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u56 56),(R Z6680 u108 108),(R (R u40 (R Z2051 u36 36) 40) u56 56),(R (R u40 (R Z2051 u36 36) 40) u56 56)⟩,⟨(R u127 Z3152 127),(R Z7332 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4354 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4857 u72 72) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,Z5984,Z1273,Z1273⟩,⟨(R (R Z2398 u102 102) u112 112),Z6885,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3392,Z7677,Z3392,Z3392⟩⟩,⟨⟨Z491,Z5046,Z491,Z491⟩,⟨Z1408,Z6168,Z1408,Z1408⟩,⟨(R u113 Z2731 113),(R Z7051 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩,⟨⟨Z692,(R (R Z5247 u84 84) u96 96),Z692,Z692⟩,⟨(R u100 Z1796 100),(R Z6500 u94 94),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z3013 u114 114),(R Z7215 u82 82),(R Z3013 u114 114),(R Z3013 u114 114)⟩,Z3868⟩,⟨⟨(R Z887 u22 22),(R Z5624 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2121,Z6713,Z2121,Z2121⟩,⟨Z3197,(R Z7389 u108 108),Z3197,Z3197⟩,(R Z4498 u112 112)⟩⟩,⟨⟨⟨Z262,(R (R Z4899 u72 72) u112 112),Z262,Z262⟩,⟨Z1296,Z6027,Z1296,Z1296⟩,⟨(R u49 Z2516 49),(R Z6916 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3465,(R Z7709 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z550 79),(R Z5090 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z6227 u82 82),Z1447,Z1447⟩,⟨(R u63 Z2821 63),Z7104,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3726⟩,⟨⟨(R Z721 u94 94),(R (R Z5288 u84 84) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1893,Z6587,Z1893,Z1893⟩,⟨Z3074,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3074,Z3074⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5721 u96 96) u102 102) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2197,Z6747,Z2197,Z2197⟩,⟨(R u63 Z3237 63),Z7458,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4634 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24423 ok24423)
