import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s25416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963645616186) (lf 57349) (lf 57349)) (node (lf 16711688377) (lf 9298276023513268551766) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 114356457701384) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 8117513262709334491216) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570453523) (lf 102258474123292) (lf 5570453523) (lf 5570453523)) (node (lf 97926681079912863791333380) (lf 122608163455012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175128777) (lf 990883183660941348) (lf 16175128777) (lf 16175128777)) (lf 3506497)) (node (node (lf 10773132748219717271556) (lf 9150449844055423057960) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 51132458688525) (lf 1004413780731969604) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 7231925411090868355114) (lf 7718199347) (lf 7718199347)) (lf 3309933)) (node (node (lf 7583834159) (lf 1116992771199696950) (lf 7583834159) (lf 7583834159)) (node (lf 1089990970954113218) (lf 134153237332076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315707) (lf 909828287046959160) (lf 16846315707) (lf 16846315707)) (lf 1008919577168183374))) (node (node (node (lf 2483134469) (lf 13422395464) (lf 2483134469) (lf 2483134469)) (node (lf 9224227824150620029082) (lf 93464864047112) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714698912) (lf 747674511205515276) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195149)) (node (node (lf 6107389979) (lf 1080969471201902620) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 134155384815652) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664420122792) (lf 101160975794212) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3260747)) (node (node (lf 127005875364007) (lf 9150593959243499175976) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 945864779774967878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187077582389300) (lf 8117414167024857743410) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3473785)) (node (node (lf 33538661834789) (lf 9150485886046581620800) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 108856349065224) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 936852083834486844) (lf 139105067245757) (lf 139105067245757)) (lf 95668786282536))) (node (node (node (lf 9740205152082650513412) (lf 119860592590926) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16980091067) (lf 6376062984) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 7453367388276404027404) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 221199) (lf 1117012562409111580) (lf 221199) (lf 221199)) (node (lf 44535120437257) (lf 882810541734133802) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 108857557303332) (lf 68727060930667) (lf 68727060930667)) (lf 3227987)) (node (node (lf 12416524455) (lf 1135007169977434164) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 1004423676739420234) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 909824988512075826) (lf 16712130775) (lf 16712130775)) (lf 3539327)) (node (node (lf 135802102669491) (lf 8265069196502723313736) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 891810587452260360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 936856480538820676) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 105564793733166))) (node (node (node (lf 13624369291) (lf 138553498501216) (lf 13624369291) (lf 13624369291)) (node (lf 1153027620231151800) (lf 909832137485139980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876165) (lf 936825694213242892) (lf 1876165) (lf 1876165)) (lf 3424567)) (node (node (lf 1826959) (lf 1134999473396023336) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 105015306715186) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 9002812839971183280166) (lf 16040943791) (lf 16040943791)) (lf 3293533)) (node (node (lf 1540266) (lf 119852807847988) (lf 1540266) (lf 1540266)) (node (lf 132506252353737) (lf 115455096979538) (lf 132506252353737) (lf 132506252353737)) (node (lf 13872528070710125068344) (lf 7305793459875714990136) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 15033720928)) (node (node (lf 66524279136297) (lf 1080983764853276748) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 909834881834975240) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067577) (lf 8117504250012521594950) (lf 8658067577) (lf 8658067577)) (lf 14362001460)))) (node (node (node (node (lf 90119) (lf 131953878499386) (lf 90119) (lf 90119)) (node (lf 33539064487979) (lf 9298276025712291807322) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 134148203937800) (lf 1827035) (lf 1827035)) (node (lf 9482761497348356702400) (lf 1098992666073038928) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1237127) (lf 113254932578332) (lf 1237127) (lf 1237127)) (node (lf 125357748953282) (lf 122608834625572) (lf 125357748953282) (lf 125357748953282)) (node (lf 15503794345) (lf 846774590507466788) (lf 15503794345) (lf 15503794345)) (lf 3195205)) (node (node (lf 10773348927598900822020) (lf 9150485872852442087464) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388872717) (lf 107758515585092) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 936842186887659562) (lf 16443662515) (lf 16443662515)) (lf 3457393)) (node (node (lf 1466419) (lf 9150666024534118629430) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 828739301008310280) (lf 1728709) (lf 1728709)) (node (lf 9298289549712696230074) (lf 936849884811231288) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 11677319196))) (node (node (node (lf 2617319431) (lf 123158724870216) (lf 2617319431) (lf 2617319431)) (node (lf 35738222026805) (lf 122608163454984) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 8117369110137863028748) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 119859250946186) (lf 963880277192015900) (lf 119859250946186) (lf 119859250946186)) (node (lf 7896134315035445444742) (lf 860290894061338662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664285675688) (lf 936852081955274788) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3408207)) (node (node (lf 8486322021408760414342) (lf 864786790262145070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967751) (lf 1004423676470984774) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114419) (lf 7674728338052042227762) (lf 16712114419) (lf 16712114419)) (lf 3219847)) (node (node (lf 64325524332597) (lf 1008911876090331200) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 7248052232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664395965) (lf 7453376426261984362564) (lf 139104664395965) (lf 139104664395965)) (lf 105564391079976))) (node (node (node (lf 2885787659) (lf 138552290541646) (lf 2885787659) (lf 2885787659)) (node (lf 532543) (lf 7248535560) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 8117450174931155845132) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 1319063) (lf 1135030259721961500) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 105014769680426) (lf 13490512069) (lf 13490512069)) (node (lf 13429734148749317144652) (lf 114355115524132) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359063)) (node (node (lf 10994736874783047434250) (lf 963872580610506804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192783) (lf 1098989367538212938) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 8117504239017405317170) (lf 16577781975) (lf 16577781975)) (lf 1597492)) (node (node (lf 135801968418983) (lf 8855446071655795523656) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 1098976173398310920) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 945863681135755332) (lf 2105567) (lf 2105567)) (lf 117659421818926))) (node (node (node (lf 1207006482449645572) (lf 92362466721820) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1597507) (lf 76972190007308) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 945832894810177548) (lf 7986798631) (lf 7986798631)) (lf 3211577)) (node (node (lf 6510092321) (lf 7896026211044618059816) (lf 6510092321) (lf 6510092321)) (node (lf 981897982089117834) (lf 105015709204536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 7674728331454972461094) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)) (node (node (lf 1540236) (lf 981902372551442484) (lf 1540236) (lf 1540236)) (node (lf 1080987069898670280) (lf 120959097602136) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712114361) (lf 882806687940509752) (lf 16712114361) (lf 16712114361)) (lf 16644333688)) (node (node (lf 66524816023593) (lf 1135030259721961548) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057741) (lf 107759387836424) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034801) (lf 108858899628102) (lf 8658034801) (lf 8658034801)) (lf 16643981364)))) (node (node (node (node (lf 1335431) (lf 12885524544) (lf 1335431) (lf 1335431)) (node (lf 94905178124558541550600218) (lf 107764958093380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537232) (lf 882782497342259212) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3252619) (lf 120953527566424) (lf 3252619) (lf 3252619))) (node (node (lf 14429642887) (lf 131948911951900) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768226848834) (lf 122609640030244) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711983305) (lf 990889780730806308) (lf 16711983305) (lf 16711983305)) (lf 3342661)) (node (node (lf 88859811084653856798556166) (lf 1116985074618302504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468997) (lf 107764958199876) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 6936804531906789441586) (lf 16846315699) (lf 16846315699)) (lf 3277173)) (node (node (lf 133603213631667) (lf 9298023806540972556346) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007261) (lf 76971719622664) (lf 2007261) (lf 2007261)) (node (lf 68727329366077) (lf 1098979471933505592) (lf 68727329366077) (lf 68727329366077)) (lf 13422362652))) (node (node (node (lf 13355835527) (lf 13825065036) (lf 13355835527) (lf 13355835527)) (node (lf 68723570860085) (lf 108864469516296) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 7305739392490930634764) (lf 942183) (lf 942183)) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 123151745384476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 1004411579695415334) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 891820483057057828) (lf 7315742763) (lf 7315742763)) (lf 3539279)) (node (node (lf 22542605918217) (lf 1008901980485681198) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 936859779543466058) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549861) (lf 882803390747803698) (lf 16980549861) (lf 16980549861)) (lf 3441021)) (node (node (lf 1499191) (lf 8265069192104676802624) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 882796790993436680) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606779068) (lf 891820485607211076) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 117659019165736))) (node (node (node (lf 5033517067) (lf 136353804124246) (lf 5033517067) (lf 5033517067)) (node (lf 1581247) (lf 105012755988492) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 891789699281633292) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 1269911) (lf 837761893560385576) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 105014769844266) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 120952453791780) (lf 1957999) (lf 1957999)) (lf 3178841)) (node (node (lf 15772016811) (lf 900825483422728244) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192777) (lf 122609505861712) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 1098976173398622258) (lf 2039929) (lf 2039929)) (lf 12885450816)) (node (node (lf 9076653869361651826838) (lf 9298276015816687157320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 909828284765110280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 990899677409542212) (lf 2056415) (lf 2056415)) (lf 136351119769646))) (node (node (node (lf 5301723147) (lf 92364077334556) (lf 5301723147) (lf 5301723147)) (node (lf 680003) (lf 105012756578316) (lf 680003) (lf 680003)) (node (lf 1892551) (lf 990868891083964428) (lf 1892551) (lf 1892551)) (lf 3391803)) (node (node (lf 303139) (lf 7379535391378320605224) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 1004411581171810364) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194641) (lf 936839987864404006) (lf 7584194641) (lf 7584194641)) (lf 3514795)) (node (node (lf 131403384971431) (lf 1135030259721961524) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470404365078690807826) (lf 14966161496) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615707) (lf 7453376419664914595896) (lf 8389615707) (lf 8389615707)) (lf 107213658619944)) (node (node (lf 106115288719529) (lf 8265105228598277226574) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861196) (lf 108858899480584) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8657969217) (lf 936859780415881290) (lf 8657969217) (lf 8657969217)) (lf 12214435894)))) (node (node (node (node (lf 106663500660870) (lf 123158187999296) (lf 106663500660870) (lf 106663500660870)) (node (lf 103916399583387) (lf 6375637000) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471083827036192) (lf 990868890009763852) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3178761)) (node (node (lf 12349341846) (lf 1080966172666970140) (lf 12349341846) (lf 12349341846)) (node (lf 98531217821735768159698950) (lf 122610311200804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081577) (lf 891813885987192868) (lf 16712081577) (lf 16712081577)) (lf 3293511)) (node (node (lf 127005338443943) (lf 9150548923247225389096) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 1099000917779185732) (lf 1695823) (lf 1695823)) (node (lf 66528306159669) (lf 8117396152626348228658) (lf 66528306159669) (lf 66528306159669)) (lf 3375481)) (node (node (lf 133053390676130) (lf 8265069188806141919290) (lf 133053390676130) (lf 133053390676130)) (node (lf 48934106587207) (lf 91262015537160) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 7674728343549600366652) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 15033171996))) (node (node (node (lf 891803995751956615) (lf 16107044940) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 68723839311901) (lf 114355585286152) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 8117396131735627300876) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 270359) (lf 1135020364117164060) (lf 270359) (lf 270359)) (node (lf 48933703852103) (lf 1004423674323501094) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846250187) (lf 990899676335603748) (lf 16846250187) (lf 16846250187)) (lf 3293521)) (node (node (lf 3825541157) (lf 900819985864507444) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125265038) (lf 111057050468426) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 8117459203021131530290) (lf 8121147447) (lf 8121147447)) (lf 3383707)) (node (node (lf 93696104730989123407855638) (lf 9150593972437638709312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956297302) (lf 936842186350477320) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1056887) (lf 909834882774548548) (lf 1056887) (lf 1056887)) (lf 138549740404776))) (node (node (node (lf 13624254603) (lf 136354072559706) (lf 13624254603) (lf 13624254603)) (node (lf 1581121) (lf 860290892316508172) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 8117477196528920117260) (lf 7852564549) (lf 7852564549)) (lf 3309875)) (node (node (lf 1237135) (lf 927833887449972776) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 1004411580500721714) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 1098999263142838308) (lf 16175194343) (lf 16175194343)) (lf 3490139)) (node (node (lf 102816082649227) (lf 963880277192015924) (lf 102816082649227) (lf 102816082649227)) (node (lf 12396716473473078771788) (lf 114356457824336) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 13872528070710259515448) (lf 7674692312553558081592) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13826023502)) (node (node (lf 31339772813353) (lf 1080977167783411788) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 1098979471933243400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 909835982286176326) (lf 1958111) (lf 1958111)) (lf 12885426228))) (node (node (node (lf 13892706443) (lf 95661001654300) (lf 13892706443) (lf 13892706443)) (node (lf 1728707) (lf 1098955282677751820) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 882796790993436708) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 1368227) (lf 7379562412976084877352) (lf 1368227) (lf 1368227)) (node (lf 51132458688581) (lf 891820484734795844) (lf 51132458688581) (lf 51132458688581)) (node (lf 140753663541456) (lf 91266713583654) (lf 140753663541456) (lf 140753663541456)) (lf 3178861)) (node (node (lf 1071961176664227982) (lf 9150449851752004452406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 120959097733212) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 9002902921859335503928) (lf 16980599019) (lf 16980599019)) (lf 113262784528436)) (node (node (lf 136901614297257) (lf 9150666037728258162766) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980386013) (lf 111057922768904) (lf 16980386013) (lf 16980386013)) (node (lf 17249050849) (lf 1098989367538155594) (lf 17249050849) (lf 17249050849)) (lf 131953610063926))))) (node (node (node (node (node (lf 90117) (lf 12482871354) (lf 90117) (lf 90117)) (node (lf 16711622825) (lf 8855446081551400173658) (lf 16711622825) (lf 16711622825)) (node (lf 778327) (lf 1098992666072973320) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 9002956978249003581520) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237015) (lf 105557411659804) (lf 1237015) (lf 1237015)) (node (lf 11953940559313576148996) (lf 107764957872164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175128745) (lf 936842186350477348) (lf 16175128745) (lf 16175128745)) (lf 3522881)) (node (node (lf 10773348927599102173218) (lf 9298023796645367906344) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59928551710733) (lf 936856481008582724) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 828755795830571050) (lf 16577896691) (lf 16577896691)) (lf 3342701)) (node (node (lf 7583834153) (lf 8265069186607118663734) (lf 7583834153) (lf 7583834153)) (node (lf 14832787653) (lf 134148204101727) (lf 14832787653) (lf 14832787653)) (node (lf 16846250203) (lf 7748569360841078079544) (lf 16846250203) (lf 16846250203)) (lf 1008919579315667022))) (node (node (node (lf 4630618117) (lf 113263120072776) (lf 4630618117) (lf 4630618117)) (node (lf 9224227824150619963546) (lf 105015306240008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 7231925394598193938444) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244301)) (node (node (lf 12550627467) (lf 1116998268757737500) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 860285396503117862) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080990369708572840) (lf 990893079265738788) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3293515)) (node (node (lf 6715398561535624495238) (lf 9298167911833444024360) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300615) (lf 108858027212870) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724918087124272316468) (lf 9002857882564526833714) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3506553)) (node (node (lf 64325524299827) (lf 927847081589702720) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116066455) (lf 114354578292744) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 9002947960054632546364) (lf 139105067049149) (lf 139105067049149)) (lf 11274715176))) (node (node (node (lf 1188989886728839174) (lf 123159127523406) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 16980123837) (lf 14965997576) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 7674728317161321299980) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 188431) (lf 1135026961187029020) (lf 188431) (lf 188431)) (node (lf 48933166948361) (lf 882798991828877354) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662989) (lf 936859778536783908) (lf 62129722662989) (lf 62129722662989)) (lf 3277139)) (node (node (lf 12349415590) (lf 864793387331960884) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434573) (lf 111063493083210) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130743) (lf 9002920932959310135346) (lf 16712130743) (lf 16712130743)) (lf 1597468)) (node (node (lf 101717107859607) (lf 9298122893429356281928) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 936846584397053960) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 8117504248913009967172) (lf 2105595) (lf 2105595)) (lf 109962840309806))) (node (node (node (lf 13624500363) (lf 136355548954736) (lf 13624500363) (lf 13624500363)) (node (lf 9445602264933595545760) (lf 936825694683004940) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443547845) (lf 8117504218126684389388) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 8191210140627507527822) (lf 7084369471799921393704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 1098976173398679602) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 7231952430489609371686) (lf 16040911055) (lf 16040911055)) (lf 3342685)) (node (node (lf 1392780) (lf 123151745384500) (lf 1392780) (lf 1392780)) (node (lf 123159329751240) (lf 990907373118521426) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130805) (lf 7453367412465659838520) (lf 16712130805) (lf 16712130805)) (lf 15033983072)) (node (node (lf 35737953542185) (lf 1117012562409111628) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605901) (lf 936856480001851400) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 936857581392625734) (lf 8658067569) (lf 8658067569)) (lf 14630469684)))) (node (node (node (node (lf 155655) (lf 136351925076026) (lf 155655) (lf 155655)) (node (lf 67623924949035) (lf 9150666047623862812768) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 120953527566344) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 990906274479308880) (lf 3162371) (lf 3162371))) (node (node (lf 1499287) (lf 117653515960348) (lf 1499287) (lf 1499287)) (node (lf 1630279) (lf 111063492804644) (lf 1630279) (lf 1630279)) (node (lf 16712081637) (lf 882803388063301668) (lf 16712081637) (lf 16712081637)) (lf 3227973)) (node (node (lf 1368103) (lf 9298059825442386935848) (lf 1368103) (lf 1368103)) (node (lf 59929625501773) (lf 122608700555332) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577880275) (lf 936842188229836842) (lf 16577880275) (lf 16577880275)) (lf 3482023)) (node (node (lf 32439284441139) (lf 9298276005921082507318) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007251) (lf 882782497342062600) (lf 2007251) (lf 2007251)) (node (lf 2072701) (lf 9002947957855609290808) (lf 2072701) (lf 2072701)) (lf 426012))) (node (node (node (lf 4764803079) (lf 131954818023496) (lf 4764803079) (lf 4764803079)) (node (lf 35738222026781) (lf 107764957872136) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 801717706734059532) (lf 876645) (lf 876645)) (lf 3490077)) (node (node (lf 10478020867438799962124) (lf 1008916274136809500) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486430125394151096454) (lf 1004406082137194534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 103359999082532) (lf 1925227) (lf 1925227)) (lf 3440975)) (node (node (lf 8486322024707295297670) (lf 1008901980485484590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858267791) (lf 108858899685446) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549875) (lf 7748515314347014651954) (lf 16980549875) (lf 16980549875)) (lf 3375485)) (node (node (lf 64325255864357) (lf 1080969471202000960) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 134148203511816) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606975708) (lf 7674737355146901635140) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 109962437656616))) (node (node (node (lf 5033271307) (lf 119861129461846) (lf 5033271307) (lf 5033271307)) (node (lf 516155) (lf 134153237331976) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 882782500026875916) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 1319055) (lf 1117024657037197340) (lf 1319055) (lf 1319055)) (node (lf 14027399367) (lf 122606955724842) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314408012) (lf 990906273405468708) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3424599)) (node (node (lf 10994736881380117200906) (lf 1008908577555300404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750395977) (lf 945870277333106768) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 9002947954557074407474) (lf 16577781943) (lf 16577781943)) (lf 13087719478)) (node (node (lf 7010591510958326464662) (lf 9150593976835685220424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 846777889042399240) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 990899676335767620) (lf 2105535) (lf 2105535)) (lf 119858445107246))) (node (node (node (lf 9887797112474035109892) (lf 837761893560287260) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 565315) (lf 122604942458892) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 990868890010189836) (lf 6912794663) (lf 6912794663)) (lf 3277113)) (node (node (lf 1581217) (lf 8264961092519480180776) (lf 1581217) (lf 1581217)) (node (lf 1053955576127045770) (lf 122607895248952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 7674737338654227218470) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 1433647) (lf 1008923970718318644) (lf 1433647) (lf 1433647)) (node (lf 131956429430984) (lf 120952655151192) (lf 131956429430984) (lf 131956429430984)) (node (lf 17249018041) (lf 8117450199120411656248) (lf 17249018041) (lf 17249018041)) (lf 16644595832)) (node (node (lf 11511056563710617616424) (lf 1117024657037197388) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 53332555702301) (lf 1098986069003108360) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034785) (lf 1098987168514900038) (lf 8658034785) (lf 8658034785)) (lf 16912449588)))) (node (node (node (node (lf 1597575) (lf 113262583201856) (lf 1597575) (lf 1597575)) (node (lf 103916399648939) (lf 105012755791880) (lf 103916399648939) (lf 103916399648939)) (node (lf 106389051217826615441096736) (lf 909804095509135372) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 1098999263142838360) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 138546787024924) (lf 14429905047) (lf 14429905047)) (node (lf 98530627489893313900199942) (lf 12818513956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711983273) (lf 1098976173398310948) (lf 16711983273) (lf 16711983273)) (lf 3162439)) (node (node (lf 88859811120682653817520134) (lf 1134999473396219944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 107759388057668) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 7231952437086679138354) (lf 16309182643) (lf 16309182643)) (lf 3309941)) (node (node (lf 102266796662946) (lf 8265042167208377647162) (lf 102266796662946) (lf 102266796662946)) (node (lf 2007237) (lf 990868890009567240) (lf 2007237) (lf 2007237)) (node (lf 68727329235005) (lf 990893080339775544) (lf 68727329235005) (lf 68727329235005)) (lf 622620))) (node (node (node (lf 11208417415) (lf 14362001484) (lf 11208417415) (lf 11208417415)) (node (lf 68723570860061) (lf 108858027065352) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 7453313345080875483148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 10478164998020038606860) (lf 136347495530524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120453701) (lf 105014501244966) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 909834881834975268) (lf 7181262891) (lf 7181262891)) (lf 3178833)) (node (node (lf 3825541159) (lf 9150593962542034059310) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297862) (lf 1004417079669555274) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135043461982863588) (lf 9002893911361545863218) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506557)) (node (node (lf 31339772796967) (lf 8855365002464456196160) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 936839987327189000) (lf 66526426882121) (lf 66526426882121)) (node (lf 1139548161054572732) (lf 9002902928456405270596) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 123156577386536))) (node (node (node (lf 9597722763) (lf 138552827412566) (lf 9597722763) (lf 9597722763)) (node (lf 1564859) (lf 76972189581324) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 7674755338759085572108) (lf 7852630117) (lf 7852630117)) (lf 3326257)) (node (node (lf 1269903) (lf 864783491727261736) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 882810542271004722) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 7248478244) (lf 7584211023) (lf 7584211023)) (lf 3211609)) (node (node (lf 12550758539) (lf 105558217064500) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461298487368) (lf 990906280049344592) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 70926621122649) (lf 9003001997752602951730) (lf 70926621122649) (lf 70926621122649)) (lf 13087801408)) (node (node (lf 9076653868811560468630) (lf 963883575726948428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 936849882931986440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 9003002007648207601732) (lf 2056383) (lf 2056383)) (lf 138550143057966))) (node (node (node (lf 5301723143) (lf 963862685005709340) (lf 5301723143) (lf 5301723143)) (node (lf 1614019) (lf 76973062479884) (lf 1614019) (lf 1614019)) (node (lf 1892519) (lf 9003001976861882023948) (lf 1892519) (lf 1892519)) (lf 3506491)) (node (node (lf 319523) (lf 837761894768394280) (lf 319523) (lf 319523)) (node (lf 51132727140427) (lf 936852082962071612) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323242064) (lf 8117504232420335550502) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539297)) (node (node (lf 855780147877691534) (lf 7379562420672666271798) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512451469747699730) (lf 134153237332056) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615675) (lf 7674737348549831868472) (lf 8389615675) (lf 8389615675)) (lf 107214061076526)) (node (node (lf 12953526455) (lf 8265123242996786741326) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 1098987168514752520) (lf 15101305051) (lf 15101305051)) (node (lf 8657838145) (lf 9002947967751213940810) (lf 8657838145) (lf 8657838145)) (lf 113261912113206)))) (node (node (node (node (lf 872488965) (lf 131954281152576) (lf 872488965) (lf 872488965)) (node (lf 102816351084699) (lf 14965571592) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474257) (lf 76973061996556) (lf 141302345474257) (lf 141302345474257)) (lf 3211529)) (node (node (lf 1269787) (lf 1135009369000722460) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 12818677796) (lf 118211393167559) (lf 118211393167559)) (node (lf 16174882985) (lf 909828284765110308) (lf 16174882985) (lf 16174882985)) (lf 3342663)) (node (node (lf 100616656707719) (lf 9298122875837170237480) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 909835982755938374) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 828760195219259442) (lf 68727597867061) (lf 68727597867061)) (lf 3408249)) (node (node (lf 33538930286643) (lf 8265105217603160948794) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587159) (lf 97859890610184) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672121417788) (lf 891816086218522684) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 16107044892))) (node (node (node (lf 1188972292462395396) (lf 16643981388) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 68723570810909) (lf 122609505796104) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 828739304498331660) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 270351) (lf 981902372551442460) (lf 270351) (lf 270351)) (node (lf 44535120453641) (lf 105014501408806) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250155) (lf 107759387836452) (lf 16846250155) (lf 16846250155)) (lf 3342673)) (node (node (lf 2751766537) (lf 963870381587218484) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092016033906830) (lf 122609103208522) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 9002902918560800620594) (lf 7986667575) (lf 7986667575)) (lf 3408255)) (node (node (lf 93696104730989123407757334) (lf 9150666030031676768320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248486510664) (lf 93464394285064) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1007735) (lf 8117477227315245695044) (lf 1007735) (lf 1007735)) (lf 11677368366))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (node (lf 96718788228421268288241696) (lf 882810539720867852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 909804097791148044) (lf 7852564517) (lf 7852564517)) (lf 3424565)) (node (node (lf 1564823) (lf 963862685005807656) (lf 1564823) (lf 1564823)) (node (lf 99740291233316286277107722) (lf 936846585403932722) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 134148204101668) (lf 16175194319) (lf 16175194319)) (lf 3178845)) (node (node (lf 129204361715851) (lf 1008916274136809524) (lf 129204361715851) (lf 129204361715851)) (node (lf 123709085573321) (lf 122609506025552) (lf 123709085573321) (lf 123709085573321)) (node (lf 113643749955258445950812216) (lf 846777890921480248) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 14362894422)) (node (node (lf 66524279136309) (lf 981902372551442508) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 936852081955274760) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 909835983628353606) (lf 1958079) (lf 1958079)) (lf 13422362676))) (node (node (node (lf 11745222791) (lf 1008901980485435420) (lf 11745222791) (lf 11745222791)) (node (lf 1613893) (lf 105014500835364) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 891803990382395428) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 1400995) (lf 864783492532666408) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 1004411581708681284) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 1098969576328855590) (lf 1990771) (lf 1990771)) (lf 3195245)) (node (node (lf 8781505959233624260750) (lf 9298023804341949300790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 120953527591004) (lf 16309215443) (lf 16309215443)) (node (lf 16980599003) (lf 7674755362948341383224) (lf 16980599003) (lf 16980599003)) (lf 117660831105076)) (node (node (lf 16711622839) (lf 8265123247394833252438) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295962) (lf 945870276460675080) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050817) (lf 990902975944425546) (lf 17249050817) (lf 17249050817)) (lf 136351656640566))))) (node (node (node (node (node (lf 155653) (lf 113262180548666) (lf 155653) (lf 155653)) (node (lf 1116998273120780456) (lf 9150593986731289870426) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778319) (lf 115454627168264) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 990906273405534288) (lf 17248952513) (lf 17248952513))) (node (node (lf 3691175943) (lf 109955995041820) (lf 3691175943) (lf 3691175943)) (node (lf 11953940561512599404548) (lf 107758515421220) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16711999689) (lf 93464394285092) (lf 16711999689) (lf 16711999689)) (lf 3547567)) (node (node (lf 10773348921001831055364) (lf 7896107275837910876200) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140421) (lf 945863680263340100) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846332147) (lf 891806190613872682) (lf 16846332147) (lf 16846332147)) (lf 3285391)) (node (node (lf 1369155863667130408) (lf 8265105215404137693238) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1810643) (lf 76968229961736) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 936849883469054008) (lf 16846250171) (lf 16846250171)) (lf 1008923975214694486))) (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (node (lf 9224227823600260169882) (lf 97862910623752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005126304) (lf 7305712370893166362636) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293453)) (node (node (lf 14698111115) (lf 1135012667535654940) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 1004400584578973734) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117019166727536808) (lf 101162317971492) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3342667)) (node (node (lf 8486322024707362447522) (lf 819750793317351470) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967755) (lf 122608834773062) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101522781798452) (lf 7305793456577180106802) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539321)) (node (node (lf 64324987412517) (lf 963875879145537600) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 5905874952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719069) (lf 1098981670956761148) (lf 141304224719069) (lf 141304224719069)) (lf 100066832859176))) (node (node (node (lf 1188989886728839172) (lf 131955220676686) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 138551351550138) (lf 120952655151112) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 7748515293456293724172) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 86441664369572614215221262) (lf 1080987063388209180) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933703852041) (lf 909832139498405930) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 111057922768932) (lf 68727060930637) (lf 68727060930637)) (lf 3293523)) (node (node (lf 1400875) (lf 900822184887795764) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 111057922941002) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880279) (lf 7748569357542543196210) (lf 16577880279) (lf 16577880279)) (lf 13087604776)) (node (node (lf 135802102669479) (lf 8265123239698251857992) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 97862440861704) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 936856481880997956) (lf 2105591) (lf 2105591)) (lf 11677564974))) (node (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1153027620231151776) (lf 1004417075508805644) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 936825695555420172) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 4362346525) (lf 7379517376979811090472) (lf 4362346525) (lf 4362346525)) (node (lf 129207314768011) (lf 1099000916571226162) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 7674674288259443916838) (lf 16040911023) (lf 16040911023)) (lf 3318163)) (node (node (lf 12617859212) (lf 138546787221556) (lf 12617859212) (lf 12617859212)) (node (lf 131955422773448) (lf 115455969452114) (lf 131955422773448) (lf 131955422773448)) (node (lf 16712130745) (lf 7674728341350577111096) (lf 16712130745) (lf 16712130745)) (lf 16107462768)) (node (node (lf 66524816023605) (lf 1135026961187029068) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398229021) (lf 107758045659144) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 9002947965552190685254) (lf 8658067553) (lf 8658067553)) (lf 15033172020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138550948364346) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94902964506261946789871642) (lf 9298240000213807661152) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 134148204101640) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 9003002014245277368400) (lf 3187075) (lf 3187075))) (node (node (lf 1761431) (lf 119852807651356) (lf 1761431) (lf 1761431)) (node (lf 47834058006599) (lf 114355585286180) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175112393) (lf 936846584397053988) (lf 16175112393) (lf 16175112393)) (lf 3260741)) (node (node (lf 30239724216359) (lf 981877083783921704) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140365) (lf 990899676537126980) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577880243) (lf 9002947950159027896362) (lf 16577880243) (lf 16577880243)) (lf 3506545)) (node (node (lf 92487031301390908245950482) (lf 864793388137316410) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 909804095508938760) (lf 16443482309) (lf 16443482309)) (node (lf 68727732084845) (lf 945857084065988664) (lf 68727732084845) (lf 68727732084845)) (lf 12482723868))) (node (node (node (lf 4765048839) (lf 136352864600136) (lf 4765048839) (lf 4765048839)) (node (lf 68723839311931) (lf 107758515421192) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 9002812825677532119052) (lf 942181) (lf 942181)) (lf 3522845)) (node (node (lf 10478164982626875817996) (lf 117653516156956) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466154191170060422) (lf 882810541465698342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 990895278289027108) (lf 8255283307) (lf 8255283307)) (lf 3457359)) (node (node (lf 1384489) (lf 1135002771930906670) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 1098987168514957382) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 882803389405626418) (lf 16980582645) (lf 16980582645)) (lf 3391869)) (node (node (lf 64325524299813) (lf 1116998268757835840) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 801731996492808200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 891820484265033796) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 11274911784))) (node (node (node (lf 2885804043) (lf 123159664394326) (lf 2885804043) (lf 2885804043)) (node (lf 516151) (lf 134148203995144) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 9002893890470824935436) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 1564833) (lf 783718697629237288) (lf 1564833) (lf 1564833)) (node (lf 14027399365) (lf 990896932791222314) (lf 14027399365) (lf 14027399365)) (node (lf 13429788191944845590604) (lf 114356457701412) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490135)) (node (node (lf 12550791339) (lf 1080966172666970164) (lf 12550791339) (lf 12550791339)) (node (lf 62127843418185) (lf 114362027802704) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577650871) (lf 990889780731117618) (lf 16577650871) (lf 16577650871)) (lf 13087752250)) (node (node (lf 9076653869361651925158) (lf 9298167929425630068808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 882806686598234120) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 107759388000324) (lf 2056439) (lf 2056439)) (lf 123156980039726))) (node (node (node (lf 1207006483456303108) (lf 864783491727163420) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 581699) (lf 990896930777956364) (lf 581699) (lf 581699)) (node (lf 1958119) (lf 76973062422540) (lf 1958119) (lf 1958119)) (lf 3309881)) (node (node (lf 1843361) (lf 9150404808059149271080) (lf 1843361) (lf 1843361)) (node (lf 1053962173196812426) (lf 882808887433527356) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211025) (lf 891803991590617126) (lf 7584211025) (lf 7584211025)) (lf 3473761)) (node (node (lf 3154468903) (lf 1008926169741606964) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 12818677848) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 882806689282687032) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 16913031292)) (node (node (lf 94300641436780481776877608) (lf 1135039055815114828) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 68725987057693) (lf 936857579513495560) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 936859779073704010) (lf 8658034753) (lf 8658034753)) (lf 105565330604086)))) (node (node (node (node (lf 1335435) (lf 117660629778496) (lf 1335435) (lf 1335435)) (node (lf 103916399648923) (lf 76972189384712) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 936825693676011532) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3318163)) (node (node (lf 1515671) (lf 864793387331960860) (lf 1515671) (lf 1515671)) (node (lf 98531217785703672605851654) (lf 14965997604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369576617) (lf 846777889042399268) (lf 15369576617) (lf 15369576617)) (lf 3211591)) (node (node (lf 100617059377319) (lf 8043708250025619996712) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 122608700719172) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 7674674294856513683506) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342709)) (node (node (lf 1089973376620322978) (lf 963872580610654266) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134155184259268) (lf 76973061799944) (lf 134155184259268) (lf 134155184259268)) (node (lf 68726792364093) (lf 9003002001051137835064) (lf 68726792364093) (lf 68726792364093)) (lf 13825064988))) (node (node (node (lf 13355901063) (lf 14630469708) (lf 13355901063) (lf 13355901063)) (node (lf 35738221977629) (lf 122608834625544) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 7674674273965792755724) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 10478164998020239958028) (lf 138546787221532) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 48933166964805) (lf 122606687289382) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 936856480001851428) (lf 16040943819) (lf 16040943819)) (lf 3211601)) (node (node (lf 2751782921) (lf 837769590141796404) (lf 2751782921) (lf 2751782921)) (node (lf 8191291231262545068174) (lf 945866978798223434) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 7674737345251296985138) (lf 2023543) (lf 2023543)) (lf 3539325)) (node (node (lf 30239992635415) (lf 9150548936441364922432) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 91265370996744) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153060609204125884) (lf 7674755369545411149892) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 131952670539816))) (node (node (node (lf 10403029131) (lf 123159932829786) (lf 10403029131) (lf 10403029131)) (node (lf 1564855) (lf 860280996711710732) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 7748542315054057996300) (lf 7315693637) (lf 7315693637)) (lf 3162419)) (node (node (lf 1564827) (lf 900812289283096616) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385855918146) (lf 882803389875388466) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 134148203937828) (lf 7449731119) (lf 7449731119)) (lf 3277145)) (node (node (lf 15772115115) (lf 1080969471201902644) (lf 15772115115) (lf 15772115115)) (node (lf 12396644407632502292552) (lf 990906273606893648) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 66528305946681) (lf 1098976173398786098) (lf 66528305946681) (lf 66528305946681)) (lf 13423370312)) (node (node (lf 1515577) (lf 981897974504865868) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 101160975794184) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 1098986069003436100) (lf 2023663) (lf 2023663)) (lf 12214255668))) (node (node (node (lf 5301985295) (lf 1008898681950502940) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 122604942622732) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1098955282677858316) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 352291) (lf 7896044225443127574568) (lf 352291) (lf 352291)) (node (lf 59928820162635) (lf 105015977639996) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194321) (lf 936839989206581286) (lf 16175194321) (lf 16175194321)) (lf 3162467)) (node (node (lf 1071961176664260774) (lf 864791189114060854) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470512453668770955282) (lf 134148203995224) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 891813887195267128) (lf 8255135803) (lf 8255135803)) (lf 107214597963828)) (node (node (lf 136902151184567) (lf 9150593980134220103758) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218715) (lf 936859778536783880) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050873) (lf 945866979670638666) (lf 17249050873) (lf 17249050873)) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 136352327729216) (lf 2483101701) (lf 2483101701)) (node (lf 138001260109979) (lf 105014500835336) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890896033) (lf 1098955282677268492) (lf 123709890896033) (lf 123709890896033)) (lf 3293449)) (node (node (lf 3959660571) (lf 105558217064476) (lf 3959660571) (lf 3959660571)) (node (lf 127007486189767) (lf 7248535588) (lf 127007486189767) (lf 127007486189767)) (node (lf 16711753897) (lf 936849882931986468) (lf 16711753897) (lf 16711753897)) (lf 3162443)) (node (node (lf 127005875314855) (lf 8265123222106065813544) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 936857580520210502) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306044981) (lf 9002839868166017318962) (lf 66528306044981) (lf 66528306044981)) (lf 3424633)) (node (node (lf 31339638579237) (lf 9150566947541339553850) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 101158828146696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792886373586534460) (lf 936852082492309564) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 16643981340))) (node (node (node (lf 1188989884648439812) (lf 16912449612) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953559227) (lf 115455096930312) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 7674692288364302270476) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 778273) (lf 1008923970718318620) (lf 778273) (lf 778273)) (node (lf 48933166964745) (lf 1098983323579875366) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 1098986069003108388) (lf 15772246187) (lf 15772246187)) (lf 3162451)) (node (node (lf 31338833158153) (lf 1008906378532012084) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 990902981514461258) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 909824987169898546) (lf 16712130803) (lf 16712130803)) (lf 3473791)) (node (node (lf 101717107957927) (lf 9298276011418640646208) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 828760191729549320) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 909834884116725828) (lf 1007727) (lf 1007727)) (lf 100067235512366))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (node (lf 106115557171361) (lf 882782499154460684) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 9002920912068589207564) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 1826967) (lf 981877083783725096) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 105015306551346) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 7231925408891845099558) (lf 16175194287) (lf 16175194287)) (lf 3244381)) (node (node (lf 8633913991695749628042) (lf 1135017065582231604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595529) (lf 1098992666073096272) (lf 132505178595529) (lf 132505178595529)) (node (lf 13872496543863466033208) (lf 846777892263657528) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 14631067738)) (node (node (lf 35737953558569) (lf 1135024762163740748) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817037) (lf 103359999082504) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445859000902036996286) (lf 7748569368537659473990) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 622644))) (node (node (node (lf 13892706439) (lf 1116988373152940060) (lf 13892706439) (lf 13892706439)) (node (lf 11953940561512800755778) (lf 122606686879780) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15503777959) (lf 936839987327189028) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 1466531) (lf 8043645199630836695080) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 909834889686761540) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 990883184735125542) (lf 7852679251) (lf 7852679251)) (lf 3244397)) (node (node (lf 4362461225) (lf 8265042165009354391606) (lf 4362461225) (lf 4362461225)) (node (lf 16309248211) (lf 122610311331932) (lf 16309248211) (lf 16309248211)) (node (lf 16980598971) (lf 909828285704781880) (lf 16980598971) (lf 16980598971)) (lf 131954482479156)) (node (node (lf 12953526441) (lf 9150566962934502342742) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 114355115524104) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 1098989367538319434) (lf 17249018097) (lf 17249018097)) (lf 138550679928886))))) (node (node (node (node (node (lf 286725) (lf 123157785346106) (lf 286725) (lf 286725)) (node (lf 1531963) (lf 9298167939321234718810) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 7248478216) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 114356457766992) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838921751) (lf 5100699676) (lf 5838921751) (lf 5838921751)) (node (lf 15369576645) (lf 122608700391460) (lf 15369576645) (lf 15369576645)) (node (lf 16711999657) (lf 828760191729549348) (lf 16711999657) (lf 16711999657)) (lf 3178821)) (node (node (lf 88255274414891845003001860) (lf 8265042157312772997160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928820162629) (lf 1004418178778546244) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 7674755355251759988778) (lf 16443662547) (lf 16443662547)) (lf 3408241)) (node (node (lf 167133284139048) (lf 8855401025763917086774) (lf 167133284139048) (lf 167133284139048)) (node (lf 16443400389) (lf 801717702841434120) (lf 16443400389) (lf 16443400389)) (node (lf 16846119099) (lf 8117504242315940200504) (lf 16846119099) (lf 16846119099)) (lf 11274616860))) (node (node (node (lf 1105927) (lf 119860189937736) (lf 1105927) (lf 1105927)) (node (lf 1548349) (lf 122607492284424) (lf 1548349) (lf 1548349)) (node (lf 1153045214564843680) (lf 801717705391882252) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326221)) (node (node (lf 14698373275) (lf 109956263641116) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 860288695038050342) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664419893416) (lf 1098979471933243428) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3359055)) (node (node (lf 8486285992611741450374) (lf 837765192095268910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300559) (lf 990900776048754758) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028083) (lf 7453367409167124955186) (lf 139104933028083) (lf 139104933028083)) (lf 3187075)) (node (node (lf 33538930286629) (lf 981890277923455040) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917328870719638) (lf 120952453365768) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224522429) (lf 9003002003250161090620) (lf 141304224522429) (lf 141304224522429)) (lf 102265856147496))) (node (node (node (lf 1138699) (lf 136353267253326) (lf 1138699) (lf 1138699)) (node (lf 1564735) (lf 122610311200776) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 882782498684698636) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 1319067) (lf 1117015860944044060) (lf 1319067) (lf 1319067)) (node (lf 114912455614661) (lf 936842187357421610) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788193594314408036) (lf 945870276460675108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342675)) (node (node (lf 10994736881380318601250) (lf 102259682132020) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843434569) (lf 122609103372362) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880247) (lf 936846584934170674) (lf 16577880247) (lf 16577880247)) (lf 13087653934)) (node (node (lf 100617327796375) (lf 9150566955237920948296) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 97863783038984) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 9002947964452679057476) (lf 2105583) (lf 2105583)) (lf 113261375242286))) (node (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (node (lf 1153027620231119008) (lf 105012756414476) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927719) (lf 9002947933666353479692) (lf 7449927719) (lf 7449927719)) (lf 3178809)) (node (node (lf 6509830173) (lf 819747496258879528) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 882806688410271800) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 828753596807315494) (lf 16040714415) (lf 16040714415)) (lf 3375457)) (node (node (lf 12617859212) (lf 1008919572671742004) (lf 12617859212) (lf 12617859212)) (node (lf 131956429430990) (lf 1098993765584724050) (lf 131956429430990) (lf 131956429430990)) (node (lf 17249018101) (lf 7748515317645549535288) (lf 17249018101) (lf 17249018101)) (lf 16107724912)) (node (node (lf 66524279119913) (lf 1117015860944044108) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 990899676335603720) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 945864779305205830) (lf 8658067521) (lf 8658067521)) (lf 16107044916)))) (node (node (node (node (lf 1138823) (lf 109964048269376) (lf 1138823) (lf 1138823)) (node (lf 94905178124558541550665754) (lf 9298276029010826690656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 828739301008506892) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 1098992666073202768) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 123151745187868) (lf 12282159239) (lf 12282159239)) (node (lf 56630687948871) (lf 115455096930340) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175112361) (lf 97862440861732) (lf 16175112361) (lf 16175112361)) (lf 3293509)) (node (node (lf 88858040197222780681601030) (lf 1008898681950797864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162573) (lf 1004423676336767044) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846315731) (lf 1098971775352111146) (lf 16846315731) (lf 16846315731)) (lf 3178869)) (node (node (lf 92487031319405306755432466) (lf 8855301948771138011194) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810629) (lf 936825693675814920) (lf 1810629) (lf 1810629)) (node (lf 68727329366109) (lf 101162318233656) (lf 68727329366109) (lf 68727329366109)) (lf 12885426204))) (node (node (node (lf 11208351879) (lf 138551887888456) (lf 11208351879) (lf 11208351879)) (node (lf 33539064504349) (lf 122608700391432) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 7231952416195958210572) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 10478164998020239958042) (lf 119852807847964) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8486466157489704943750) (lf 1004410480183771174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1098981670956531748) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 2751782949) (lf 8265042160611307880494) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 1099000917913403462) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 8117450195821876772914) (lf 16712114405) (lf 16712114405)) (lf 3416479)) (node (node (lf 11363464596172608782372) (lf 1135012667535753280) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53332287348809) (lf 828753594659684360) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345000124) (lf 8117459212916736180292) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 113260972589096))) (node (node (node (lf 2885902347) (lf 131955757547606) (lf 2885902347) (lf 2885902347)) (node (lf 516143) (lf 134155384815624) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 7453376395475658784780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569)) (node (node (lf 1826977) (lf 819747494782468136) (lf 1826977) (lf 1826977)) (node (lf 114362699792580) (lf 1004423674591936554) (lf 114362699792580) (lf 114362699792580)) (node (lf 13429788193594314358860) (lf 1098992666072973348) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539287)) (node (node (lf 11745452171) (lf 1135009369000722484) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 114355585351760) (lf 62128917192781) (lf 62128917192781)) (node (lf 9150697582724241866934) (lf 97863783350322) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 12885426211)) (node (node (lf 9076653869361651925142) (lf 9150666034429723279432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 891813885987192840) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 1098986069003272260) (lf 2056431) (lf 2056431)) (lf 131953073193006))) (node (node (node (lf 1155210) (lf 900812289282998300) (lf 1155210) (lf 1155210)) (node (lf 614467) (lf 1004423672578670604) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 1098955282677694476) (lf 2023655) (lf 2023655)) (lf 3359035)) (node (node (lf 15101075617) (lf 7084387486198430908456) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 1004410481660166204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8657969261) (lf 7748569350945473429542) (lf 8657969261) (lf 8657969261)) (lf 3490145)) (node (node (lf 96218744414351) (lf 1080987063388209204) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421186) (lf 7248535640) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 9002893914660080746552) (lf 2056315) (lf 2056315)) (lf 107213658423336)) (node (node (lf 11511308765289750364200) (lf 1135043453861691468) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718491165) (lf 108857557303304) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969249) (lf 8117504252211544850506) (lf 8657969249) (lf 8657969249)) (lf 109963377180726)))) (node (node (node (node (lf 1597579) (lf 119859653066816) (lf 1597579) (lf 1597579)) (node (lf 138001394393267) (lf 12818087944) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 76971719819276) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3350935)) (node (node (lf 1515681) (lf 102259682131996) (lf 1515681) (lf 1515681)) (node (lf 98531217821732469624815622) (lf 120959097602084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081609) (lf 882806686598234148) (lf 16712081609) (lf 16712081609)) (lf 3260743)) (node (node (lf 96218610196615) (lf 8265105207707556298792) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625468941) (lf 1098986069003329604) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 828760193877082162) (lf 2007157) (lf 2007157)) (lf 3252619)) (node (node (lf 133053122240674) (lf 1116994970222952506) (lf 133053122240674) (lf 133053122240674)) (node (lf 1761367) (lf 1098955282677071880) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 1098979471933669432) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 14362001436))) (node (node (node (lf 13356032135) (lf 15033172044) (lf 13356032135) (lf 13356032135)) (node (lf 68723839311925) (lf 111057050353672) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 828739303156154380) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 270363) (lf 1008919572671741980) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 990896932522786854) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 107758045659172) (lf 16040943787) (lf 16040943787)) (lf 3244369)) (node (node (lf 31338833174537) (lf 864791188308672564) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297806) (lf 111063492919370) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 891810588660383794) (lf 8121147479) (lf 8121147479)) (lf 3359103)) (node (node (lf 93696104730989123407855654) (lf 8855446067257749012544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346977352) (lf 990883183660941320) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1056891) (lf 7748542345840383574084) (lf 1056891) (lf 1056891)) (lf 136350717116456))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (node (lf 1564847) (lf 860285394758287372) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 909804096448970764) (lf 7315693605) (lf 7315693605)) (lf 3195187)) (node (node (lf 1826971) (lf 92364077432872) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 1004410480989077554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 120953527566372) (lf 16175194347) (lf 16175194347)) (lf 3391835)) (node (node (lf 15771984011) (lf 1135012667535654964) (lf 15771984011) (lf 15771984011)) (node (lf 12396716465226540220488) (lf 1004423677142073424) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13872528070710259515480) (lf 7231970454783723536440) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1597516)) (node (node (lf 35737953558581) (lf 1008919572671742028) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 101162317971464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 7674755370644922777670) (lf 2023615) (lf 2023615)) (lf 12482723892))) (node (node (node (lf 11745222795) (lf 1116985074618007580) (lf 11745222795) (lf 11745222795)) (node (lf 1663171) (lf 1098983321835044876) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 828753594659684388) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 417827) (lf 8264979106917989695528) (lf 417827) (lf 417827)) (node (lf 44535388921869) (lf 122608163684412) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952529) (lf 9002947947960004640806) (lf 17248952529) (lf 17248952529)) (lf 3342691)) (node (node (lf 1071961176664260750) (lf 8855301946572114755638) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222074355730) (lf 134155384815704) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 891813888537444408) (lf 16980599027) (lf 16980599027)) (lf 13086851124)) (node (node (lf 12416639145) (lf 9298167932724164952142) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 111056580591624) (lf 16980353243) (lf 16980353243)) (node (lf 17249050865) (lf 111057922883658) (lf 17249050865) (lf 17249050865)) (lf 123157516910646)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (node (lf 9224227824150620029098) (lf 122606686879752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564942032) (lf 7674593209172499939340) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326217)) (node (node (lf 6107144219) (lf 1008911876090232860) (lf 6107144219) (lf 6107144219)) (node (lf 113812943986823) (lf 134148203995172) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664420122824) (lf 945857082320945188) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3244363)) (node (node (lf 100617059360903) (lf 9298140890235679752232) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 1004417079401119814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681444) (lf 7674692309255023198258) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3449251)) (node (node (lf 64325255864371) (lf 8265042170506912530496) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215052822) (lf 107756703219720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245789) (lf 8117504244514963456060) (lf 139105067245789) (lf 139105067245789)) (lf 16912449564))) (node (node (node (lf 9740205152082650513412) (lf 117661569302606) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 139101174472891) (lf 122609640030216) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 7305793435686459179020) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 221207) (lf 1008926169741606940) (lf 221207) (lf 221207)) (node (lf 48933703852101) (lf 1099000915765919782) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498567338) (lf 936857579513495588) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3195219)) (node (node (lf 3825541129) (lf 1080963973643681844) (lf 3825541129) (lf 3825541129)) (node (lf 44535523156041) (lf 990902975072010314) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 8117477217419641045042) (lf 16712130791) (lf 16712130791)) (lf 3506559)) (node (node (lf 101717107957911) (lf 8043708267617806041160) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 882803388063301640) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 9002920942854914785348) (lf 974959) (lf 974959)) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 136354475212896) (lf 11476885643) (lf 11476885643)) (node (lf 869299194305118368) (lf 1004410478438940684) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2007269) (lf 7748569336651822268428) (lf 2007269) (lf 2007269)) (lf 3408183)) (node (node (lf 1564815) (lf 1008898681950601256) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 122607492595762) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 7674647266661679644710) (lf 16040943823) (lf 16040943823)) (lf 3277149)) (node (node (lf 12684976269) (lf 117653516156980) (lf 12684976269) (lf 12684976269)) (node (lf 132506252353743) (lf 115461539430482) (lf 132506252353743) (lf 132506252353743)) (node (lf 13872528070710259286072) (lf 9002857885863061717048) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 14631329882)) (node (node (lf 66524816023607) (lf 1008926169741606988) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 891820483057057800) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 936857580050448454) (lf 2105473) (lf 2105473)) (lf 13825065012))) (node (node (node (lf 13892968591) (lf 100059182432284) (lf 13892968591) (lf 13892968591)) (node (lf 11953832472922519257092) (lf 122607492284452) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712081639) (lf 91265370996772) (lf 16712081639) (lf 16712081639)) (lf 3473729)) (node (node (lf 29139809902597) (lf 8265006128515753967656) (lf 29139809902597) (lf 29139809902597)) (node (lf 59929625469003) (lf 909834883244310596) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 1098969576329019430) (lf 7852679219) (lf 7852679219)) (lf 3260781)) (node (node (lf 7583686697) (lf 9150485880549023481910) (lf 7583686697) (lf 7583686697)) (node (lf 133605361377491) (lf 1099000919389798492) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315739) (lf 8117477220718175928376) (lf 16846315739) (lf 16846315739)) (lf 1008916278633300040)) (node (node (lf 136902151184553) (lf 9298167937122211463254) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 990906273405468680) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 945870276863344720) (lf 17249018081) (lf 17249018081)) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p25416 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb613b82ec874b102c1d243a788160e9a130c25104c1098e128826284bf094412f4423880e108a1ecc40907b10f5620483d487a710241e943d788120f5a210c4070841107e203841e884b101c2124f0984ea3c22781c1fb1e0539162058e449cdf03f47374e4984aa39220e1c0f903853c6622f853282ef048c094847702ed3c5e23981289e2b198c366c6f10d99198638f86609e27148c1418f118d1e1c4a787c0eb04c93c360178f07024d3c2e07680989e1300dc23e82ae9e0f01ec03b8018850709ac1414f058886004c0934f0384aa150c04581ce9e030ffc2f984149dff0fe42114e9d869e3a7268ec0a31a393ba60468ee89dfb02740574efb81ce3be637980af0c5b1a14316441987fe106277bc47309493bd626c84d7089d072e12a808b03953bce2ab8ef18dd61c7638f871c9ddf11cc2504c5d85f60c5462e4eed8b8a17342d54eeb8bee16b2774c40b0a920a841d54ee78bee39d476f844e9dcb09dc25e844e9dc7101c07685f90845088612982209dc303b4211464d8cee193276fc47b08ee177210fc14d043d063607b818c9ceb17dc73a461d8dca187276ec08b03a13b6e07c84730249088e12982229db3094c2be82229daf178428d859882f3095c0bc4ed582ea3b4e27284e1089d0eee1cc83ba884f0d84301842684cf181c1334c5998b23b4c62482fb18e13b4e62c8ed305f2312a769c2ff18b3316c62c831118813b4604683a886030c0417e8dd09d9f008c766414b81ea01440a54ecd88aa0a12347c6e50d1d3b2e06380d101313b26188831317293b1e21f84410b113b1621b84390b1125e623e89789d87181c07782648e0f1cb439787069d83179c12d4ebf84d60c1c22a82809d7b01247324ebb88a616442664eb99c5e18ca75bce950bea1772757c6071d5d3ad62b2856b0bb93ace02881488cab1c9c32a4eb182fe060c3e04eaf880e03bc2134ead9d5a116c22b8dd49d5b32ec2298cbc98f304ec09a8c789d573aac6e284591c1d3aae22984551b8d06e612681b89d5318543444ea7803e0a02752c275006201fc1574ea39b820c447024ea19b820c546304e9f80b20ba274ec349106102b61ff8417015a3a6e3748e998e5e18a274bc08d01313a562bc8577089d3a4e25a84e8824f03e40934e9180b20baa4bcc0f912f13a2e6298dc51d1636d2629cc5305fa0bec6324c539be20c546294e8f97c6300417d8bf49d1b09441334e8b86060bec6214337881a01fc19b4e8980b20bb2743cbe318020c545c74e858972113a741ce831b8a0c4c6324e8386220c5c6214e8198c6382c18a8dc29cff1a04377c6f10ddd39f612185ac9cf7022c07581f3013139e62ba80a1041d39de12985851ceb135c2ee4e6f8a26065a730c4331cc21332726c46b005a0a5a725c1310dfb0414323c03f0c3718d430ac7290c35184626e84f88c1b10e421e845108c2117c6508d8f1ad2364407880250c2a39bc72d8d5b1c9604240d28e751a2e1a1c34581990c1a184410382130c8e1bf468184b1028e05fc2644e4b88be363c2308d691c9a392c0378c368c2b18ec30a868f1ceb11846b4845f1b1e392c61b826b1942009422882851ce739340374e6f88c235a465080251cdd39c6007806e9cdf11440824e6d8bee16aa735c105099639a672886369ccf163c18b84cc9ccb006c18780689cc71a4c3434e618df21c9c37a4e5f81e200840844e5d895e132272dc0f11cb306b40844e578962132272ac281099a394e3458e518e2e1bf2727c1ad0b221492726c2fb062a35f402c8c369c9732840108d9101e2114421e843904d60c547268e4b0212345c0d681991ab6081c1098d03009212c40a586470c1a1a1c1424e4d862a09ac228863b0c2a1a3c1424e4b81ee114422f8ca11b2206940844e498a9a024c0e7469d8d3a1c9c3434e4789d60d92722c54d01260ea2721c5630ace1772720c4db09f138fe26e81789c7b157c32e87390e3138ee2bd83d49c67101c21344cf84ee38ca0e1c4730282070c01981288997133c21584ca9c73025c71bc09501c538ce25e806305d5001e00380051c650cde27383369c6b095c0bb45b5881a139c19d45b38b66170c2da4e1f81fa387a719c4ff0319191620683368c2f185c32246998dca1a62718c7270d391a4e30686929c5f1c9c3234e2d800e000c25881488d87023407146138c261b0a34ac4611c55183e30786948c971a7c38b86c08c9319243254e2b84e60b3414446a388be118465e417384ae05ca324c6150d45190632087290c9118fe393863e9c53024400c4e27811e0062712c08900310996128826492f300dc094472b8cde1ce439548ed8b96171c0a7817683b307640f281d703c623b20ecce2512f207644804e2583b6079c4714e2386222ffa70fc509032d34460458098995f32bc6c083151ac532be18182fd1ad904160788104991303e422081910255066e0cd8d11191232bc0ce8d229a3b172c2e181530445066e68e81a90336069c6494c89833e06ac6444e1d8ea638743b34d119a22347668e81a3035a321a68ecca7034234726afc1810f7d344664a8d11034a357a4ebce231c3e20841a8834713ad388e41c882b1c430d2c19f88429c3f0d341a78343138138760c087469c37172c2e48e19805e00cc0714e1783021f4213fc26b04fd31ae6358c6d06263842635c315062231aa70ac0e904b5) (q (ReplayFast.packedGroup 6 0x27f445483b1138e0f7c4e848a991520fb44e149fd876a0ebc4fe83df14013f1e04983ac9bf714dc2ad4dbb98b20c046dd83151bf53f166fb8c6d05fa37327e1c3e907d60f744614fc186f20e92635cc6b1b953efe42f8341108d3dce03e84db1ee53ef62e184f893d73ef44f58a0a9f7b217c1a488469f77139c03f83389f2f021c7cb4fb98326066a7dbc66f04213ed641d89f986820d2c41149eb93d60d044fc466390be218c1a7883a8953075c3fd44a7894e10d425440c5810e14ec062866303713ece03d811f02f13ec61bc83a89f33139c7cc4faf8c0e108a7d6c5710b353e367c680ae9f573eac46383ef13cd3eae1f683e911653ea635686ec9f4f062c73c4f9f810e3e7a7d2c09307553e8e20a8fa19d9e16627cfc403049614ec0c581b91f3b199439b4ed58bca3b527cdcf0702f13e6603f81789f2f14ec0dc4f4f9e9e1aaa7cac60708493e4e06986449f2317142e38f809f1f1cd40584f8d8c5619ca314c3ed0c513e2e0a78e349f1302347594f878cee19ca7c2c1ab19953e0e06983d69eff04540ba81730baa3dfa7c0c11502f23dfe06c81d09efb0de47224f55847a3d527bdc14d1e1b01fc7864f7980d2189c34843c188f20ab21cdc677013e15c4062839b07813dde71280989eeb054c00c4f73853e0ce27b8c62b0d013dbe7a482829edb180c7194f578bee18427aacf57029a099406380cb1ea93d4e04e8f529ed702341d54f5384663d4a354c6d70d513da62a285dc9ecf0b4c7b2c4d5063d3d8e28685dc9ec318141324f5f8d021bbc20c4f5d8c0a3c3a7adc3ed0bca105a7acc5fb1e1d3d5e0a685c30b8e088c0698f369eab3cdc2e782229ea715cc10846c388161b0a7a8c7110cf53d3e365839e9e9b181c79a4f4b86f23b427a4c63d0d213d1e2ba82d307853d160a884be9e87389c0e84f4180ea0c8279fc6051e693cf62c383d89e6b03ac79a4f3b8116073a79cc06f02c53cde0a68e349e4f13142f183ef013e15c4169859b1e4e0f0a79ac1fd1d191cd631687349e6702842ba82109e6305140b14ed59daa105a797c473024d3cb626d8f089e57134c18f4f2988fa0ab2793c6770e653c9672f8f239cd21332790c0a70b0e0f5a78fc29b06723c762ea83aa9e2f39fc20b4f1389ba38d2786c4e71c693bfe03381629dcf184c3464edd8ae20f0276ac59b1d9f1c44374426784a2099a766c6310dcd3b0622c8f129d670a6c1d54ea782f238fc27284a09d0701dc0b94e8189ba05d273ac6750de5399e28981989cb713740af81749cab1c442ce4e4f81f23b9a725c26b1ca905de07c81769c2b03e478b474184aa3b7239fc2571da902b607380ac8e7b0074725473b81f23c3239cc45b1c9d1cbe2298e668e5b3a0c7404729880e3bfa180c30306011c9e18a8ece8e3f15e473a421f84ae087a38bc2491d811c2e1358ecc8de309ac75346e589663aca36cc60509f10b7622d8e5a820303c4080414781ea051a0a4c0f5029109be13782dc882f0ffc20b429184da0a4214bc26d052d06ee12681ba822703cc089411181e60442087c0f3021d0b6613782d8836f09340db410781e2041a081c0f1020504260788108831f03dc0c746858492385212dc24904b50a06135828084fb09ac13e428584d60a121b9c27106e50a4e1368292852b09b414a429984da0a621b7c27106dd0dde138837686e309c41b843c388020f0a18fc405063d182e342860a8d071a1434146758d0a19d2332c6850cc9031637880c48c571bc431546af8de21aba33bc6f10db1194e33b86528c7b19dc31e46278cee189a30fc6770c3d1b8637286e08d731b9435c46258dca1892362c6e50d891c2638587088d5b1c2c356465b8e3e196a365c71f0d951c46397872c8daf1cbc36b46718e5e19c2318c7390c611b2639c86c88d4f1ce4353466f8e7219ba32ec7390cb91c1638287108dbf1c1436f46d58e0a1b52335c7050cd51b7638b86dc8d6f1c5c35b469f8e2e1a7a328c7170ca1188e38b86228da71ca436946b58e521ad2334c7290cd1193e394864e88671c9c219400d8e4e003235ec7270d79170639e85c08e6f1d042e046f78e76170237ac73f0b8118c639b85c088671bd4219462f8dee10ca062c62f0189182e31880c4801b182c006462981ce0ffc20b86e90e5e18a477e4e5981e2114c72c420d84960832107c24b041d08461258210878310041e0439d88060e721cfc403073d0c86202832085af09bc16b42db84de0b6a16ac26f05a90dd61388374882b0ffc20a441187fe1042209c3ff08253c060748f009c77102471d4427880e109a133c0ef04cd3b862038ee09da3102c7684ee581f63b920a5c4b302953a7e13b8e9e8703144c1c04e8984ee3a2272fc4571cbd39e61258e789d2309dc7484e4d84da393271fc2571c7d05d612b817482f7095c0bd433b881a0cea144c27305110f4620483d085df09dc17742e984ee0ba2173c27705cd0cd62068334866710341994339881a0ce20e6c2550399074612a81d083a709540e9422584a60892094c0f90251049607c8124825703e4095419381fa064a0cbc0fd032d3c6e13c8380824703e409142ad84ea0ab21d6c40b07590eae20583aa8753102c1d441cf84aa073a476c07711d9065607e8194833303f40cc415d81f60572157c275055d0aae13a82aa854f09d415342a984ea0aa2175c27705d5) (ReplayFast.packedGroup 6 0x11648004fa58a9a3e92867c46d08de1772866c4610511432e29c81b8a193015c0298e34a18f105c7d48320a18b17542e785151de9430e221843b093d430601a82a8a17f42fc16082bb1b5942fe5f782b317c942f623a82aaa17700c40714e219c4220dc1a28830a17342e41a8834b107142e642e834d106d42de08d81d0a16b36cc0d28d24a00b04c4802803a9427284c52d50b39ec60662858c3e1082942861d890a0a15f1b7436050ad89be113a855c5cf0c893ebe0778faea15301841e482ec8c37186c01d507b804a41ea853c5c70b9e16aa835c60120d5429604f80b0a147039c05740b181ce02c2850c5eb1bf5276617a831b13b1276e205840907d60f844ed48bb880e102c20488ad11760f7445e509f87323fda84ec5090a651b263648718a1370f9c45e400180020a0a84cc2131c69421e1a48fa0a10b102c20690869d733ae40a54ad9881610348424aa58816103456c8f091549425e205840d146a3c2450f50958c6a0412849c0f502da1b92848c61f0d35423e31e8102a11b16b41fd508b87ba2822316c62d0e6d147e2c7851e8e7b00a439e508986ce2cca843ca7d1e122a224f3c8b307c2279a842caaf1e122bea841c407081a0d8a840c40b081a2ad47848b24957f102c2068abf1e122cba55ccab91e122ca2827c45d209d41fe204840d1d3d0a56016846b05290b6e778855e80070bec25786c10c261a7c34682db00061c2a4b0c963110e0f844b0507d85fa0a1283dc2851e92413a83cc409081a41de03184bd05dd3f9e284819880e7101c204858b07f501c6038807300190e062058409070103760128fe70509033e06e80cf013141d61db86d30d1128062ba8a011f4d41ce05c8418a0e303a42f9857107be08dc7f78f510b3141be00d906da00a01121c0c2790701088e2c380a7044540e62578455207141ae07582011d193ca601b8f28a0d30d7419c506783ee0742832c02d0221418e25184a509b63ad282ec47320b92aee181804b15751b1623882aa8cb31b1432c50618af60f42723c4bd05d901b6187806c85b312bc18182d91c8e132282fc21303310b6602584af05b141760de8128a0b715f42d642d986060b6282cc08d074d415e18a82809f8f15347e35055886e10d419182ab20a7003c175504f804a0422824c021003a2e2a7fac0810342063c824810894b30954128812d1fe9284e22e802514ae284c0d08a59208a413c536505188ba0094082504fa09e1174012903b1249413e31d868f050a0c445384a1394ce117401281090c761a3c14182c3142541362f6825b209741042ad50498caa18ca823c2fb14e10dd60408374a08b094c12885a904890dd62808374a0870bec25784cca0831a0c392502395062a6c22a8a93124a285c8158029058604d4811503f8596127a81ec63f022140ee0978104a0730a1472984c8a06f04bc4925035888e0652819c4b10e5d40c6081902f9cd21322816d02d0c65295652a901514c140b671882d8a017041c7a48280924b402c492502b804a007c50b50299d520a0a813c01f204540962238532a04740441415021804a3dbc083501f8056010280ec05702b9406e0248068a0333dbc0825017a0220a02323c02b0c8d40561298257202712f4031815ca0231a4430f8040a01f007437e500b81b6033412a825720163b6a806c8110f8a060441c500b82820262804c373200f184c34b50058c360412723c3191c8d27e64fc8e211051400e23e803702552af617382e9087e003c0954abb8c7618940344ab38646133a556c3c51d112aa602884b305b52a8e72884c694f714240ca494f8456253a492c92514f5287602c806e8c47188c31b4925924a04b450e801d154618ec082845715752a8e50e801d15661a3c5518aad08ba4002551cff115462aa40d2839315792ade004803a9553400c5568ff11546094c12890050c721c141c9838f157a2adc22d84ff0a4a162c2c98245155140164928a1d003a04b40805003924a287400e812d08ba041c31d868f1566400616182829107220c440822d11253ffe01582969ffb11c41564ff78a0202041b9492584a60954492819315452a9e7fd8108924b29ec12a82511fee09545538251126e233c12b817d12493fce27f8522954f29ec50e813b04aa094c7fc819315462a9c50e8569157a13fc53d845b003a15447f981071ff718e438285229ff3036c0668098954f3fcc12a82510fd2081455381df03c2234a7fbc19d034a2a9c55e8ff58ad208127f9cff11546094c12a825114f606740d281a1154e2af455482050a5a09127f8c25304aa064a7b6c35f1ed93fbe11b87169fdb092c2b986309fd7197433c4fe9804a09f47f3cf4902093f9607d80f902e93d8e2888f629fc714e40c581db036d3f862b9859a9fbf146c6c54f8b80323c1c7c54fdd8a5614c476941199c6a05e40a88119089d3f6e29b83b30aad3f6606883d89ecb01d47b24fa187be15c42f280e71eb608ec7d04fd781d6097a7eac01d027a116c0d58fd38082186c083427f8052007c0208ea904fd3f46053858707a93f3e2fa852d0ad93e8e2f28fa29f9b17fc2b64fcb813a15cc1074ed984823b627cac0ef1f293f262a581d29f6f171c70d8178837714ec04381ba9d9f0fb40584a018ce21bda4fec45d05051676767859c93a338a41d549c780ae03ec00c49c3813a08cc2b98fb69153))) (q (q (ReplayFast.packedGroup 6 0x8ac4a64899846a08a444c4fa98bb6173c2ec85c72351282e50590fd137525be25a82ea92670604499492f830224ba495c96f030224aa355c5370d551b2e0748fa88d570a3419086ab0d4e1b2c373907321d146c62ed85d9235f015402980e2a35b1ebc1a087aca3571ecc1a287aea2ef08540c9513f80620aaa1cfc537051a44fc1cf50ed83163e5a48cc921075e2462367c3b301773d3c8bb80bb21da1b3a8b1c5c70baa3dac211847522c546a676f812a9403039c50051a789b6204c268880f076a46448c98814a34b076c3f651a3876245228d0c3b50825467e28b855c9fc31cac7f0519d87d620428cdcdfb0a721fd2766c3ff1d9a42c28c3c57107ce027c8c340ad87d602b28ccc5d520d2392404990bd0a260eb28cbc4f51c6546565d9813b18f943ee23a90fa9f530d1414684191f523d028c9c4d909b617542b0808d22d20eac77a80110555464603a83451e9d463e076842709b2136c2e385d51ed6458c211518d81ca08d412d518b82762ed289bc1e5226d462619f8f668daf10147a385750dad461e05787358e6a3b5a047c1cf039a023c093518586f60ea2132c0c704c9104e2f08412a30710547d186eb0b761c742ab47218bd2146c26287210ab146060c586eb0dce19843378fe302da0832209c0e7082545fe29585aaa2fb03e407e81cc882708ec209517b9cce3912209c3ed0a36104c20a46d78dae1bda7c6c46d09413d6e7ad8233013a3e328bcc46d093d42b627190aca2df171c2ea916ea2ef021c87451759b1e35a418a8c36873b1c741ce85171bf545ce08b8038a283075c8a051718a263f1a8b7c2030a5215b28b6d169089d45ae1d483a501220aaa8b4c27904ea0e92289c0fd04f2144c227453b83be43721cec53b010e173c2ea86cb0cc20e747cb836d0b73062428a456186f63b422aec5610b7215728b3c37b074945960768426a2c717541539161870a3b428afc3b31e9d10462f28410a2bb023489251598a3617ac8ac4f1781ce1e3a38bc3e9046e3c5c38b514581d208d48a2515b8e3a156205cc53921ba062c871871901721974865441187d210428acc41108271bac374871d0e22156c2dd8ed6816302c42095157862e311a354cf470d523d9a8aac3d901a20eb27a7c0871e9d454e39a80ae9e9f0a3429d8f4ea2a314e4871514f8e36156a7dfcfbf107545363e383410f993e7604981d2940308ec891459d8bd6146c1f6872704761672126c24d14013bee77d84169d370f8486340b19d3602c20ddc24d0a763e740dd514b818e0f527a7cf4f064145261f682391cfd45161f59144a28f17cc8a2cf170d091c6e388871aa2870fd41eb5141846a43f289fc0c3064144f61da834521f9395601282849bc7378c60046ed8bde1bb420c4caf9caa19ea619ccaf187630bc17d8c32a277117c2308beaa2730bec5c48e9117a141b600e906ca26f08d473f51359bbe0adc6e0513385f61c2a816c02505f640b408241d18126074281ed03d0c6544c62588e2d09912a8e55186369c5b1be43818e2f0c7a38b40824de39b8a0adc6f1506588d6419271ece3d037542566b28bd3056e35ca327c64f212944be07282390e2d44b636b867aa257008480d8bf18c46041205bc0b5180e2fc415a8be8816b02d46d882bd1b9902d615b82c31bd102ce05980b701693b3e2dd85588c5b0ffc3168ecea2530cf471951278a361c9c778855898570694615512585160eaa891c3ed0e4e3a6c05a46298bca18a2890cf091d4a05ca88fc2ab00f605ca88ed10d006e139c85e511b8fda076c3ec5119806604a25ccc13f02662e6288bc3f31f5d445673381d2a22732ec60d82fd198944468889113058a0afc5cf5113996a0b0c5d15111974a33241608cb6936726ac4db83411365443e0538224a21b00dc09340459d52011263fcba5026a31fa885c31118212116422885d068220e2884d10904b543ce5d190f319694426820855ea1cf173c2e390e6a20f08540cc51058ae63e7a881c5e10a36156a880c1c301c543fe667819f191943c664b90f117391a6635787228c8307f410084a68223190408846438c861a6472650f5a1ea43fc5cf82b5174143fe15e82c3196143f60748f5ea1f70ca401b82aaa1f30d9487bc0ed1c6543d65d28cb7056e3302879c2b7197d409e0159026a1e30adc64c50ef8d260a5a876c68304b540460149010a1d703a487150e9851a0e7a780c23f033132ce07483b51ebd1c8665987209cff3c0473f86849ebf17cc7af8684a1cf0fe42d550e589ce0d9a766c5751d99438e1da90e185b6106286fc11520cd437629c855ea02f007c80b46ed8dda32ce38484f29827304c65983031821304e18a82fb1825436e6ea8dfd05fa31d2802c01d200940c622b90309feb14047fa4f8b9fca3e2a08cced30231031620180c49f7b173c7de50d988960062725c4551c95284e7f88a128a3f114c28f506f827641ba036c01b00d940e617d90389d9f039c7674629846218a2858c0e7216142961f090a4a1af0084082507d804641f2821c45520853ede03d8fb69ecf01d47b34f4781423d1a86ac45d21a942de3028e8ca0d3023c85b50678116419a824c4db20d13f2e01290489eb708cc7e5472781ce3d6a372c0ed1d2d09ae135872681eb03d437246858be61a127b9c35d1ee543560128280a0f7117483d50d3809243462588148a003) (ReplayFast.packedGroup 6 0x33e426d919909ea134437e8f71068a1b2c0f28fde868b207440787c11026206440a8075068a17ac3554fdf89b646c2365c82d0fa2211c42f88510be61b2a7b8c7e90fca1f643ed87bb0fbe1f842f586ca99f3198c44c90d920e60a54021839d1d7633e40f2881b06a20dac7b84fb5a1e606ac6e38de5056e300a7b8ce090356444273fc24502c133e623691889257171c49586fd01da38cc27a8cf89257171c49580ed232e12a402191a8925712a40218e7f091e13d449544a98952446c40e44a9895207940ef87d4895312a43f4492b89b63ed449587ed0f82469c40c492b89b63ed426b82891d2227e46bd8d891aca0bec41b88210fe214e44954e7f852a3aec73f81e5234939fe14a90a511323aec1ce90d90b9e171c1b58f710b5a089c73f878f10361fb4073835122a13dc644c839d052a3dc440d881f06a23f7a7b8c2951ee214e487151b19b0a27e64fc8e2110411636318858d0aad438e14a90a5073a226407490b921c54666236848f09ae136c8cc51898cc6183424f51418fda3dc67b887f8a1d720943e4883f10664624425492b8bda43aa212cfb5084a39fc3f287f712561e6289ed13d046e08e43c5513d8f3e08d43f54425884a45048d887910f3244f43ca51b181ca452488485390fed4506424914110c110968e784252282452411b878aa28320bc3fe879f0fd60d148a04fb5903a1fa43ce87fb10be3ed48a044258f2a08e442440c7818e1092852c5ed0bd2206a7b8c1810f793aee75d87ba9e2f1e6c497881a9d771f9c0c087d89d371f543f087eb0fae14e42018fec9d271f4c0c08864930f0adc6f540438b8e010c4c384f521ed261e0fe89869c2f0d6c87b4d9d9ed60ca471949879c3a010c0768e71239a261a67cc2950b8e17547b8839d076603b471983291ed61da24c3c09523620062497c0e5238d24ae0728539238d0e76407839d10551da63b487c889d30d3c408404380ce010c0fe81d508da1bf424d829509d222668e2885c89d313442ea83b10bd61d943b48ed11ed60a2c14d84e9096e0584113887b0f1e206c40980e706f201d41a48e9b102d21ee0c086850f361a041bc862b214a215a3b4c8150302213a3b2c7c10f761e243e4918d046a3b441bc86810f9618ac85246fd8cc6123c37e876510520ecc8c9884c8ecb0ec41da919310491bf633185d5105a1da442f876b075e3bd42b088508cc70a54331885d076a20aa331d1c5076a203c1cec1810f850a5670b8862808707f4497849b092a0ac40a081d508da04b42ea8e1d10f60b2416681f71ed61bf4331829509d23a4c25b8161044e010c278898710ba206c0749108808737a4021831b1bed0a5618c804309e226dc43e87650ff2213c33e839d2159010e67c8de9180e00a402182948dfb381c6648bfd003a115c75d86fc90f724bc24d82b102820754236812d0baa07dc43d889909d23a4c25b8d9d02c2218c113885d10361fe407491b291330b3c0fb82b103aa04b414d832d1b3a218c4c389b70abe1c94341887d90361f9c8c6879a90f707dc24d81d5067a0b2c7b5887d113221ec4958818913317ac44c87230dde10644e8c0e91e2d22662af90dd0a6e1fd243ec87d11322072497c1fd08da04b44e8892ea39f1f9411a8798a38f08d488451c58f9a060440c4e179c2e20724e8c48f09ea135c26d89d0a36b2e9415d8cc093a339c41448e910556274444f89f9104136766ce91c6a36714e48844d9da36624c66e08e0705f637b2497c46d025a3dc483990d9093e0dac228892f10560c648e2492f828207540968931125e471c1a791b492630c64498889f22220cb46ce51c7a38e46ce27891b2a39b005403751cb86ce0b3a8e4c29f0071273e2ea89cf0332073a8e3cdc11c0e332422a8fe8a38b227c888832d217236728bfc5cf0b8e45fa8aac5cf0baa45528e1c4af206102c604e80b0a38317c412d508b80be448a507d08b141d46fe2f6825a9f570f844d34a0f9f56283a845cfab13de3eac84551bd9a9606846674d1f9952347c0d28da2a37711d41574ed5898a3b524c7cf75033122464488955131e08bc45049b78bd617b44db51098bda44228d9ccd31b9a11748d951b988ae46de015900ea36b2ff47038cc91b0a115c39e814119e140b60198fa89d7700ac0148cec9b3b2ff46e08e071bda382400e84af05f640b408280510c6e3424728815f1d763672498c351069a24c40c089a8a367301c669873d19f1261e29b8539130d46a63069178a33f02d460351359b9e06946965123896e057244fd0bf226a2ff243dc87b113d436622f9178a0e711848bc48a388ea0a9a43ec87d114527466648e071bbe37b45fe8dc108ae0adc17d8fe8817714e405d49cfa0d243624e4d16913a126e61148235046e226a4dac0fb02c5267e22b906c925f24bc4cf49b383ca25fa497c92f139126c62f685f1139d26164dc83af136924ae2f681d51256463433e871d0a76157c29b8984934726cc4d189b1068626a24d1c349069e268a44cc1d511321fa2465c0e72245226611a889890fb21f40c088ca90f721ec4624f718bb6173c2ec85c7219e45e421b84e890f7060443d499d813e02744ce40438d36187c0214e7f9cfe1a141ed867d214e1c748cf4a0b87de0f9c4ef494d8a62429a49dc537127524ce22a90168157039411a918d1ee202aa44cd0fd1266282a448c8991122)) (q (ReplayFast.packedGroup 6 0x1f8c87180a508320f6437382d10d4e3d923fbc55b03ee175479d818920d2419c14780c509b6171c79a80430bb6173c2ec876b10be20743f48fbf0a3217cc074878d10161b5c72785090b560f6c20b86e70cde39e487088588daf26d421c898f02c5156e43d828f018a136c02189b50b8e3cd426887fb0ab61d8c42188190fee1f9440384050bda14e4114824d10aa123c8708ef48ab71fec43d828f018a010c2ad85c71e6a1fb429c87ff0f82093c26d88130ea617ac4da84d1091e3bd4408917f07ee0f6c36b88168ab71fec2e38f35095221ec06284db0086438c26c84d7136a171c79a85d5091e198c2f586ed01d2156c1138f5e8ff7171c79a84a910f6031426d84d10baa217c42387d1103a1fa440587fb1f7e01d42f980e9031608a412d867d0d0219843578f9706424574428487ba2a20a3a374c6832319198e2b0916c884b3bcc20c428f851e010c2e38f350df90a3e02185d5051e10460fb8662868b084c0b1428f851e031426d85c71e6a12a41a2881921c6171c79a87d9103e1ba43c743458822171c79a84a9051e0d1406284db084a1f3487187e509b6210c2f684d10baa1e648c686810d5e44947a044258822171c79a84a9051e0d1406284db2082089c87186850d021abc37780e90bda136c26885d5082e0eac1458d5f0fa63d0442444118b8e3cd4254828f018a136c212881f10321f6440a851b0762428439186ef21c6104440844258b8e3cd4254828f0bda109443d8861109a146c29b8799210e463243dc5c71e6a0a3c254804301d221ec0b48227237e43f434083b10dde214c393879690f7031426d90e2884b12a4212428f818a136c02185c71e6a175414781d50cc612a2376c3b10dd91bf61228168884b1f943f5878b0fb2468c3f04345811621ec0ea808b011a031426d85c71e6a010c2688169044e126c37e8425068921f674d8162818b171c79a887d018a03b4021872918b20a548528ebb09a21aac122857302ca3a6c046808b0ed212a47cf914090fb03140219171228a21f28b8c0ed1a2307dc688487d8b8e3cd414a8ebb0d56429406284a9228214e48b8887d01da171c2688e33201a0cf43905171852a450429c84a91d761aac28d90a5210f456c33e4e9b8bb6176425b815d2116016c0714673a19602fe05f820e8cc73cec28cc163042605a2062c5c71e6a226474d86630d56171c79a8c591d760a540218dbb210e467402189b50b8e3cd414a8ebb18b236ec84380c5045e02744e884d10baa146479d90690ce6058a70ec3f70b5519ce73381890b8e3cd462c8ebb045e02742f58e1d136a173c2ea81452026422c10683d90ce6263c40b86ef0ac242c41d887688a33206c3e08ebb052a17ac1ff84a9228214e48c0824d082e205c27883f71b2503162e38f350f8231646dd822f013a274412585eb07fe387426881d503ee450429c818b049a205c1fb90e1129a42b44098075018a1da40468518a10f171c79a822f013a17ac2ea81e5231a19f433c86610cde421c8a081f71e760624798820ca10f14e40c58fa71fc606e47cb820d01061da40b68fb10f95198e2e38f351d7617543314e9b8b8e3cd475d85d522a21aac331c2950a3622642f589d11b760fb411d9183052a226474d881b0a360ec43318769011a3e247d88813210e205a74dc3ed0a360794838913707621da40468fb11d36215a8a8c043228b09040b44e998a7245026ddce990f35357e1f683e90f2531666af8808860331646dd8301062e0c4c6de51278eb20d043ab428f90be0a3c3f4511b8a3641c2871c49b13f143861fb917ea083010c0b44caf87de32ba816d0410ab91a6614683b30d3237ea7f0d04122053f7e40f823b0fb11a6634c8f408dd30fb411d87270dd21c4476b85bb0bca449a78bce671f8d044e01681129d37205c0c087ca9d33446c3c74d5f9abe1ffa4bdc97b0f1e08cc3ff4e939fc23d4a730c05702c12296117823111491e3611a82290f191b3e2f687fd1092214c41785390d9d280611d918692f708b411c878c8ecb0fbc41b4751868220f23a7c95703b625ea38bc0e908311bb63cb8815106645143f0455b8bd6173c26880e908321bac38e86ed1dd6145c8cd855a8ddb17ac07484190de61a0c3738e9b1ebe3fbc114880c8d573a4c40f451989a217543c787ff1f6208bc126881689d313a440d428f881e2074433883b1f7e03a42f98716816717cc8a240438b8e3cd402140b18bd614dc1d890e080871aac24d82951c3a1254021846d00ce175475d90a50eca12a40f28f3b19f2206c3e088990f1e02c43b48ed11fbe3b2c2898e67102612dc76c8349140102c623683b10a6e07943a8874f0baa45f403384d101ce02c4856844f102612ac25b834902c2106437682270dd61b9c374871d0d4e3a642ab8f411eca147428d8519051e02cc17f8e608163039c033819110221ffc1a783eb045e02c23b2c6ab09360a5402187651e1633e443dd02d02851d9644c90a51d76019c2e785c70baa3c5c1cb8f891da20e141c587650b5621ec3c789a31403280440f487ba27a21ea78bcebb0ed242941d885370abe1c9434187230dde3c5c8a8878f01ce438c20c5151a31a446e0c08788a1c713c46c750d985363e927efc4df053645c27b8c811101e0cfc409492b905a211c19f883a8d571aac495804319f3022c78546cb87ea16aa355c0431256) (ReplayFast.packedGroup 6 0x20344248575013e084244dc89b118622e42ba80a1814208467a38f8704213b1e761860501de3d541218267084e3ebc203825107e6080476384a4954f116c5534bc5978a2f0415a8bbe914f440471f4731899e193c175472b8a3620ea287c50f0a161772394c5450bba143c1d646a384ce137407784070c0a0944833856908be1ca4299464f80ee38d207fc0ff0c0a18443518cdb181a05ac275825908ba193a351c6951ba903fe07f86050c220d8439586a3051232f2395c60501fe18441b0816b09d6096422b864f22760a245f5464f803a193a07fc6050c220d7c07780ff0845194e3628471227e00dc71f464f82760616327818481ff428c302861106c20f6c761826709ba05ac27582431eaa1cac7ed8145099e3174398880318ba3b0c113826704b203fc10083db21c227ba07fc3db044e429426587030ca6061409680fe8e63137413386050c220d847ed84cf18ba3b0c11388a70e62225a7edc1751c6a00bc0a0847320c607d409448a784ce317410088b28e63075426e855120c638fc0ba80d900f6133c3628c5d114e22d444385730bc23b5c398871d0ab23f6c29a83ab11591cae1ed822709d6122c2478163028a133c62e83f301fe438c44b8887116622bc2b98ed701421cac10850e390064386852883a81ff259448984cb0e021a3c385826b01fe3072852c5e10ae63d4c3958598a1471374843d0c900dd1ade35b868aa0cf141428185dca0c7050477b504f8f0a0062575c5fd0c212ba65758ae901c514fe29f853d089d412e2a18f0303f63f9c7e640938a9a024a820c1fb0e81402e1fc841e9d670a6c75980d90671401624284911d2940062fa85aa9fa7345c6c881a519413e7e2a083aa8f431e843da4f599eb2129a763cec7219d3dbe0ed9140930f373c4c38c088f431ea40c087a09ecb3ca40bc84e711453d7e2ff84228e371c6c2cb4f59828611cc24f4f49888244fa7a0c2ad0062191205fc67d0cf2198433780bf03713c561218f589de712042468e949d9b45ec724409381263e94722897f22293b06245847f1d293a2e04581d28e1b120c2478e948cef03b42ff8e32878704ec4c040c185a6134c2f184c507c615c4279870d0cee1abc1e180c1063d316e13a8c5a941b21b4481823311dd23165018a0d07ce231273ac545230926de2f489b69c9f15ec8a14dbd8a8a459a6cec0ed0e51357e00f90009303115c86b45618a8a15820e8c54d03a125fe23e910c9233103483148e791ce25fc48c89ac92ff07740f48980923307844ba46d7923225fc0f081e912e511de23b911c8d9f1b3c36b497f92fe07744d04c5b88ea113a620ce8b18b60c1c18782f5188134466888d5f060e0c3c6174d5f986a0c546b24d119b1235b41848c3a882b17ac20a4caf9ca609f24f3c2f51ac5278e4f389e288db11b423084a298f712d41734c5b98b60bdc1848dbc98b7312c1788c5a9413173c2ea83ad139f03441ea499d8dba1a2a4c7c45d004a402a37dc6b50df6132a495c4770249246647c890903be239248bc2fd1fd1239e48888fb03be239a482c30f05ea315a43dd04f08ba00947b7485f805200ac63d4851a09e3d2486a4823853e0b3a402ce8f05e20c1c5fc47fb999a0bec66147f7803e3b023fac00306e91b2609886c88fe713fc292478d860e24ca376c4fd0a491ba601490048daf242448383b112091b3e48c83b3076a245a364c029003a3f4a022c6f1003e0112290c4fd0a411a6622a8eac8b37175423a916b1145156e04f83e12145104622e8fe8873714e40db432184ea09cc16742d1829a09040b0428fa2a6166a062c99d1ea608442ba8a0881771c9c73a8f52810f03b42e385d51b3901d611b8caf2319010e14780ed1a220314021828f0936463c2e38f3505a2136c25480750ffe1f6440987ed102a203c0c58539010e0ecc7cb8f1521d101d607685c70e5203b42e3912909a2136c2f680bb01da01d205dc7df1092201441f91050fe5010e02185d508220b448a8828f018a171c79a84a90936463c26d85c71e6a02ec40f87d910261fb440a880f0a72021c1d990e90d92440a05dc0ed0b8e44a424d918f01da136c26883210ab601d626884db064217b42e3913d0d9e146c05d842300ea1e5c8c686810d5e0fcc875407587b610142f6824907661e443e183f301ca463403a882707361a0205dc5ed01761a643fa87970a72412c8c646998bda1a646fd87910d4f1ba439240bb8bda1ef43e480bb0f85156e2f68849107e208c28d83b31bf61c94341918d0f290c863ef87d50f761f843ed807522bd0b4614780ed0b8e1ca406284db0b8e3cd442387d100ea0a3c8c78851103a126c41684a90fd2219c2f3892b051a134419086b10d0646343ce428f80860a3c2ad887b018a07dc2ea8f3b031241a483385c71e6a176c2e785d90fee0b443b188190fca201c3cc91cf0dae393c2f681e501ca096c33c866f1cf2438442a42d18fee03142ad85d520ce07dc79d887b1cce3914021828f20d2171c79a85db0b9e176426885eb05a21f043a987ff0f1e205412786d71c9e0ec429b8ecd21c2205a168c7f7018a136c2ad85d503ee3cec43d8e671c8a171c79a824905a21e340f290e313a217ac3768f5e85a3171c79a80430ab6022c43d89d10fee17ac06284db0baa07dc79d8e671c8a26d42e784d10fbe1f5c3dd878b0fc20ec429b89cf1d9a)))) (q (q (ReplayFast.packedGroup 6 0x1bea130c20104c10eb619e90f687430c2453943338b9a0e8442a42a581be03641fe833d0bba0ccc13a82a5017a0ffc3b0845f0b050cce1d683cb06651be637c8e568d131a24586830716f51a26182868889c7138c15283388f2f141c768478593be0d347208a028ebb419c283850301b60ea2359c0ed1ed909f63c28b4505e22c4a05ec0bd067a43dc19e875d017a09f42e286b28f0b0bd41838afe8d670fcc7d880c9084116e62e385c51d650a762208445054a3e1a13ec0bd0eba100c19e83f31082107c30188330806214c4278797098a0fbc5bd40bd8d6622dc79e875d04fa100c1ff833d12ce260c13a829b053e0a743c28583072a21541ed83f713fe22f405e82e107fe100c82740bd88060ffc3c280bd07ea19144cd85d5215a16e47ad4983867a3cf435982ce92cf1acc79e833d059e09e445b8f3d0eba09f420183ff067a260a359c8b71e7a1d7413e840307fe0cf413989670d66260e14d829f0f0a0df400c90ad05c201e432246b384e6100c1ff83790f0a0df41c190ad1d7e0ce417086b292cf3cf415889e1080a100c164896714822d8454e8b2292cf100c1ff8f3d13c20b24158840512ce1afc7a38a3d16922c824b3c40307fe3cf415886d3076d22de45b840507fe1e0c3c0840313e23cf43ae827d0592151245bcf3d0eba09f44f0833d059e11c41ff8405080627c405e8f7d06f20e544c183db07ee22dc4fb89f507ea26647ad818b12cd27d620283ff07ee27dc20189f106f236f420283ff0f061e0420189f11c520ea42a089670a3627d26dec3ff080a1e043c1840313e20b942b0844e8a8b0de46de8fc1074e17342a480d11c52113c17283d886ff0dfc2a2916a9e7b0ffc2028f3d138209f47c14f3d8eba3cf41bc86fa9f0f42b4199833905be0364351844e9e7b3cf437d4f8385122d9a7a9c0d101b242ac1ec4f3d8eba0cf47918f3d0baa173c1968fd907513cf6046833d1e461d741d485cd10aa191419e8f2304fa0ea43ae82df04ea0ffc3b086ba90ab034c19783d88ebb10041ff875d10a93c8e1d383a501b2175419c4e8588020ffc20189fb0baa3b423aec75d10af1004201884a8ebb1d74768833d0b8a43da3aec4030eba100442548418bf2402a3aec75d067a3b9c42b84050536210242bc0ed08420e0c167475d9dce10043ae860310ad1d767738f23067a09f42008e3310ae033479e84db0c8a0ce41fe850f04f21004201875d10960e841528e850bb93cf620288418802210242bc8271e7a215a791c33d019638cc30184011e46209c2008f3d869a20d2791c40110ad3b9e1ff840110a93afe19983350b9e3e0a727c3d107a6173c7c943f5814e3cf2063c5f907ea031c7274e59a2aa0cca2c1c57f0b06113a556c45b0b2606b43764a9d80563d1c8038292909b116477346fb88060ffc42646db8baa0cb41d646bb88de151422746b78bee13e2359c07d0031189e2ff841e8967008c16b869d050109be202840100a212cc137435385aa1b6c1f8427d88c209f41a98b13061e0bd452e8355943a2bfa1a9c6b704fa27845b3840507fe2c4c1aa86270d6613c41a94627886e38c435e82d515fe2ab47a38b0486ab09f452e827d162627845b38439080a0ffc1aa86bb0c4e18f454280211cbe406c72c81a515862bb482f8ad48d6f09f44f08b6716262c34185858f080a0ffc27886fb06a51ad62588f228d130c2c58942d7880a100416b427d93c22d9c35b827d0d12292450c8307004a1c2c1c28a3c8d131a2435a8451080a0ffc00f8ee7153a0c1c1aa46b788a23d4c00f86f11dce3afc35b4f53949228640128ebe84fb1a3436f827d1492291418383f084fb11447a9830704f93d4e228801f1dce2a7654e8f870d6f0c1418482f10d6d3b9e1418ee71e8d1ade21b8b7b14e62d145568b6484fb10141ff83550d6e09f27a3c4fd0802100c1b74b838802100c27e83f1215e0dba1f8c40107fe0fc25b3cb6716120b145164b6785820afc520470b8802100c27e8b670e150fc62c783f096cf3b9c1b74b49876e00ac368869305252b8e35e86d094f31b5434b42d5880a100425782d485af012c16b46db9c621b6a4f0cf47162e0e3c5c184f11e8e2c5c1c48ae31fa229e420083ff067a277c4f08603083d2cb62a08ed095c73d1c58b90cd1e8e2c5c1c48b2d0d7e2b8a596c2b11e8e2c5c20284030c1e0b245268b2d00560a4a571cb670802100c1b7837509f606645714a799ea629e45a44f5385ea2e0a53ccf53143a29e27a9c30f17053d1e54f8a4d1e8e3d4c7c3c40507fe435435b83549ea70c1c5c14f47858a2dd20c6c50103193b1e2fd82609c8f117481d4e19803600fa614c5ff1dc1230e2f78416917303a48a3489b84aa150c2ee488980c6391a23ec03708f92206076842090b3122c23f844e908f3864095480b98320694614447d88fa0aaa3cec20104cd1a8e2a483aa842309e478340ff887e10dc25240a18c0a3cd405040c59ec60652050c60509ba03bc21380a104ce070c7aa8ec304863ebc077840704a20fcc062814f02de02a407140c588e6094471a8fdb00f63b1409481c50bb9028626e80ef1eda3b0c7aa82431f5e0f6c35180ff044e05d40a28ec709160fcc06287eb0fba02843f187df0fae3d1c7c38f528143223444088890ae20282062c2110a3620ec42c884710161e747a38f870189084641e889b10b6) (q (ReplayFast.packedGroup 6 0x2db4549820915ea1334533815f159201ac02689250d2a2d341858457025e05b42789130899b2db454984570ba6131c128825304122bd412285cb0b56220c5b4858b01b6037c06680d504aa0c5c79284cd0e06064c31e8add1302067452c8ae8898f09441048af504a609142c585a916da2dcc22986b514ce21e444184c710ae1c0a441c25304ae12c42578ac920262cda43ccb6d10f213c45a6487984a2094c1048af5048a01ac02684eb059a0fe41b546b584a2094c1048af5048a16a45b98b6d08a6162c035804d124a057c5648a93096204bc0b68e2d098e13c434a8b4c8a07220c4dc88a511290826549806b009a0e4c035804d04120e245af420996e6094c12a819315ba0684035804d124a174c2e5825704120e3c5b4420988b6089c1ed8593155a16bc4a0892d0e2a0434847406b96da094c12a887916e601ac53d8adc80d72a4c0358ac908aa009435a81090c6e394443c8b730412140c1888b69208a0582104c58b116e2bd410489048d6b01ac564802510f22dcc22a80db04a6037c06680d504a206840ce8af515d241141228a5916d2162c08283110d691fd60b690d280d701ac0128a9280d71fd457a825704a6404c59b82fb10f22dcc22a88bd14ce2a4c02584af0342397c792863b0c4a01ac119890587163fd45af48bd8fea2bd412b825320262cdc17d84af10f22dcc492810b203a2a4c21f8437034204bc4c79031056213ac24f84a30ad2050a3fac25704a6404c3fa48b784a6094412247f5966e21e45b9904516d20e2c5af83bf0fe9215e31e8a9304a6095442b8e5e90f321e418a82fb14ce287459b48799526094c12a907b10af06940c98adc90ab110421c84a49083102c7b4478584863d823c1c09d04191e0610a819481730ed42f7835101711dfe4928135142d1d862dd820e8ebb090c763423184620ff239bc43f088e066404746db861a0c2c625418d81020632339c4870926113a305ca1314a113be183867288d33a841878307188d119e23389051bda0c0c63044679c0e31b417b8df6848f10fc21b84a0841710d415641b59c8a25e20a3cfa512fe0742088c543039d013e230847105921292026c925145604d40148ff115a62c443ae8ac109621b6c5088253048e095c1288a8302c2115c716801d0222041421e8245009e0134319846908ce162c717863f098e051c08784ef041606d40c5873710f224a4072860a8ebb1d74492813514551d763ae8a5b04ae094c8098afd16222a0c4c0802115751d7602b806e82232b0449286db025e044236dc92502da2b02344c5fd09f119ce13d872d06120c14638450389621332271ca9909c62c3c2a2850316511516205840d059209f2281c50309c62c3c83f8b410d2a2d5c5be8545081a27642718b0f0d2a2d5c2788b7c8a8b138c58785078d2a17642e484f889c7140c22e8a4709c6141c204840d1d3e2d0417d8b7c8a0f04ec7f44503948e29bc010850316fe116c2838b410276041431d868f0a8a2c3c27182828a8b0084082863b0c4a41e45678409081a0b9c5be84371d7a0a241668b568a5f3de437845078a062dfc22d8a6f0276141c01081050a5e18ec587861d08c200fc15882888a0729bc09d8503168214bc1c98b0e8a0741e42818acf2256115c5be452f88ba138c48b450788161034014802b1571140e204840d05ce2df421b830f062a2d5c7158b0e89c70ac4205840d056e09f4594442b86c602841b2414988ba0b0c7f4404980920446271842b085204440a444e3820a10f4319842f1c5e052221ed03d02090ff60ed818b0a7215cc2f0851b07fa1c642ac43fd8cba19bc33943ad92fe01fc23e433187da039c7d1432d8a820e92150c52f0a52113a14ecb87172e06945c2427d88e20a9a05ec27d017a0e34150427d86620a74202840113aa09f474f832c85430cf444082a086630cf415080ed07e61082150c29d017a101420183ff13e20cc41d683fd05460a84202840107fe27cc3c187810b06100c4f883790f061e04052839107a90e862a08f4a865b0cb41d08b12814b029400c43fd87fe0a742028e2113810eb61ff829d080a0cc43c18781080627c4200854513e50cce02e82ea865b0c3c1838a5c85bf3e3c2cc429d853a17141968f4b05bd0cb619686fa8663117c05e432d85be0fcc19e888085bf0a742e2833d065a0b7c42b432d87fe100414e840313f6171405e838b1da10b7e8b08880854b16647a891be853b02f419e83ad10820a742838503054a0b7c7a983a885bf02f428383fd1d0a1d72152c0bd053a141c42083fd067a1d741968f22853b02f422f833d10820cc416f82a5075a02f41fe83ff053a0de41c68f2305361dfa16fc27904ee09d472c429da15a0a747c38583089e0b7c32280df06661772198c3ad1dcd0a9642083ad08020ffc19e82a506620a6c3c289c486630cf420083ad07fe0a9442080bd1e460e1c34489de854b210419e82a506f2393a152c841075a10f40698331054a17341bc83d4887b0b7c42083ad017a0ffc19e84e3087a14143b08277017a117c227443d867a210421e829b06720de4504443d87fa02f442086db067a138c16f8277087a113c2318854887b10f414488548db7141c1ea80d101aa1b6c8334855908202f41fe837907aa034406a86db20ce117c420833d06720a6c27182df04ee0eb41ff844f0eff2d9c3bf4841875a) (ReplayFast.packedGroup 6 0x4c13a8ced04ee376413990f508ba0b6c00b843b0886127c275919f095e0bec8178e46805b09cc13a90f500262c9413c8de7049e0b6c44f8017089610ec22185690ad637ac27e802d034a06b469b8d9b032e06640fc8217094613d444d401385b609cc13a80170876110c13b80130282128c275919f01e20adc81c8dd881e309dc81c8bf680a312bc17d84c8802709cc13a90f508ba0b6c006801704ee014415b813b1bb235d4038876f0eea0c840838115218618e43b9866b002501c60d5819d034e37ac69b8d9b1fce084c10380711a090146139827521ea117416d827717ee2f5409c8051035606740d38c09178a2f747f38213040e2eec038ceb9020901461398275233e0bec3bb40138ede154424c81ed03021df2006c27504e6004c2218279036243d40288bef001a04a4095814116d209345ea81d703be1de43f4828d165a1dea006c27504e6112c0d8819721ea01445e2827717ee117416d80170876110c20b800d034a01c4604405184f209d415b8de7089606c40cb8d370a0209dc6ec801f04e642fc00b843b088604ec0288417005a06946f580718ad2127c2759039233d00b622e827504ee376400b8321020e430c31c85510ad21c1401640518276117413c8275056e379c22581b1032e34dc04080f704ee376400f801304d2110c094812b02822da41268d7503ae077c3f487790642041c3be8633165a134c0388f4f0ef500b62918dea801b09e460280810a0209dc5fb827517de03c42248269049e2ed4083802d0c66003431f865500a2012c832818f17762e440b582072039105e13a8417056e34dc6ba81b319d9105e1398275178a2f540d98bb4864313ac6f484af05f640c216dc01f004a2e9200bc4c3025a005c1268f05049f31fc097918a802f0c84261801703061d9a00bc33d06c20d7424b876b082e1d8c3ac85eb002e07a416d8716802f17ac1ff84170eae005c1398277049a1d4c3a3824f09aa01bc3a18fc501ce106437586e70e3a18c42c685570ade1db428b82431dd5130e35482b104ea09cc3ab863509861d146d68be50056403c65b474584ea09dc17d8bf7204e376231ac2b104ea09cc6038de91b9a00ac00f803f0c2a18d4669845d02091bd673182828d531d1424d8766882f14d429b91690eb50ff62e685c30ad9044e235811284cb0f74354424d8ea609941264347838a04a218ec0eb03e6022c56981ce84cb09943b18ec3044e02843b38b690eb2090c3a1876d07e61d5c793875e84cb004c221827504f21d0c07382650ece0c741a3876d0eba090c0ea8f61019638fc0a081291f8e07d43ad80b10ed50d1e18e8f550e9a18a43a4431d96d2449a132c26520d61daa132c5ef07b61d0c0738b690eb20d2420b86ef09a6101413a82791eaa1d3412582650dea14e429b874b1f8e1d6a132c27704f215bc2b985750eda1d7c2fd824304ca0f62126c753068e2cdc3a583fd20d61dac29c834701421d8c2f58b690eb21014225827504ee2df43a1875f07c23d741138f01047e1d243a6818b049a34e418e8d3e87fb0d1c3028f0f0eda41ac3b58f55044e1d2c3a683fd0e910d1e1a38b6904e609d47d791ca877f2d7c3ad4347a1861d9c5b487590eaa0d1c13a827704f22d9c3ad828d0e862e5c7ca8de11bae37743b183bf07da1d7c830876c972f3ebc1b44b7f85f637ba564c2331591202e4058c7296fb09dc13c906096e7005c0374b6d8bf236725b4c4e704ea09dc03f833a96cf15048b44b5f84ea09e482c45b580fe16d20e6c543039a11cc0474b57813a039c2f583b11df242c25a6c9791f312d066099112937308e4281494f8a0626e44a74b3781d618140f98e8c9653362c66781a71b452c4627880ba961f2cb47338f02935305fc3e1490b93522042478c8f10462242a57ec0e707c23bea57ac31505fa2d0a541c45d15052ba63f387d903061e8a56ec1ab034e3692569c5c51d192b3e2a18fce959317941f68e92953b3e644b78a9c9583060c41c4ab9886e4092556c2fb1af52a7626781749533091403781689527016c02e84be93ef01e44fb4a83804a406253dc23d1fcd29ce3db886303062072537cf99099d264611d899094cf17ec82d4a5b8612008c1404a59878a0fea523c04b00d12256223889494573ac451587ce935305f43e249a593520ec44d24a2b82fa206a509cd85060e363a508cce702da340a504c4dd0085280e730816893ef0b8c32249f588ba40824f9c5410751278607383e1082d276623989c081830d0c060493783c224da4e0c08b2231266e2a68f9c933305544c1c585044922560a8873e872f225418a8c8b08ae225418a8bbf072e0ac483749678052259a0dac1b51e11259e09b8040878f12e41e382ec925b0c8c23e4929891614fa48bc8891e1a0ba2482c05d064e0ba245ed091203d22de2208439093d191e25e8162877b04a476d802f1c690e5e18a8895177e0c5444a83171a5e0e1469583911a6613f41878d290606349c3238d2515660c8c2388d010d8a11f4153800f19ba0e5c17483bd06de1b1c32687f48c8f0c5444a8d2d0c8e322a44ac8952199191e15e813b0c8d22561878317059a2252323c0210c8e260244ac38f1a91220e82a828890f30c8c15548578c3e00f2381c54320811ad629b83b30abd13360fe8fd684c3180413044c79e2e3922104c7b90306207a035c4c716d2))) (q (q (ReplayFast.packedGroup 6 0x2a0c15882b516022cba625c1b30319311e205840d182531160ac8e34982711c41574c09873229948038ff696b705a40b1815504892d1e09d8016962b2c5452182b7161528ee51d8a4305762d42599c2010489289e52781a5144d2c5615e82b5145d2c0e23984a294770af415c8a3a9603102c206827c943f290c50f8a3f14cb0e6472649e59176286c0978a1e917704d409d8a7c8fe7116c0d287f2870313f427f8a91070229fa283c0e9076214dc58142f387b617442e482f30b622792179c2f307b617442e48b0113c90bce1138b1505e6101c20489e5048629944f18b1501d2141c45d83b10a6e07948844b15880e0bcc41b4b018a5a16aa532cfab1139297e57b8a95035a2dda1efc91307be24324f2c2f3080e102445789e913be0f9c45848af93b622d41ef88ae93b70f841f689e48a0f0bcc203840912c10bce203840d0a0e276c58a8a5f13b6433416682f293b7102420689db05cd297e58083052111141e58a840d08122994173850714be2d1a58ac2ff05f22ccc8668b14966710342048a6505ce0be417f82f3059a2c5253ac4fd09fe2c1c1c08ad694cb276c179869514be2d1c17c8b1494bf0c4417f8b0085e70bcc18582ff16650bce5a382f316b5276e21b8409081a3a7c4ed828914be0c2c18b82cd14c9297e4ed8a75061a0b345ad49db93b62c5418b8a5e93b70c441898a749177276c45d4c0794c6003203ac1e50a36131403a4c0584a218142874bf792fe3e925f7c2c91cea228a5bec07916f92f9622f8569213915062a0856c8173076c05c4bdf86f20e9a5eec1ab0fd12eee01a90ba975b1244242844e972f17d416d4b91838a153a5bec07d00312dce1a780b296d3077c8df4b67813e3b74896912e96bf25fc19b847c96bb0c1c2084abb803a2aec1e14b59980e37341608e06888b11142398471007200625abc48b0cae160c0544b558b92171c085892501c6386c04589b9219204aa5a7ce9107e92d2e2f184c51f592cc61f9842301923ec2321c64302252c7623980f9125d2c0e0f28fe11fdd00360068f9a925300344944895801a2252339c00d0ce50a8600682a08b0700342c146bb801a1aea052c00d01491c36006870c95e70034760453f801a14fa571c00d1e852b6e0068ef290b3003442c4ad3801a3dd2563c00d21592b0600690c4954f00347ee4a8d801a3e2a08cc00d0231271e00689c694c700347694a39801a3dda39dc00d0e7528ae0068ef48e7f003439f4a13801a3ada4fbc00d1d2927160068e2693730034712496f801a38a200cc00d0031113e006844e929f0d6c2dc8e16837319f433c86610cde06e2327c4cf122e31ec327492f801a390c25d82a0915705c40b1463589fe18d2452ce3b0489035e06a80d6849b08e4126407184b201c2277c33d09dd1ad62f486b489670bf4259437f88820dfa44fc57b1c39220e0128e46900b01ec8b9408781da021a221c3af08851dfe81b877e85bb008416e47a18c0a18423c2c4df13ed1df61638882817b02f4581477b817a28e23bcc0bd16a91dde05e8ada8eeb02f45634773817a2a323b8c0bd14c51dbe05e8b588edb02f4598476b817a2d2a3b3c0bd16b91d8e05e8b1c8ec302f45a7475f801a1d1478340758bce01d23adc0e71df50e7e1d9839e8eb309ec4024087810e458a3abc1e5125d06ee20181ba8eab08a4452475380fa472229dc5ed0a751d3678691208c5b34c41cb8c228bcb1794316474b8c0643da3a4c0bd15e51d1e0468f9e8e8b47344da47439b4e32b40d28d20849b0f9c126471781f605820dcc7610371155e05385568df317ac86e46eb89ce25ba373c7b70f620ec43d946a9801a4012334c9cd11560f9c4e24631913e18863188621057e0ad45f64657801a16042c288588c6b069455346318c422f7c15c8be28c430af416282c31b551856258801f1c95163611989568adf039c07288188aaf03f407d85870449130e51587a08897204456087ac88931164141444389aa464221dc57d04823baa20cd0db18ba36fc1818c4c84cb0d0413243bf81d61e121bbc22f07c22d5a1b9c23703ca1a12190c1e9229109ce1198efc801b09cc006427983ae3fba139cb7304e509de1dd839901021404571837284eb05a40b1823d02b909ce1df875704e609d413c8377083209dc181832118890dde13a827908760ddc17e8c6907323142190c399187d09de139827504ee09e41904419862a0bec20c443b84e609d413c8dc9073236c220cc27504ee09e4627839918a90b4e1698f2a882f0fd41fd437784ea09dc13c8df50732376a190cdb7073236a216dc5430ad90a3609d901e84d304ec0978bac815f039404f80ae849b15c42f3859881af035c2ee41ed8cae19a40f7418f81ea0bec71786f881ef100c200837681bb117406e40f1942635a2038c9b9129d004e7e280131b720c0c62340499a2e06946c8401385f6004a016c0210091005e00e8457205e0412006c273001a32dc0168273001a2f9400e8071025a005c13a8dad005609dc6dc804b00d2188430a803a80e309cc0068be500e204ec65b40718ee2005e13a8273002e003413b8db9233e0c0c016cb73188d00360068017802e1d52009c31518ad0036006827504e643d416d8013049e00b415b8bb5022618fc3198e46805b004c127827304ea43d422e82db04ee3764078802d028635d4038876e81e3) (ReplayFast.packedGroup 6 0x2112597c4b909c52c964208ee4963f153c2714b1d9d3a1f924b9c97303b6268258cc70d0b610e8e01a83a2962b2f2c6ab82c31ab52c2e2678c40868f11ec1a34b079372038a580c5f50b592bf6786836495f705047774af78a7e1762578c33b06cd0b7e04f857105bd2bbe2fa8ae593ee16aa56fc1df0fd12b6605283d495af055425f43d18b060f42565c5c50baa13e255fc0a901c52ad614a876907660e722c9c5950b26383a558c7cd02fa2062557c163043205a2555cfd120252a960108bf1148d2a861099012952b25bc1d34a478042291a070c0e10fd11036150840c83c314e40f04a91999238240d28d4695132b0427c4a87894e29fe83584c2875f1ecc3d583af0f611f0e3e1880f02fa1eaa53ec6c9032d29d63a0870308de1292535c011001e11fc5ab4a4f8b060f5a219c5830865290e129865709c5038607083b5076625aa51fc2510c0a1c7a51dc4e30b56094c1224a358ada14f40cb43c1858204ec5ae43a387460f020f0c10d03c238f2517c2550116038a514c1f91efd0dfe153837f20ed289e1098e66943f117472a4a1b833e312a509c033005e038a4f2c49d0d89263e02f80e292d315cc119833092b3076446787e903be234a039c073180924be0398bba917701cc58e48af80e624ba062c07301891ca60398728914f01cc859489b80e6229a42bc073235d143e039850e908f01cc833481580e6211a3fbc07311351c7e03990ce8d9301cc7b1469b80e61c7a311c0731dbd17760398eb48bb301cc50945d180e6390a2e4c0731ced154e0398e388a8b01cc71b44e380e61772071c07301c511960be8814886701cc2878f1a881b14fc2b6440b80e62eec155440989e22d1a203cfc3115d0c6e11c88b885e739a472e428d888210e425140e192b60ec44ac40cf88d610ca039c073051a101c2328b0b16a2033c5218a95003a0384204840d0aa6151453582f316760ba45b8804700d2188c72f42f38aa6038417984e3081a0e344188b770636116c2054545851a101c2328b0b0b92151459245c9880e41fc59d8b510aa6103418d88308aa7154c535907f16760bd45b84553861e2dc2232c0cf14862a54070827b08ba0b3c145840b8d924202203c28d019e290c54a840701c22dc409d8a5f131e29ac17d907f1675101e1668b0a851b420c203840d13f22d42067c2b11602420c51d8b2480e7033c50d80e105e6138c205845b051a31a4517802513fa1a343828385147e01cc376428d85e6138c146838f145d0a3613d828c88170bcc2718391149d0a3615a8a34819f0a3406780e105e6138c1c8838f154221ec58c4297813e2bf2067c2f309c60e3c205840701c2033c23282970fd20a342e485530ba2050446f83b111b5174607085d908b61b242e845d9950e29f400f90111abd154e45d82270816038414b87e905e6138c1c28553081a042c78482cf067a176409d8c508bb303841798407081610244b4896b1116027c3ad45d193ea2aba2e4c4070a2e0bcc27185d10b9210248464381859e11c425042ef8872128214bc551051a03842b48381003a31a414b845b05de29d429187150c7a04ec083429781c20a5c58c4381851a038455083810fee31a45434465851a03843ed42ef81c20a5e09d89f4851b101c20682b1057a0b145808363163d01ce179807309c503861778c7118aa0bcc271838f13ca2c5442b80e115422a445438a1b08b2007c14186870d221a4c30f8a6518f5038617984e3071e2c5450f8a2f160e00ac00e80e1051a1a6a070c3991452033c2ec80e114ca0a5c5578465037a050409290990325287e22e802505e6138c1c78b1505061a1c3498a29019e17640708a27143e06f40c98197042611040a08e350249289e22e802505061a44146c61f0519215e17984e3071e279458a82ef18aa2cbc5728a7f144e2b5c00e802b1abe215c34849e585e6138c1c782ef18aa2cbc4f28a3515622a245138ad715562a92558cb19149e2aac55f4a3585622c0451a82c315f52a2622d82f309c60e3c5448a2f0e7a2b62544c45b019e2a2455a8aab188e315c5584ab5988e28d2544c02505061a4431e861f004e0094544813b00812a26441909693cb0bcc271838f05de3154205840d15422a1c5448a1b210a007c7848d5f058600a4348861f13c90bbe54a8a4305e6138c1c78b0b05de42045928aab05622c02555c01d155627f2177c2f309c60e3c5858a43003a2cbc56f8a29019e10242068b1513fa1a1c3488e2f0c3e407c63f812d156a06f462b8193032e3b6c0078213088e05ac56582ef01ea2cea555cea918fd297e18a84109453315417984e314522a845bb8a4f14be2a041c78b1895030b0c5414a5f945204ec5504a2994be2bdc52f82f309c628a41c78aee9453297c51482c31abe1a4430f8a81003a102c2068c7f15563c241468af098ff007401481310081315e0a0905c94bf06b46348a8714be286c6af86910c3e0b0c00f8c5718f74214639c02b007931c6179838509c5317615e8c08965f0bcc2718391165e2a8462e8a9498d30bcc1c784e298bb0bcc2718c5d071e2a1a62eca1b05e6138c1c28a910586007c6af86870d221af430f909f210a315e085802913cb27940204b2f834a0bcc27183910312289c17984e307222ddc09d8b2e98ab0bcc1c884e298a32a441cc9084989f299453c83ba965f0bcc271838f1632)) (q (ReplayFast.packedGroup 6 0x268419d4e6981f622ba2e4c7450bfa3c0c2a1856d1fce14242e44e218bfa02344f9838b0a81369e2e6853d132d327e71087ac990f00a47ea4af185962bc25fbc8db0fd20ec446f49a188e22ed20bdcbf71342079c4a8415b82b605ea63bcc77173a327c6434cab995e32ac09f8cae975f0ce403ec07d1e5d2e666d38baf1731398e38f844e9cc311c46ba4e5f88c23bba72cc4e71cb1396e2a588409cb301fc0bd43bd88e60ef2054c00f0152284a72ac08f1db500f600f803c896f12dc25d85d09c9f25fc1674e4d843602a2723d1190755390e7d2847b22320e1477683aa9ab306b46ac4d1b9b2e32940d281971a35374603583fd18d237426c5cd8b034a327271ecb9d17b2069453e8bbc9c7725e488c8f9e993f326462e8c9e9ba301243fb8a7c88f739144bc83a5074e11ec88c4bcf85860ad45e74cab82722e92351c147024625fc09280910d452b7623884a28e5b2b7465581a919a91b6e1a787e489df1cb427786da989320641a088128db71b6c6e8830f189138e60a8854a9c6f21944308349109138b689a8cb6989b308c0d28c4c98eb37540d28d30985731d46158c1a9c57143c5d64dd39b8e06946944d2f9ba60694697499389ce46ea4aec889066d029605283d8928b160c1ea48f18baa264a472c8e511e22422442c95d128a02ec4424e1b82c6386c0b44e298a32091255fc25104ba08f455f4b2f847a404a25ac4b5165d389e41b8e9d107138963f383430fbd38863d9834f0f692c7658e87e68347068c0d68c8c98c7318c7054e1d8fee2eea70dc14d048937de3d187e702fe1eea6fac519033137be1f980a898c737bc1818c628e533c743944c4b84aa312a5a6cb4d1f7504860a881209bd73eec2674de78672376e2ea85cf0a2a2b1a177c44105dd2aa60c1881890c7218c3db4aa590ca05fc3e9486390c605fc3e846499f662a32090c121089d03d607a864915510dfe220837e85ef0bdc5524a438bfa290a6ecc2bd203d367606d8a7c93b70fac4ed4b4b87c62d2a006cfe50019225621b889482331d1408c473f8e8a1cfa288c5111b3927f601289fc900b02244024dcb8e8a113a311c10b0c4514be00f852e9137095c44d418f88aa063a569c0fd15a52ab68d6890e9217242c3d6446988d2373463683091c0d0bc6178830715590bc66c082f11b11265e3a28996934b26944d64c919b9a37041858dca8cb339c40b14375835a068c648418d86ea19640c64c7f97fe04ec66543d787b20e0c1eb491198fe129247dcdd911f607945fb891091f723ec0f389ac9bb3235c5fb895294d717f427a8a6b09c5375e0b1851902b937265e9813b19392b8e64e8a831ac90a962f082a4949f45f457149b387b20e0c527497392e6075c4d9497583ca076c4ba4dbd857a35826dcc50f075135fe0a9822499bb09040ae4bcb992a04ec5e54b9585f635fa536cce7026a2f52483c9ad0a3626ba481c90306220c4c538490396f20c5453649018bfa15b2437c8d510de241c05988f891c7240447188ef120608c44694921979a0c545eb48f7811a3dac2eb872891d723ac49188df124208c447b49cd8bc2146c2ac495b92b627324c8c5830a29250e891800f1f5116362c689428eab1d544c849ef888e12ec69f84e2932f28ac66e48b3916627bc3148996971b2fe45c682fb17292fe618a82fd17f136de02f815c941b01c45064db18e1a138a2a4c54909c536b657985dc86e7146c1da902d06e5369e5d78b9d026a31da2d8c5f70b610bce17d82f29b4b13744954baf825e04ec09c8bae9b3b085c0ca42e980c20ba2640ca13024d2ede17a8be0974f32045db812f174d366e10b88a6995f2f5409d8ca08b93172442c4bf783c607a43f4499b945e441c0e5494d8a1228aa49bc455195e132246cc94d11b1237608581250c47249431148d9a2fe28aa466cbf71335099646b88d111b2237c466826511b91ca639486a3089d07660ec8936996300d404682ae85730ae465f8cc9057a2e8a4fac1ab13e925be4b789c51a7d0ae68da82c505722e82159c2b305720afc6584d9184aa113c2a586c9011d356e600813d1999233e0cd80e08887236c46788cd11be110c46c4959801e048a49bc9590fd207a449b4d3f88de153a69cc2c1126519a620386689a570b0c15e90b49a4f03ac85b4d218a963cea68bc4731cb5341606c81c302f1340603b8a3899db152c0e9481581d6094473d8ecb1029337625f844e998320540a14c81827604d46404cad86fa0fea63fcef71f911a6622c845d0d32336a5a8c2250b022d42299c45f108e14ca63dc059067520562398814886710cc2714c7182e2050a634c5d50b8e15b262bc4710d45210612984e30b9221025accb5918ae2fa415f8c0098af0b0c1628dc498ab16041124c5193962f3415f8bd293970b0c1628d64932717344c942b3996e0acc6604993897e152a2c3c587221d25f67248f2892b7264c4be89cb12b5231620388c4976b24bc1564133827e04cc5da4b078b462c1a625c54b09c5311e2e68217039d3016017812897e317d43fb4b6789ba1d1412b85fd0a7e138a47fc875121e23fc48e83ef16cd2eee311812896ef039c3d948418b02113a2a4c8410a92113a5b8c3ed110d272e11889ca96af0364065809896a316142274b4786ca18c2583c5a709c5152e2a58547089d05663a2825702b208645834b3b9d3a) (ReplayFast.packedGroup 6 0x21a646888690456234a3a7c74f137917ce076860308450a5e2f98296884b17ac21249999ce23ff24c7c9f70b5901e649780e3081601e400c4985925e038c02d8018807326e401c49758286005a4b9c54b0e8124e64b9893892a326b44ba8952929b016c4c749398fd224e40ef895092530a9c154843f20a5244e3a28b1891f31c3473648f79a06235e5ea88d71ad123ce19380e291c70c545f348df80a631ea46bc2b71ae9233e89e8fdf0f1d22be4908b8886970d2c3d9430599220c141838e1090af46ac3d542819ca60a02351c8570d460c445ca48579ada364c17c8d808e6f4054592472d803e00945ce46cf81a600e2298c52b0a62113a351cd6b05fe358a108c85700dd005e00b82111852005c3018211091611fc1338745081a135c27c8447083a0fe41c88fcd0a863b2c0cb8a39133209145014647892e122c14445c987f20912108c0170422459486642118422005c13382219d962d5c0768a2f03b10846110860d086a005c108835f06c2099c3728ecb16ae03b45b682a7145e1b3c6818b990f55088600b821106c212942388ef710aa13d43018ff914ea2db4299819717321eac3d190f111c60122108c74b002d023e62b844f0d7636e200bcb571ff2005c23982110b92023c09284f51e2639a44944211802e349c5ab872d042207641d7897f044232ac323845f091a05ec87a87a30356261a323c221002e11cc693821103b20ebc093897f16ae1cb43a28ef7059e13d427b8d9111f639c432380128443005c2398d27042207641d7812712fe1a8c5ab872d0e8a261424682cf09ea13dc6c888fb1ce2058c25e8b4106020e4409c8d7b083108465ab80170e5a0844110472d88e6349c2308393071e3bdc1668acb1f7a39b436783af1e76049c7388e2902d11b3e2398e15024a39c426e8f370df9088600b84731d3e18342524211802e349c108848d0e5a0ebc351897f0d9e08843e1472d8422123422f8439002e11cc6938ff916ae25e470a8125032e003c26e8f370e5a13dc54c889f1c863c6c0708d3f072a066c2d184e28e5b349c56586b71ed609144674211802e11cc6938ef704220ebc4bf8127059e003c27a84f70e6e01bc2a381631dca237a108c01708e6084477b8d271ff22d5c3a289791c2a04941679049001e1374789833d09ee27bc175806f089e30cc0b488470a1e2694113839507b622e441b43af89ba1922110cbcf21ea04ec5e640178442125c24582890442005c5cc83af1a4e17243a2847f091617f45ab8e3f1ff23b2c206844709ae065c4cc88af0ada1e8c485872d11ae369c50e8162875f125c71083ae90df322c0cf8cbc81e303c40d5819f173503c65e4819d1755005e110847f0bfa2e6400b8d691b1e03c465087a309ea28446e8401797321d14110847f0916172424b85fd1a4e3fe476584eb081a12ac22384d7032e13e44cc833d115e238c46a886f002d22be457852d1cfd088669388f308c208840ec874111f20b34565422191e611841108b991d3e328442a8a750f460e4c0cb804891e708845cc8b571a4e1d1427588f303b2022c3a081cb03a2151c23781991bea23dc0bd8a7508be244c01c80b721ea2b4c00c87a30356343c02c8dcf19f637e40b6818e922739c415648f78baa17343a2848d0a16152a479ce9f1ad22f5430684a50f560adc730422197321d14479822108c2013c48982cd09ea13dc07f88f70d9d244e5658f6b0dcd23ce5ab8e3f1a4e1d144c281d9091a12043a081cb0a8e28ac22785cd1bea142e74e806e84432e647fc822110aa1b3c04681d118ae065c252845f0a1613d427b87ab11c71e8c71e82c30b73344c64b81a51add142e62887aa84432e645ab8ff91d961d1415882210bee2b6c2dc84f50596138c4718bf70a16022c0e58039114e2b4c76c450b9a7e29f4285884718ee38f45418ce31a26359c62e90b491c717dc82c838b070a16aa46fcc33121516e62fb8e931a3639045564221891a2e646938ecb0e8a088419e84f509ee0b2c37381d111ee4164737899911c62834475824510e222e46ab83111ab908865cc8e931a36088426d8aac84433a4c5cc8d1b09f21b9c74985b9155904ce62a815f044103c60998bd519ce00a40784133826629b205dc8df11c221a405d88d091af12f40af801290e3235c4798871122618a4487408f89161d1423f85fd15d62b2c27c8edb011e25342b649298bfa1d141fe856d0fee24a474a8124942301ac2fe874509d6211c508885881e335a46c78d8501e234e2681cbcf1b7a2f32508c06b0ac639a425a8d031422063c6be4e9f85623a7c1668d6919562a0c6504e9f9b1e2f541588ea11b0a3a7c6c74ea1859235d465591b919413a7e6b483c119413a7602c8157097d3126624881084231d14351847b06f6084422781511e2504fe09c813f17453a560a883bc9c8f3e94723490989ba003247ccef714e905ee0bd88f911aa0794484498583b2051c07086cf03ce078c4c2817a9d270bc450e8d1084fb3d0413e4d7b83562fda68dcbd31aca052464e473789021d142468edb1b22210439b4c5ba35a1eca61ac31718692f766bd8d8915470bfc6c349e795460412178c2f11ada279c6b249379ad2104465040179a3638f449b8017192d1e5e2aa8bdc8e532a0c6ab4549811a152439485d50f2e316a6c5cd8b1a290e8e1d1833a9d0b37841cc8e009cef))))) (q (q (q (ReplayFast.packedGroup 6 0x89687a8d2b04491fee3fd8cb4879f2e345c540d7867601841e780d6914b15f458046998d323ab244dc0f90e8300dc00c43cf879e0bb2286c07f1421098e0f981cb0e821714286899b04c5086e10d819291273ff4318488f911e0f6667383d8911f25945b8896290fb075c0f2898890eb2b7c49f479798062e8c0d28bc28cd30134035902b058619a201ec03d003e40a2112cbc521ea2cec11281a5056a261a367cc8302da31f21e4c013186610643cb8b4085d30f2417446699446292c31a8a168a8f101c5a9426984d228ba289cfd11149110e22d900e87eb2f1c5d481a518190f6644983eb12e108961128ba086f737f466281a51a81029643a80a484d3017c7264225978206945f941b59a9a384c0d28cd0830b146481a8dd682b3110c46a40a981a2091411280fb02a626e2053c669141e22a41d989ff213627ea052c88f12da0f944b14073881e23044f1405d80e601742fb8745092e2b6c2d685ab012a025c0528ff10422126c7f88097012a08140de81c112122c1c2468a2b032221f2052c49b00ba17dc039874515b616ac1c285ad07f2025c04a849706ea081412a8211091a2b045838547038a301c21d816314de242c0098b41083227740d282690dcd01ce1df805d80ba3fc463c8073048a025c04a82110a3101ce02e8ff118f2181412e809503e6065c8bb8a7d1cea136c0398b25059d01ce02e860503e613d453e405d8e8a125c02e8073093612042468513036a0b3a039c05d092e31e43a28095012e09141298211093601ca04dc253014e26142c34073848a120424684f509ee26540aa816280bb31e43a2860500ba13e47208481091a2b04515837b06fa025416782af001e00c455f405d83fa0d7419e8c7904ba109c302825904a2125c27582b10e8a02540f982110902123427a82cb00ba0e54039809b172a101c05283010f5a2e9c76d8e1502b202a2052c90505d21b0a04dc3790b062c7a02ec095044e07543a283db070a0fec82c858309c634fc223805d07b20fd4052809b1db605ac0c286cf106e22b445985eb22b21d6c45a46cf8fd2259444389630bc21d6a0c2cb4108323f2c22d818502762e2c43d81a517c101761e482eb00ba154a052c3d90d9e0292420c15502c11cee42088a68a270b3c04b849b040a12045658513138a171c4bf811f0e761d5400c805f113506d61028acb1f7a271428a897f036a047c2278785003131e624d8f5d012e025424b820504aa08440b44bf99e6e0912289c48d09022b2c27c861109ae144c72789c490ef21dc3f44be9899e3c825dbcbb717d12ec663c8b9f025e2ec25f0cbf9170d2e2e5f48be106062e2a53ecc7b14f930167898c0502e90566094807b02b21d52689cd6f034a344a637cc6f184e069460b49f187fe100c20289f0827f04fc6e449dd9a4a1fa24cac2451cb60812464c837076220ca456c8b307622654456862913b922fe1f683eb107922c63cc879307d21e7a2c0c6230255101e2c08407116223241f188be9a5b11943e44d258fca0ec43f04d0f9a1e1f72673c3e907de223a656c7a30fb205f43dd499187f632b44c849db98260b3a4afc1990335198e35d86628b03276c4af41338b0204ca533c5c31a4900be0178ce682b701dc0ad423f847e299a44ac745112903f607e801896ab03e45aa49b38b0626ca535c0d514d50b7e1f382de86e707941b942b3856643ca692c5cf1b351e36160878c9a3f00dc0a14d1b8912113a654c29f19210d263cd83490f3125764ae8e58965307f47634a0594c638d24f4cca7082235ba0d4c9e9165206a40d58ca8918f231c1f28a04992b0b2c19d473f9dde0bbc39f4a0b9dde2e624f4cb291ab23272394c729192923061f583dd1181258675d8f6f0529257e50589e8911b01bc02a80530aa521d643a896090ef258c1d8895e90eb0f741f5888c882f105c122487390ea21dc1d88872908b25e42da88449a1f1e2c1f587e48f2b42e43ca4cfb84122192673c16f0245338e08b8a8c941b11f419b8a0c98ab2a34095454b8a96081210ac2150489034e39f817301a6315253acf9914e933660e0821709c532465be83389917374c65a4c7b84a6064a63bc14f125529d653a86ea98af2f14628cd2d056e34da5f5c9ef200524ee29c893a97cf05045814bcf954a1ee25cdc2951d76146c3554b959e360e524f7cf0d13dd01fe7b2807b00fe0aa24f7c9ef08fa10d488f4b9184a2130a59dcbeb034a2efa30cc42921de1862503c6bb1ed527a64f483e5140d04d609a812f17452c964978c12963301345419022807300e400c4a6f94de404a3cac79510560d3c4144aad93de25fa54ccea502f129d62678e8294db1eac4158183101d284678688890b6928367948e45200521ae114886a8a97152c4e249ef9e1a11f439f8f4902e5210e7138b3b108524ae3af81728eab1d7c71a458d85860af4692421d837e070410e80d701c5140e23d8b9080e3163428180710ea921164bf8123125600bc19d458d80e21634281484390860d0c422498d92a62274117898c8f2b42e4410434986921e524e2ce8b040923ce85488f2937b350c17e8c2c8347068c68f49ad869a1ed23a1ccb519d204c45f1421d81c608740cc46db938a074a1bacb2d1c8a08120d0c1a10e85068e0d191bc83430dd466c81a11aa513263ee86db0fcd0a0614084c891a73b245f483171715) (q (ReplayFast.packedGroup 6 0x5667ae823d1e2a035c79f8605166e1d1427c8611159639047de84d91b4a05648b2848d1456093c0b1908b165e064c4c8888f07ae2e9c132424f82b2181427c84d71c8218447ae823d01d6058c13a8e9b001e02344ed4159966e3cfc30284f91b4a39043088f5d047a035c07581631d3602343a5898502b1035e78a80d70d2a09446938b3701ae02548358f3f01d61d14108824f059625e44c480ff057e00644a68162857f003c13a424f84a2349c30280d709ea41ac299805d04a23d746938095049e2cdc30280d709ea41ac2998f3f0e8a03fc15f83631f5e0fcc1c283a705da28fc11e858885db0944252854f09c608f476242bf81d609445be833b01c623cc0308395079a0bb2127c2511a4e181406b84f520d614cc79f805d10a9035e30284f90e8a035c24684d71f7a39043088251049e152415f89db001e01bc13a42bf8726093e06b848d166e3d7412782bf047a064a15fc60509f21d141c48ac0849f035c02e8d2681af2cdc79f860509f2369426c8e4120d63d74075825110aa129478c846101ae18c4451840b010e1e04127885719161e5c1618a90849f04d45d882bf049d035e79f906b0c0a13e459b8da51c823d741cb88a3010e261406b4397966e3cfc8358f5d01ae2cdc79f860509f23694565906b0e96093c7b5839681af08f447288d4805f0ac41b18b3704a23cfc8358d2701d6058c07f802f14de3e646db815d00b61b0c73b402f856203fc42a8363038611cc76d84c7005e21144bc894d122e0f3428180d68b5f125468d44799912113c08ec11d032d0ea61d483a708f20aaa2bcc5790be2179c4f645799356178c4d7454782d233740b14045862a0112297c0090a5d108e01582bd063109560ce806c82ef3c4c0bb8483025504be270857881bf3c3474b8c1281b739c479740d591e23cea028c88d008f01440239022819b280c0374047819a172c06a84231c660144026877f008e176c06f85d715060ac450e83651ce20cec8b08ffc81ab01ac0289023124a04bc7f8804d04aa03542a886691505035606a804701b6175c12b825103420e141d441a191321da41d8829481ab035412a85d30bb6172c2eb82511475035612a80d5008e3fc40d0825704a23aea06ac051009a094412b804701aa408c2e582550ba616bc44c86ab07d2037206ac12d008e095c5c84051819a172c34a8e33008e09542e980d507120e3c1ea85d30bb6037c2e58a1d0c8a210c2d58546808f1dfc12a85db0b9613e434a804d20461a6482886330c6e38bc7288a1d09d62494023805100de015c8498ad0808f24945a1806f008e015c562816d21a10f7e22e82c30e79095612a85691ff109561ef8ff904aa387c492810b0bae09444e243df8d720e4c026812d00d60f7c16182b501b6175c1c583a9133228c235cc393025a0ac458c43df87262c620efc7e91282077c4ab43dd87ba248c1f1890e87bb0f741ef46519c3e28d230cc07f1f751806607813b1711143e5ec81a517790876364821c899717140e08a7c85b718040fa82da895b2aa442e4409931a102444b8229110d10261158235128d0f0e1448394875b07240a14397905a20941d8882886b3095c4c4807f0a1e11ea1abc31512650cc60a0899c863304ec80742f393c6129a083c45b003a06ac09e8106830f115c179888280db2f24649806d19c2355422b86e880db324c1d68c2d179204ec036863b13023552036c3ad185a2f24649813b0c3a01b469d802b0c323862036c6b90c4a26f469983ad185a2f24649813b059211f418c8a471a9635541cb83c300da13c420483570c6e0d6425682c50ca239440c384cb04720cc2523c9bd1a660eb46168bc919261df46a18abb1aa926f61d68c2d1792324c09d845d20a218ec30e86250d1e26f45078d4b148e34ec01b8878948f00ac15b8e18941f0b0452d49bd985a324c6a189bd148d0eb65e48ab7075a34ec0158c93027635542cac457201d0eb655b8c9302760eb416582c91a9634cc5ae8d54875b00dc2ca8473055a0eb40a08a0e956f165415886191a762adc0a083ad92fe0eb423b8adf82be38d255bc6191a7600dc23982b1055a1654507ce4902be2faa30cc2b7057634cc34a8d4a8b2b16546aa403f873200ac8078619007d16566918c9308ae283c6998695071e352c5e48d5309e2007409d8595061639aa507cbc91aa2324c09d8a0f0291298615d900e949718947324a23956e01a2507c39705f630b450e8d4293ff0f14444498f8b8a18144e244c7942638520e8c1d112fe131a2bcc5791e891c5e38b85f5090e124c4c745a5992a19122cfc5a50b3e211c73149fb9f7a3baa4f3cc9b05f632924f1cef712e926e622b89e6933b1184581499b933a0a121d1c0d9074501ce03989e2843b08740cb49959cde3f440c949899f32194a4c2c1351c8227e21a3c141068d25c605b83cf057a0b0c6d48303187d108621084230c060d924b6caf5208e2982291c45b020618e438285231fe613f46a2496582c6280c0a98244920b241463549639b8a36d417f8dc292b30c445bf4905920a455c6e6493f9d46381a484c0ed14712416189831118d921e623882cb10f1231e2b584f7094d23061f983791662108c2e6914a916b28444ac82ec836b31bc0da83131c5922ce47881d28417082c144407380e6231a456cb87072e2f1a09ac135232922a62be85f90b59) (ReplayFast.packedGroup 6 0x1024659881084eb09d43d641e98f5a17dc1ac80fb106e0c840f4883d0a1a0c6c4648f7d106a446c3ee450d81f609d42a88204864303ec2a88275040a17142fb89af06b220dc07d855106420ed44d288211efa3e244d389531892241c7d0889c864317dc4d7832106b220dc07d889d0826254a190c1d504e90c6e41b85f7107a0c843c9427584ea32ac1ac883701f607c41da88c9104207745ab85c51c7e25e47b5426d87da0c6a0eec04703e2137407d85510e8a123424081dd112a25d422786c90a9507760f8861106ba137416682cb0902123415884eb04da14d428681dd1b1e2f546b4801f04fa12ac25787311af907760ee80fa8a6b13743a28fa51c8e30140a886ba8a1b0d6446480fa89e332bc49b426d808e07c426e8481091a184407d85510e8a09b4423844f02a230140e2869b0a0d09b60f88611059a0d74136835983e2180c1ac836186c218421acc6b303e203ec2a887ad04ea433432980a111ce20841ac81f101f6154413a80a104090d666818cae84eb0ebc0f8422d8e8a00620eec55111f503ee3d684f1107609d4225847f091607c426e8745102203ec60287f1028a05440a681dd16ce200c2c1822d106a3ccc3378679225e1e4a07dc1f104ea112c26e883b092e03ec3a28543148617f4308904b06c503ee245874508fe17f426e87f70b06125c7868f9914220d6407d44f1907a09d441d81f10e8a112c26e848b08fe2bcc5b38bf102a2301213ad06b107507fe286836283e309d401788390f8a09d40bf87ad0f2614d4113823d0486200c3ee883d09e207fc0f8883b04621fc2278c5e3013a15cc133883701ce18a41f684f1051d14d60bf87ad099a09d6806859f1022242c24d879301ca14d441b80ed16da1acc210883d07b61f740f2851b04e914d63c9890b093605642cf88110e8a15dc02183b50b8220f42c485350eae1f722e0c90b093605642cf837386e620422cfc5771075162602385f71b6115de806849912150dce1b987dc872f0e5c296857b0aee2e522afc32312511566076836a8a9f43dc4214549995a00bc6fb44cb935220aa1f3c02f04090be62658df105f2382a17bc4db1f762eba16cc2b7236d09fe23084710592128a12bc0050a9100fe00e803e84a70534495425187ce1a0431580ae80d70904454404b89ba4392023c04b0ba6176c2e585d704a2011c1c9838f147605a2034c9750985013611787fe8097012c023816880971dfc023804d04a6095c13f84eb00d2058c0a2901312da012c5388a5123862952034c06b1fe2011c034804c84ff01ac0238ff1009a095c1288ebb00d301a4025831504fe2e040d28a9a84ff3fc4570406994ae29440d28a76809701343bf804704a6095c128824502c6162c80980dd15362a2c821804b0e0218940348a1680d71dfc023804d124a094c12b83910a9e01ac54b888308ba18cc31b8e2f1c623944481841105622de43fa8acd20262cf417b82d916a501ae026854f0efe249418980dd00d6285c161827e8a9f011c3054549a0123ffa292c4731ca90cd65be83348a0f13dc27a85328a070ec420a426d86c601741b3426b88a61494788826a80d3006c03440cf84da033a0d7c1d7031606ba26bc5b71d9d042622b86c70c7a0422268c01d02760412265c30712b1098e07582628023004465444c784b2056211bc5f9046d10d62ea84ca874717541d143e382e2250a051c0a31afd0f5e2e98a6682b713840ad41238252110407c8435140a048a140c12d141509f622a8280824311c413e40fb81f604821cecc0f082230ba0fcc1f9159d0e5e296900085db0fcc7af42378af61b2a0acc80f046e05644144237846e2db441742bf891e094c120843b122621042cf4237901e0e743e18237093220b2152c60304c909d611c85ed225e0a9433e85bb22b508de1ce81591052180c11b882704cb0fcc77042378fb6146c11b81e5104215c41f182a5049703943c841598fb61f0c1ce824b141220b40f28265105e08dc28d850720e22094413837902b222e419e8acb1da105661bc882d081e1f6c1ed8fd1100208c40ac87ee84cb07941ce86b7067a1e44059882084971f0c24c839c8377075c3f74159901e20b441487db03ca146c2839071104a3df441340d791d60ec4474891b046223d2017cd27166e41ac06b8f151eba08f40ac802f0376094407581e1811a08420ddcb371eba181479f8d2720d6035c78a823d02b200bc0af826500ce089c0ea825103c2459442a80ff1a7e1f8420181bb09a2138c88b858883c31fac0f084d109f20cf43f087e90fca02c4073878a83c31fa449d824b08060782132c4dd1a2e3012125c949111625ac1258573013a17920f0c7e90bc2099446889351296249c1d881e084cb1fa42f0893b1fda1c644ee855e83772cdc06b906b0fd224ec7ae823d1e2a349c0ea8f3f22ca02843ed87eb0fc217841d9855f0e323fb4468893503c2249a0acc7e903aa3cfc30282510a2e3c6429988550ac2134426d916513e224ec3f585e10ab21c647f687d6805f3d7411e8f1520d6035c3028b3702b20cf427a82650376058c0a2802f04e906ee0ac833d1eba08f478a906b01ae349c0ea8f3f0c0a2cdc050835f0fae1fac3d187df0faa1eec20287e90a7215cc12585e1021a13542e081bb0d5a1f843ee8f6711821f8a13ac88512b509960ac8d27059a0172127c4cf02c5))) (q (q (ReplayFast.packedGroup 6 0xb7481983190e921dd45138776849f0424197876f0ec2114c12780bd00460c54142868d0daa100c1ff83b705861dea127c23707061daa11bc237017a093c1c78778849f0c5c5c1423780461972084c2d70a8a08dc1c48108846f042418182d7065e08dc59a8f470d821b74297838f167d08de084877d077208dc82c86fa846f1df411b8fc10b8a230211bc23705ae019c127840306be20cc42984c5109d0ee6200840310961df482c4109865e2a1421782d706062bfc03b8109160a0c5c586806713fe058a084c0211e8e1b1c35f81090c7a1b4c0d281ad0356260456a8aed15ce04b41eb843516120ee42a888c7094e13d40f843b988060ffc1dc430385ae0c0c03b465d862a1c2a224c40508060ffc15e8b4885af0b5c589842f21990b5e217832f08b2008c5b782d7168a1124595865d14922d94161884c88930cbc20183ff056a41d4224465d880a1004238832314920a9c1618379137d10be21782cd1626008c1658b2b05620cbc22486870d261a6a217c2cd085d14be18b83f0885f0ac42028403059610bc5848a2d15f200ac14986970daa12ce20183ff076d10be165832f08a60ac420083ff0046197418a852f09661a3436f842f163619a41f8835b164e0f144ef442f8562008c297868b1ca21a1c349832f08a612cc18a865d080a100c1488443085e28dc725872f0b162914334835b14b11a6e2218a488cd31014200840313a60de44ea465d85620cbc011884d16ca14bc34386930cba0b2c590465d888628f2329cac304de2bfa305c2bd14590b5e17e82d70d3a41f22f2c2fb00ed0cbe1978a9e8a5f115482b4443880a100c01582b705250cbe1978b17149a04ec5408b7485ab0bec16a432f8d2a1d9a18cc58f0fe500fe2f282b1065e0b2403b8319007e0e765eb8bd3061e2e2218ccc9d181e0c3c652403f8632363c6bb802b007e110c6c683871b2d0c6600e845706320414004802b0c7635cc5258c30865f0ac4688839d065e14bc208899f1ad914be64e8c97194a1154297878c8be300ac53045e585620b34165835786ae45d42f28c2f181e2a045c445e59242179c2f2845d14be0b646bb45e7992e0c54652435789e20e7419785e7192e3264652802b06ad179e20885e59ada358422b8422865f2f342088b9c855b0ab419784088bbb004c03b404d8f1e01343ec454f860201da2a2c31500ed0c262a2854e860f115c183420f813a083a183c453194d07860f08309062a33d20f0cc21060e307a023c04703c1141e023850682ef011c0bb45db808e253210ec047043917660238cc08baf011c66c45d3808e32022e8c0470e75084602382108b97011c479408f808e023a03cc04700f1170602389a08b6f011c73444b7808e12da25ac0470969167e0238e1c8af3011c7154577808e36b22bac047160d154e0238bb48a67011c2994433808e10ca2a7c0471775152e0238af68a8b011c509440b808e102a29ac047125d143602388ba818b011c06244e3808e229a225c047108d102602386c286e7011c38f4359808e2462190c0470bb90c7e02385d88637011c2e842df808e154a106c0470a8907c602384e281c7011c07141dd9f620de44e7416f808e1d14736869b0a6103ee2fe84971c823dc424c8aeb0bfa1ea47de813f0f5207ec46e813481eb011c0b888ba81a7011c4a6815c818f1d1451c40bf8a72273203dc14d02c101de3c980770b1602fc3ee407780f61f7418d883d02de1e4c07d87f1040620ec1188077100501ee07d816f03e21d140a08e811c7e053c03d801880ef07c405f858b02de053407d807708be2f940a080d280ef077405f872b03e2162c0a68f0d00ee0c7c2e38579047605ac0b18067018e0b7c106854f01e908360f880bf0e563c34106836681eb343407a8df2863f13843758e9112c908360ee85c71dfe162c2bc823b018e0b7c132883480ef07c40a68f3700ee3ce205fc1f1107a0b44401883d017e0c6c3f840bf83ba06c419080c7017e075c4a840c781ca204205fc1dd031608bc04e81f102d60d64408883b0a72432c8df8fe3017e030c3408679021616f42ba86af0cde3e6441a820d1062051407a831f1d0205d419e884314ea031a1acc18b03ba197c32e86710cf2083c2db825b10210c860b7820301f50c6e07d81f702dd077607d81fd02df077407d81f10286045c0b78f13029e08b20b7c07702de3ce213ac589048907760ee8b5701f607c43a2831b04ea05e218dc1dd01f607c40a1806f1155077618d81dd01f604b40f888ed029e1d547bf832100960d9477082b1093a0b341c890e7107a12a44f4872b0fb90c8607d81f1029e1d54190849d063623b487b884309c213940078ecb0e8a058c24a8e910cc6276c1c9838f1366429c2038d871996381470681ab10ed0c860f8814f104227bc8668630863707c4786814f0e8a03ec7cc8275822e00620f4cce3001907760ee814301f5077607d81f1022e07c407d8f3511da08b207dc1f103ba07a413a844b1eaa1d7407d8c9f10e103ee0f481dd089603ac74685c503e21d747aa80fb0aa2200c41e87dd04621fc479d819908720a0213ac1e903ba099c22541e983ba112c07d81f103e63d5478a87f10fba20f4118880283bb00bc0f481dd06b207c413a83630c2109d607d81e903ba20841ac883704ea075418d837310790c6e0f88f0d029a208441b8f57067a) (ReplayFast.packedGroup 6 0x150c71a88dc80fb0cec2da807c857f0b2c01084f500a208662fe8975043200dc2e6859e84eb1d1451584db0d8a00d45f74219891600842fe89750ada1434556415d871e0e4c2d540e1a326228a010c02100ed029e072878a812325c42ee4079978a163462b40218042014424d848f051200840a082190932282424181630722024403c85dd097a133c04b80950b9501e6241848f004205a424c8a090432050424d8289072202440b1807906c6133c20e80a712e203840a6842b0b9103860178158814f1b14205800f155e37ba03cc483091e00840b48499141208640a0849b05120e4404884f704ea1a640b1812d0e8a1acc7cc80a70b9a01e45a083cf08320e8c7e581050c761a3c6af802f070a04b424d848f05120e4434c81050c721c1424182750e8a13ac20b80970b160afc2ed815d095626e43f98d3080f31cdc03c8b2f01c208940ac40a78e8a16240f8858307f502460b18acb1f7a1adc36c8c41161625944ff8f99014d01e62af8879064602441b182e9083a01e215ac9e7192d0866247849b051200840a0849b056a13bc18084f7012a025c7708363064e038c0b18169043229ba15ac051004300844ba42758e8a29f40e085d082ef22c445f876510c1029e77284bd1bae1452029c2f912c5008601080530932123c24d9063025a05dc5ab802f056a05a40538274856b3c4c0ac427585120d5a0bbc0210932126c0178157927204540ac40f788d201da053c7451e5211f426d8065200605440a686bb04e901967228a271c9100860298499091e126c83184830e8a3b2c5ab8021003201943a28021003200bc02980a70c620e4c1c788f912c9029e01784f509ee123c241874502c6259462a81570e1a312a032cf2908fa198c3c2832302ae0192010c02f0932123c24d90631d96014c0968745004e003c08b811b006600dc48481770042340c1c98389071e23e41d380e102d2061428980a701ed00866c78c3717aa3284010861b130105de24c811b005e12a202bc31501b9014e738806f00a6015c0bb82b500ae0164029848f0e8a23c4789849b0932418c241881501aa17442e185f7132e064473f42b589322822117c2c921990136113807b045e22440c1804c80f701ec26142a9829a3aea117c869055221b411788ee855308d443541c183820eb214cc2411fcd0a4e58e89eb03ca268a093c623024d0a4619482a684df1d14515424f8e8a298a11bcadb0b61000600086f6840f310403b414b9e1a193a09ec367161504c657987f682132bcc2cf40f79b2a328c0d28d18817b0ea4154400585fe01da001c45f0896113a000c0030002001405e876116de01dc17d8b391ce221e2000c00500022c8a001c00500062c2423180f6820325f45f540f7800a0004591876116120b1c1444005800a02f400180f70262016402b80970212093c5428a2d15ce2bfc56186a5003a04f4326863d02960404103819d1fce2b5207bc005017a01bc05e800300a6016402a8a2f0812387c1c58237071a093c58280f715a908de200840307a6212a002c00307160012040c45f08e240fa002c00505620b0c51e8001017a000c5198131001e016402b8ffd146e2884722826f1c3e1a840408a24826301bc05e40058262100c1ff80048263100c1ff8a8f1432007c16183b70802100c36886d50d7a1a341b7842d0505001683a89fc800300045b7844914910006002800116121124516400185ba0004001839107162d8a005c457003a04c40824005800600041c382368003000c1c9800500022c22002c00108060ffc00286bf0da6002c30583b680171a54224877a800b000400184050802100c1b8836f001610c414c86970daa12cc15e839314590006202840108060c6415a800106e20dbc00283028003101420186bf0c26183c3468291052610a40004319865e1a1c3498318865f1004201832f06e20dbc002842d05060adc520432f8d7e183c18cc44314810c0e005842d0dea0a4a11bcb61089228f2040c613010103de3258080817b02f407b807683bb23042e281dc81ef08dc07b831506262dea16ac2b1219907762e181dc850b117c27b831b06e6129211bc0bd00060e4c58680f716260c5c03b41098726000a07bc00301ee0e4c52e40f794d2100c1ff80f7076e1b5434689fd14a503de1428a68817b0e4400140818a02020407b400380061a5411b81090606007c19780bd065e0b545b54109865e2c4c11b8b0d06322bfc0848a1d14b90c0e1818a2c86330bfc1a94303846e0c0c52242d585aa2dba181ca49065e0b540128a1885ab116416a42dd862201da16ac31113360fc2127c05900ae194a11bc385065e093c5898b0509fa3d1c35e870f046e2bb439c8a84846f08dc127832f160a3d1c360869f02be2b0c1378354849f08dc16a8a41003e2dbc1278a1d16710b5e191887905d20d8c20e853485ab0cbc05e8a490bca0cbc05e8237143a28da11bc109046e297205ec40307fe02f2142c2c31429093e16a869d226508de0848a6902120cbc20183ff142a02f66af82c320e9000e11b8003071e02f2001c237065e1dbc084877100060e143b5400388023d1c0018a1d0ed908de197876f0ef208dc05e831107e21b7c3468a1f0ee508de23082890562101420183ff05921d843bd8b490ec50426084832f0ede093c3bc8773046e1dac29786e30dbe1b8431e86ff0e26)) (q (ReplayFast.packedGroup 6 0x27dc2fd8e7c88b73e0471c8f7e88b331c47bf405380a601da17bc02112fe0bda06dc02101b5112e066816888931d142b28a4281af1edc06b8bf687df0fac03b43af9b160ebc87f43eb8f0e0fac1f787b887d711241f587b288930f6c77143eb87d61e1a221caab111110c64698b9311c6302a217c3b11bf63bc4281410d8f5204343e0442d83b2013a000c7110001077e0ef874f03ae07944c541178032045c006404983fe0122204c439081110ae2c28ad685ef008417b442988ae395a067c0f3019d0dc62968370852311d414842998532427220fc0f908f1026e2ab809a883b07fc68944178562224a206c745180d072653e81c90605102622385091a4110167dd897912b90d86301836087d30fa476a440388b6115c707440199ea342c8498df0850b13d414241bb8fb606ec40743ff87fe25dc4aa81db13750ffe43e887487e303444ba43dd82c6133c2a743d991120f2216cc45d05b10d5e1ab804e806700cc02743d38986050c239812a8783150c249831e877b173462384e3039d0ee66048c7c875f07fc6c540238e8a0cd200dc0231f962e7c00d8c10870f2df400c83870c890c16182893e870f0184071437f92f219244bf435389de01da183c529158e0c6a050c7450142006216ec5e1229e1662139c5730e6a09ca15dc4c50bc6146c16e872109e616ec15d42dd8a3616fc2de871b13990aee3838596856f22dc78c41ef88be07d209bcc351b11049609287a10409001e09b8555036607bc333866d0caa18740038966820f116c0d585551ff6041a13ac64f1579097e14c8be4843311c40fa41c38116065a08cc9c11e15013e0278bd481bf19dc4eb404f80ee04646b48d8f1ce630dc6c780df1b1e45d46b48ca108ae30dc09d8abb09e20f0416c8d7d009e36146ba8d1f10f104ce1bf8ee4823304641648d750d2a36146c78bd51942115c65585f081bf1a541a98d84809f2f5430682b101be04cc6c282bb1aea09fc02782750d1104ce34a80df85622f543068d6905820adc06f8d851aea13d410c82f28233183414440df8c1a0adc56e8d748097012c46b40d180063cba025c2b11ffa340a019c0771866344455983570c02248409d85e6800b00140e1847313820344064808b0bb2036422f81190a1200cc07c804b0b8e05c47468b5101be0ebc0fa40df877a0ee2025c1c308e6270406880c9011607a42ec4005838611cc4e080d10192022c2ec838708e62704096808d0066070c00283b91ffa07d423083570c1900160e1847313820344064808b0bb2001401980d901f2271c71a80df1e1a2d5427085cf14720164010812d009601dc7128133059a0e3c0ae841f07b2361a099c2b1056a0b7443d830680971f6c8398b46800b00cc0e180c901a211cc07c89d9025a023404585d9000a012c7fe8133076e3f4c1c381f508c20d5c2dc8a3900b22a0415a80768267012c0e189d901a2032404585d900420364239845f075e127a025c9d9092a00140e180d10192022c2ec803301b211cc07c83b90232097c099804b077b14ac12289c702c1012e06880c90116176406c81190266097c0cd8019138e09140f488ed01be2db44fb815d00960b3a002c1c313b20344064808b0bb204b401980d908e603e40cb8e1f032610e41de81f5056228e40a683b901be016403b800515060c1c5e68bd717a20b3417a8bd2860f0ac4183802b1af235d46bb8d611ae2116c19482cd071e2a8a002cca519360ad4002838f19450c1e807845b060e365a1ded16f188a28e21abcd0306ad0ee6096803e876f143c5ce425f9d1a097c2e38ade875f117c07a8529049e38d20eec3f303b90eb621f843703e90ea608a838da1be3e447bf81cb0baa0534271438798d207a21c1c37303e90dc62fa889e8657400c07a8bea817b0cac05e434ba29a1f1215fc3dd121a0afc48f430383e2085c271425586961eaa0ffc1ab04a907d62528021093d04262c78d9e81ff39b42a7857b111102862ed875480070ebc01080030c0a028404781d88143000c2fb860509ee170c2e28021011e13743a283af16ae38fc79b8245014201c45e58461162a1ca2050c4731dee0ef44bc8151029a0b3c227819307260e2428a40038c22023c26e874501fe1204166835d0142133c0a78151000601bc1e4807681ff0084308808f09ba1d140178b571c7e3c4c79b84731382053c04c80ed06c601bc08480ff0dfa006444f8037023e0c0a084c45f05e50286789810902c5023e26e87450bfa11fc2458aeb00fa023c20683710fee12ec0b1408f88fe008426e832103fe02840fa8c050976023a0ffc74509ba1594521857715d601f437e408f88fe122c3a284dd0642160c6828aeb092e17f404781fe86e3122c23f802109ba30142db83fd02a22d9a1b7c0cb1a010d5615e8a6486a70c3c03b432f98ee2a72142c02105090ca609d82c520d90c662628076861314448bb83088047008c00f802517090c0e45a88448013115c86b900f0c76002452542ff9c16164470642fb8bee01741438ae485f31d143318471140d0ba655887b285bb2f345eb892122710b1e11e87a510c62f3c11887a6857f0fa448e407d804201f2084c0cb01b2084203ec051092e13d4245847f0bfa1d14206807d06c6099c73889751e5e167c08481510cae39fa03ec745091611fc2fe840d088e13d415f897500fa12d425c83271dca) (ReplayFast.packedGroup 6 0x1040a19003036207aa185c1ab034e06746e38d9914f634a2183c97f12ea37da070cd6500c20384010830703ee07f410188b71d76065c6454307996a35940308eab01c22f8c0a08ce905621cf2070cd651b8201044bf8ce9196a2f8c0308eab0e7a0ac43a18471150e00bc3a58fbd05d20ed43db848b06420d6407042f1965e057c1034041996a36ac6e2845717c6007409d802b09a218ec30e863100810bae22b8dc4850304ec158906c826f04dc1c78281061e0c346c9428198760c2c61c4137826e0e3c6c3403f88e607d4140803e85cb13d4192836485a31a5470042c58d2a361a15bc14d0b0d0a4e00c85db12550a164da8473115600dc18f42838d2a38ca12fcc8f033e335211fc49f050a1d1428281630976216428342218bce303a106cdeb0885005621f801505ca0f420e7c2c5057a35ca0e6ccf31c0a37847428642838b137c2d2417b8b9e117c183416f804201844ba80030a49055e293824f063d03fe3a28aa680c30e4422f8569023e2bec3a2851700c20eb40fa82b70c8222dc8bc82f908e22db420680ff06d6324207fcab501fd018622f8569023e2bec3a28095012e0e4c0ab8b7d0ea6083400c805500c2153a0abc39302ad03fe07f84c311320a540fb89d11d32109208fc11f04be112a08fc02f004215a4102808b0e8a117c488811f0a0e3c6455c856119da0e4c1678f2d06fd047e225845f005e00842b482050116244424087450b522b6c04b839311b214c40b781c5023e00647b9815780a20f7208fca930bb6083403088b281ff0a4c58e89eb13460d242ae89b70d4d031e22f8f58818b388c600406b81d6031a01ec47303ea00de21b800d028200f4225800d0282090c2308439086e03e40198bad091a08140e280370aea3b8c0a080f9175a081408f806b02c6053c00c4053899e014a035c15f21923c34175805386ce014a01bc17100a2058a019c06b006600340a0844b006e3c340e285f709ba18442ba8ee306c501ae0068033038a112c230815f02e215d407f800d028200de0fd84a68067112c00681410486118410289790e8e159401981710aea0e5a019c00d0282196470a400d8896118421b800d006e008424a806b022a00cc0af80771e1a3a4435181cd05e100ce0b18461001a00ca035c0c5006f10dc01b803d9e5e003c0378546806f01ac21c8199006e0ac40068461086e11440ab85b9007a0e541fb8077076e007c14186910c7a134415a85e71d12303a01ec385214e2a34013803d076d055e2258037091a090c5744037806e034c22582430006056203cce7107e100de03c844b04860dac01b8a6c80f300340028f0a801b112c121800d006e01e40ab848b092229b20abc07902f612345748a7303ca079c3d44079892a124c0ab400d80f2003408a80c58896125412180c4801b01e400681630896090c03584610872073c0cc8f3b1dda0fdc1ec88fa839f2e5c03cc44b048611cc03c81d92232122c2488559013101e6249844b0486125449c800d02c601ac1f181e900f10036225824300d608fc0e7800d022a031603c8158801b01ac2258243047e073c0af800d00fa2bf4062400d894e00340bd41cf887210dc23980f9175a16bc246822116ae27040cc8a1d039e1754578423f8896090c21c843701f208fc5d685af03b108fe2258243047e0084006848b0dad08fe225815f08e639c41b28f0d025507362d385a31ce20d947868580822f01440b4406b80d60b4407c8437087216bc79782411ce205a2035c2d100d608fc0ac406b80d610ec158836b006d031621c85f509263b6c0e681990afa09042d640798562034c03c8141094e07ec76d407980f20ac401b80d30bf20daa03cc75d018a00dc34a80d3022e01e4801896111ed01e615880d3018a045c253875d006e1a5403c804303e215f42718f3a80f30ac406984a70382153403c4117892615b42a18eda818b0ac407c8473006e1a5406984a317ce07d423185f50e2e090463485410782031403ccf2900f100de15890cd05620c6c318803708fa0cdc27389ef00c603e408b40378c620ac4794831b0282400c01b82411d9900de0a08f292006392401b871702d205841d68ad320390c6e15880d3094e17d43188f2912f200dc23b859f0afa2c3c25340d381a6008400682b11eae25fc18d8ef708c218c2252ce8f0eb22eda069c00d00420ac418d8855094a175426d84d904de07bc23089fb12ea18c42cd843b0486034a252c00d0d6d0c6e00685f709f2003415890cd0562122c13784db0c62158445140db8bee117c06d85a10705036e3a28af30635034e73389c4801b00340288975001a000c06d400d856204c41d68021001a000c0698f2f001e151a069c975001b0ac424f869502c603fc158849f087604c4225802107ce13d42ba81c50042058c1f382b1075a022c04b800d01a5127e14285a1089504c627a87450bee0084098808f0aee0cee76d8974808f03b402342fb8bae39ba092c473028203e423082cd1cbe0e3c1c9838905f60cec0de812486772b2c7de847301f22b0428a8a89089e18142858b5a843311841648218843f090410f405b80b6018c19d42ad8a6a0ab224dcecb0aa5014e421805280f343d447b8079033a3aea099c4710265123e15e88bd14c90dbe150836f1e6d0a862708c6909ca0a82241c53d0a2911e6007811f149d11d6585816288c7)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4203ac07500ed00b6016808584b229b4263811501f20e32016c25914da131c01685cf03d100b64d88259105a131c3ed89390fde00b40c481930ebe05340b98791021646347f5839a805b1fbc12c89390fb61e444d8882d098e03948c6867d0cb600b440082b7043e209c500882e805b08d407281af0316027411a81d704b229b409684c702d620b44d88539237e02ac33e8679037219843378085036e00b43c1410784060dba07cc1f303ee29b206fcf350bf613341138f4d047a037c41440f38fde20b43ed8801046220ba06fd06b105e1f6c400879101ce0fb4139882c81a30cf406f40cf81c608540e940c98482229205dccd718320c5465c40a599ae306c1898cba80e706a4470406d800e112a005c06d004e001c0398393001604246d140739b420e4c005406d871e009a01dd0cd004d002e2c982fe800f009c0708007001600a41c9803b009e38241c783891c0a37fc27e806d1c0e147c38a863d1c12381c2298cc90356040a01dc3310c8e0052014c02701c2001c158800b059233245fe8ddf00561654703400b81f2002c2a8807307260e3c1c48881050e11cc10c81251d9600ec4a28029019e032404580d10bb100ee0398e710726002c158803b00ed00a6005855100e60e4c052821908e60a1c1c78881071203e401480bb013203ac067802102ba0454068cfbb04ea01dc62a8bdd214e15542038e0c819f11cc06884a08177002c0398551024902961c4855104324162039c00b00db154400a403b826e15546018ccf133e383a00ac46108e607d2005c2d5002a002c0a087b680170e3c44083930712080c01d8b3303f63f4476d84070ebe043c005403b81f2400435490cc8053160c56c400b9c1a002c665401587120e3c1c980f91d96220400a87b718d208bc1fe900108c211cc64883d5138202640758245005214fc22785150322385415f807705ce39c46314029885605544c18a1d0a310076807802b1bc10056765838f11020e241c980f908c211cc4a28015093a2bbc835824506de056200ac7e900e638347c282c4801735240d28522800f009c070822f0712002c1c78393000e3b2c5ab88810e8a00e400e8cf11bfe38247028ddf04e213f400a8193132a084c76c8406802b11ac079874508c206c44b98703022612ac00a86170c5e029428e8072803b002c00e8b570e8a00e41c49059071e22040108461005225cc381826302b60682014c00b07260e241c78007032e13ec0148bd318062ecc5fd8bed0aaa0b546274029807601b405d82bd005102ee6f28107197d00a60148cf7020e31f2036ce03020e331a01dcce51b06073c6b98029873211ac12b848e800f22040e5803b045e001c5e981cf0051001e0038bb319ee337c6758cef0aaa0af413b400780da2fec6ee8e031a8a0af40cf800680db01b42aa80bb178634d415e83bb14f20d52036cc0300da31746f240bb836615540cf81ed143500ee678804f1bfe38247028d47033e06cc0c6893d07c221fa014cce5009e360c68a8c091ae50076005838f07264334158807707d633cc6c38bff1996321c706400b801633c45fe80611992100c268863b0c3a00a400e803a8017002c3a28021071202ec0678095012e41640fe815d125620142ed801882bb068408dc38f1101033e24e90cc8177080c10c400b80c20e2405d85510c8e09fc3da832d0236002c0ae80cf0e06065a0aeccc717f605746ee40cf819e236c1cc8cbf0a463792067c797019e333c6f2815d8806108a067c797019e323465f82b90771033e20181a509a2337c69a86330d260d52005ccc919e2377c7048bfd1c0e37fc2018029001611ac00e84fd0c6618e421e80cf0e0a05ac0b684af098214846848ded15422a4208dc0bb0712191c13f832d0f6a15ac2a8846102f60184226828d02ba1454354857f0236332454885231c11046e1c4838f0c4e0afc6798bff05a2046c6f0415d87ae0e3c0ae807707d6382c7028e85098a246a05dc46102f60e2410c83a501760f9c0d8819510aa0ac41c7807707d607320cac46102f60e2410c83a5017609bc27c898f1bea070c04b821081771d140bd80611f1a0bbc0ca823d04863abc0cc80bb179e1ecc6fb87a7152218a443940bb925631dc0a286db0176035c5484195840a1924261417b88de159456584a081c3009c22580e10269046e62e8d48821f0b7c0fd917681c304fc23080e1024a418a070c13f07121184835856b0aa211cc030812d012e07ec76d89790612023c0bd8ae905621e5c09d8cc9198e32fc13b8c8c8083356c6c44027996a2f8c0138dc508ae0a02013c04102362f8c070816b08e227bc0a6817b08a210e422f8dc7196a007409d84d10c6618fc0d384a70aa207ac23e82ab19d2009c08781b1032a18d469441eb823601045f1847101c205ec65a813b034e1ed42538dc508be2d347cc82db00660c6467d41a7808203844f7814f0e8a1d044c4417b8946023c0fa411b823635940a08ce917c6018475586e91969046e070811b1e1a053c02081d51136050a08dc04117c607540a18cb505d60a0423e40e1808203840ea81eb00d232d43a281432006046c18381ab034e06746e38d991a52117c7f38299042e159c3fb817b13c90c1e02080e103aa07ac03480211d7501a64bf806883d703840ea8cb500820c2c1838cb501c204e418582eb020618e4335825903aa) (ReplayFast.packedGroup 6 0x28e3a8801c8137219c02f8861015e0ec44298561011a1ff40b7881f044e1a14340862b032e1e7c122855b10b6026c5ef405f903e091402f86b310ca06047bd87d280bf1ff4041881f048a028c1588867015e0ecc429808702de017c43281830f721aac055814d028205d202fc2b10e961a5401083e700bd02be43387fd103e020c392853a8147219c0b780ed105e109c43282270f3e03945b4867d0cc21ac441e80a321963e5c0618853129e0774424885b06860b4a051c82f044e1e7c0728b690d0218ac0c480af1c2e0d6c2e185c70146004411640af831220f43cf80af10b6161c1f98be8815f0f9405740838ffa05bc43382270d06020c40f91bf01ca1e7a041c6750cca1ff40b78867044e05cc43085eb047a05ec3f5879f101a432c7cb820f1cf2039c061808310a616f442d802f06f221941d380b9051620bc14d88491c6e05dc863417b847a1fac0c5880c82e71ff43038675044e1fac11e880d1f4e099442d416f90ce076c3f5416d869a1f9a0b2c02f0c810216318808482bb0ac412a89ad067e1acc3d741578e8a055a0adc745052505663a282a082ab1d141b741538e8a102201cc745007104de3a2845a826b1d141c341338e8a2362093c745192104963a285ae81ab1d1406a411f8e8a1b6a08ec7451211044e3a28b50821f1d1454a410b8e8a15e2084c74512dd041e3a28d2082071d1421940f98e8a152a079c74516f9037e3a28bac81b71d143394079811e11fc01089750ba60fc476d854314d5017e1af897508fa340a001c05f077e000a02fc11f004201e2001c05f0005007e06980188007112c7388021000617dc2d1815f003e137474081f1068e0fc200fc0d301b639c40108f2f003e25d2068cc5b0039007e00185a30bee00841b9801f00ba1a5400e8e4101a1007e010801e81b7123400c401f86b2007a068c34b18b605f462440c5805e0ba202fc3f9000501560f181e50f6d000e02a8021000616cc2d88745046e117c57982f280ab000c08f85b2800700843a280551ce2090c001805f1cda3bb457983d71389017e08f80559ce225d4001c5f700aa1684001812680ab1d147368adb15e600f2001c11f0005010603e823f1201009602a805f02c5007e4fc8363003b00740b480cd003b009400e827b00ee031400f801905860c1200fc025003e01dc020801d062231fc1588a828083008470583eb0276300200ec0250042038400e83ef19950076010802701c2009403b83eb219a382c5ff82b10592115c00e4025800e0094020815f003e1174068813b09a218cc31b8e2f1ca209ec50e893108ba09ec01084eb0822036c1588de316be1002068cbfd004b01040af801f09d603446008bb9000e2874258827b004a12945fa827d030e0ac43108bb3070a2832068c01f02762a040034041803e0104003401f8042001c13d801f01be03440b1820705e2404c1098cad075e4444079401f800e33340af8a1d190609ec258802109d62e8c66187fb003e063c13e816b0d9e25fc15940f380ba006206dce5d0852341a020c00b0082034460180db0586382206dce0f180604ec52f4041804209ec020849701b5010613d800b008203cc18a8b5881e741ec28b8041056221540d680f3058637d454840f38f2e2f6c1a281988083010406f80f3082221440d281351db606f409d8bc281e7117413d8e8701e61cf40f040f381be0bdc23a404184f6002c07980f9062a344402089f481f304fc20840f381be09ec4ba897f0a2e002c84a8de31f6a0c5483d40df81be03cc1648fbb04f6038401084970e8a01dc1b081631596053c26789c90dce119a079c0d101be017400140df80ee43340108c4109de058c23a832f13fe11ec30c40db891617f47208163040e0064099863081a3117c3a2816302d203442848299096e2162068cacb02dd002e60a8b8f18c204ec0054085859e0062005c00b05862a0c60a400b98860e4c633800b188603840038c6508a630f460a81ad020618e438286ed0712317a039c441023900a68668393010a025c1c782c9059a30a424e84610e8a121457780cb18d20ce413d88430052002c0708072810b034406d8203010a0e3c13d874500c2118424282cd15de03cc06f8029001603840d188e081e711843a280db00c2034416482cd071202146ed8c9081bf30a442140d181b6080c1c78c2904f61d14236827f06d6324406840dba19a036c50e8085071e30a43a28b571472018c16482cd08c209ec3a2838902ca0e4c0148de71085036e866838f185209ec3a282cd05920cd4421806c81a3034401d4085871e0e4c1c48461078602141c98c69071e30a413d8745059a0b2404c8a391922022c6ce8843005234740c9408583f602541088519032500b60c2816302a6064a00cc02d005e112c0ac802d011e021426e80210e8a08147d980df01b600f463b801881bf00b40ac84dd210e386a042c159000600b60168085101d02ae3a2890911da43e2042c0df0f5641ac26580851eaa3c54079408581f220ac2658f551002099c3ae8829105e1e44042814516222b22042c7910eba20bc13388291eaa200478689d70c521f6a016c25914da131c3a2802d020e092c415802d04b21f6c53684c7100208a404289ef14521fbc0dd91c10cfa19848768747104902164008259028a02143f781bb04961f6c0c582291056470433c866f0f06)) (q (ReplayFast.packedGroup 6 0x3b4372804b0bfe022c67c865118520e3c04c808901460d941c8822d1f9a31a41fe853d07460b8c06d859f00922e643d1404b81da02640448cf901460d94372804b05120e3c105811d16da3b8421c8faf0b86171c0cb80a900b6237c0b3404b96da03b404c808919f21b9400c82671ffa012c05b83ff098a077a051c6e501da02644408089071e105c00c409b80960062045c47109350046045835b1c2e171c00880ed0269024e24c8024811f3aec010800280a7014c047852d0bea0ff42d5838f0a5a17d406983fd0b56150415883f906d61e540138417058639c407b408f8a5a17d42b6854301a60ff42d58c690a820ac42c5838f07f229f41b5879517862f4c0138c031802105c27f819f1ce209ac005400d88be003203dc5c300f500c606c8030811b0b2c16b403788be00da042c02514e5010e0218002810708e4128407d869e0fa203dc5cf077900c601880bc80df03c41db4069855a102a029c203004901362b789d10f310126020822500310106027804904bd00ee2738fa88073275c1b4803b04f60212019c025094d000e22580030a91003e28d87230e66135c76b4003807200cc0128053001e1f440f380030fa61784020823d0f82463433e871d009a02fc3de404d804a1f440f387d30a361f042f0918d0cfa1c7433d8711049a1f2c026806f028e34b2026c0250fa21f4c2f083e700de3df469640418fa601341224003806600943e881e7007200bc12087c10bda463407286810dde000c01780250fa2024c5b687c90f9a01ec020841507b604ca001c7d103ce00bc3e085ed231a19e433782410f7e000c11387bd03160232007c03302fa01a4007823d0482207a007c033004a00e40be806900fa079c02982270106003c01780030ffe1fb4086818b0736197c338808d9e621e0a041c025007200cc0be807d00a600bc122817d005e1ffc0f3809316da11942b782e900820ddc09983f7102d01a6019817d00720094034807d805e2072034c03302fa014c03485e10a3600cc0f3817d007200bc232806f0e461b34357807b08260ba435991651026006426a809b073d01ee1d983b100324594174406fa14237ec17483b322ca0062034c03300a600e4017851b03ce162c03482e92342006402f806f102e31247d0406f811a3d2c5ef82cb159501a604680250d66180c8b280ed231e13e429985f300ee011c14183ad08320b5c17383c5074d014e01c80330f1205f4017878e807300cc2618243047a2f3c01c878902fe1e6a01cc02510c6146c261804d02fe202411887f903e6202413381d110ba00e4427404d8a361efc11887bd03e6099c0e887cd0f9200e61d8896880671e1c019802f007200cc113804d16ee0ba401287b700d20064029851b01a61ee2034c2e900be034401287b700d20ec43d8814703b20cf448580b30f51017e1ae805e80d3009402780550f51014e01287b7076a01a43d8853700a61ea2034c1470859014e02a904c809b00e401980250f6e180c5b687b90a3645943728ee100321ec41c78391076601a44c34039804a1edc01c804d0f72146c122803307ce075411380530d66180c8b282a51dc2006403b83db02ba01bc3d885370766440c16e87230b7a15c436686af073e2452037c603231e391417d88cc80a700943db85e10a360f9c0ea82e916ee0fb48d0842f00321ec486c87a918b609b2026c025007200cc1f381d50f6e09043d38b6d018a2ddc04987b107620ddc020813307b60fdc89b88fc80831adc19e80b0807300bc019c0250986090c11e82c7179e07cc01287b70a361e9c261826703a21ecc3738968804b010453f803320d601ec0ea804100720db40fd8097012a1d7c071838b070a30a42b58565009a0094222805312f2020c71d808500ce28741cb833d108a33ec1b184910206093c1be806f0f6a231425688cb11722282037c06f095a060c465878e80df1e1c46588fe80a73e64029892a807341ac01980610aca00e47cc8f0d029e01bc04140398066025c01980610ad607ec04a8b2d007225e403e859b132622542e7853501be120c238821b0e9900e601980950aca0184835875f01c6009401c805101070a1470d407d92f211c444a8f9902f22a6489f810b13e501ee020802880672d5c019815902f100ce835803308be11cc2b1815700f60554122403380fa01ec239815102be020c06f8dcb0066386a041c07b02be05c40a88473087203e470d407b80820984574807b1406058407a895f03363ee429e847901f901f663487548083023c041813120d601f427a804108921bf2020c083092e01042a1833a810717f400e86111c82125c00c808320d603ec0be87c701370cfc03b4083803a125c00c815d00ed017e26d801100420fc426d8011012a025c09a400f8106017c133805f010600bc43280ef03fa1ee488b817f0fa607f404a875f157e003c2ed812302b5020e02f80830e4a1bcc3fe816f10ce21842f586f9076a0ec44178853011a3ba404d879f0146003c151810f17be0e2442d82cf067a2782051c02f0f7203ac094815b1549026e07581fd1d2d017e04187250ffa05bc433805f10c2026c41783b50df1026e40f805f10c2219c2f680830de602bc1d88853011a026c065879f01460a6c78f8bdf067a278442d40a38fd61e7c43087fd02de089c42480ab01460cf40bb88b8815721844328b731079) (ReplayFast.packedGroup 6 0xc3e682030091011e12c807880831274001403b806a02a4017803513a21efc2b9897b00fa1f1201ad06b0066000c7a687cc806700cc00187d3006a090c59440358fa2000401787c103ca1e245b987c480671f143e88001005e0d3c262859d0f11003e00780c7016200040118033014633e40cb4033807201bc1608018801f0cf401182cf08e2003c24a803301260cf401182cf08e2003c21c849508be00cc0008b5705360a7c01a8243047a39ec0cc8e1500822e6406b403580063e64273801117f100ce75781191e1633e465880351f3202fa007c33d00460b3c2388b57001e2db47578f0b21ee33e41228cb10b8e3dec2d28a1d067a02cc023400f867a2d5c049800f02be287478680430c89003e19e8023059e02ac049829f001e04940b18143006601b40838153032201dc80983c8806700ec0f49002801f0cf45ab809300460714171800e8047433416680230236112c13d8007093a0b2404981270066010a036c459026d008e012802308c2017c5ab80d88047008c86682cd04f601b2011c0510712433416682c902c60e3c10680231102024a01bc49d004900ce34a8fba80270c54208885f202d003e411822c801b0094042805d001a01c43d4827b059a0382006c00f001a000c7cc8011806e017a006c07700e200443d4801f01c2003462984ef07ee021c173400f80261e3c01982090f5201c41f687270dde00040f3823b001d01c6057801390320046009807700e22db40088033016a204c0608816802301c4001835b00221012038c03301da2db43d483f305da220440e833d06b601c479084cf0446089c047800080e31ea419e800100e2023e0f382bb0411022629a82ae807316e420e886e806308d414b4001800200e461483db0f3a2db4467878b01da1f6405380310fd6178c17687e30fba15c404f84c5051d0006000803904ce00e4000860702ca00c401c8b6d0fd6385c3ee87df018209943f140018fb200e43c587e900020754041ccf90951000601c803116da1fac2f18001225e19f433f80830e3a1c243f181dd07e61f8444086b50fb60d6c3ee87df098a134c27940398122075406d8089011e026c01c80db011e02440ea8155019900e606d808f011202440ea80b906e2056401c8487092604bc07c40918122036e78a80cd1eaa08f42668002819b1fac01880010fca1e2c1f685ef0fae0274119875a812300c400087e50fb202443f5826d0f1502463ec803100021f94048878b0fae08ac68788b88173075404dc3a90951024612080b902c1000600087e9067a19dc04d400181221f8429b809b16da1fac2f4833d0fba3abc3ec82491102233c1f987e3169615c427680008123026c3ee80cd0122253c3ed40bb81760c5c88540d9804a3a9c00140d384f6088450e82b4802b006423981ef002a02c40a080d31bea392479480d881a702c40cb814108e607bc00c801501a6400c06cc2250081034e45581e881a3000c63b814f024500e6444814a802f005c01c40cd802e05b2065c0171735031e00b80c68053005c014403f802e00fa062c01718b1030e00b813c817f005c1e940bd802e0ffa05cc0170551020600b8080816f005c6dd40b5802e33ea059c01712c102c600b88b6815f005c27440ab802e0e02054c0170d55028e00b87948137005c2644099802e0a32049c0171085024600b8e248117005c1774085802e0212044c01715d1021e00b824680ff005c0d04079802e2262034c017136d018e00b829480bf005c777405d802e129a026c0170945012e00b86088067005c40d4031802e1f9a017c0170f9d008600b836a801b0144066815f002e0094001873f001a24aa00fc01706cd00760198017802e00bc030805d005e125c02f8077002e075400f803100421a54164816302d200745658467028a089c00184dd0f4218447ab83611a0a053402685df18923efc1d5825b00d21e6433c880713862182017c02f006205a40b18021000600640a680d30489007e00b804b00be007c03c804b064600840318a110005018e031803100f205a4010804b00be024c42a83ad0d2a0c9c03082e1021201fc043825d01c60f341ca40878062008470d800280ff025c2e54063806201e434a84f70096018426d81f102c6018c44483c707960e5203cc04b00f217f472040798096136c03c8219024d01e6018804b00be0eb41a9804b215203cc16f406986820ec441f404b899e00c40b140479a2201da018c051002f008400b401b80622f4c00d8695179900c603b8bd7067a0bd41ce8a1d17a1006e5eb801b143a17945e8401b84f622bc03b4013809201dc00c804b008e01448668013079e0b0c0488301003600c4043829080632d04030841902ca106c07683850062087431681a500d20dd4010814102f23aea034c41b01da0e14018821d0c5a01845a0841908e2059400982a70d6601a42a8863480d301fc55a40478096006403b90f71102171c1c786311882011c090404b803203b4025867711020e3c3188471075a42a4034404b8092025450e801900ee433403c80ed0112012c210890508620c8c16182bd016a36bc18b8c3e81130b94190404b875a012a03cc0ed0b8612e487b804b1dc1016e26f84be809742a42e5833301c50126025804901da01e433b404b809200bc30186e501da3b8404c8cf91eda0e3c04490c1013600840ec404980ee))) (q (q (ReplayFast.packedGroup 5 0xfd414e8023062a2cea004c4730061001e158801700c21a6459d8033007a403c004802b004e0b2c85a4005889604b400080070286008c016800502be117c2398017143a39c476580d518aa044c09585c701fe3cd412240058046005c002819d0072002c45680768017414431d861d08ba008c7e58017007e0b0c6ec801920de0ca461280370102002a01fd0510c761a3c22e8017184e353c55d8a5f141e34f41588c51125a351a01ccfcb002e2efc6988c230c5a260401c863a800b117c0118017000a00fc1ab803702220caa01cc6250c3a288c611402d8002005c0ff806f00722a0402740078896014401180610d32000409680171f96041431d868f0282001c61583f5007a0b64016807705fa0dec0208d5f07be33fa020c469011a37a2016c00100460184003803d002e0fd46158141005a06d418983df19f900f600b8c74800f04b4000802300c2005c0038b3b00ae0a72003c12d0002008c0308017007a01dc0038315150231ba003c699002e38b4019862d15760c3c0d28423000e36fc0468db2807b01840118001002e00b401e8311062a202a01ec0171a5e0c5c019402d804604b400080610d323f2c082863b0c4a18740168149144600ce00b8c4c805b04b4000802300c2005c06e9134802f008c2258033005a005c8bb803b8ebe0b7a019c0170326084c0168197087200cc495815500bd00ce0168143025a005c0c982131e1a065c21c84470a2239bc70f800103d2058c11e82410b8e05645a7839507060fec1588f0b150600140d580bd03be0c646ea402d8066005c028802c806700cc0014035811600dc04c4033802e065c2208143025639c401640178066005c00fc1bd037e10d4030864912561d7c04b8e7b0b8e09a444f80ce802f005c00080331cf633e4324800d02b2139c02a801b009e024c00f813f13962b8a019c003002f07dc0a18115002e050c0e3807b038241a473d8cf9045a050c039812d001e00d4158849515060a64003803b0482010c019403b9c5209140af8059083e016c00f403583de00f402580430605005e0fc8e7b092600dc0a181c700f6070483482451c5203f420f8cf91d3a137c85e80168067399c1228575072900c622f805f006e0132017c13b0272006a014c029006a1f02014c001005e09640188b6d005202a403a80b6805300a43e84031805200cc0234029809200ec02980290fa60fb43c440298092103c01d8053005e01c41a880e90082000c46186f30d0600c43e987890f9609b40ea800104f21ef42a1906900520e840108416806300bc024807106a20004018878880a714b4064403b809201c4029803a80e3010400c40498082) (ReplayFast.packedGroup 4 0x1c01b800f09520012005c007006e003c041800580460ac400d8033007e00f4002872d08aa1bc416586910082187c63940078016080400581fd0006021c011802900a201dc00390a900b1002e08b8037002212542448141025a018404a8097008e01440b185db004608b43a9801f00461a64158824500fa2d6c557802d0016005c01382f90112004a023c0110282008c02b807300be09140af801f96da030c03b40118006004404b8095040a01c400f811f0baa011c03c40118006004402880748077016403b4029807600a200fc01f005101b60368028800b0014069400382d6000a03ec16b019501ee0b580c480f3028401440759c3600a2039c253005101c663b802880df05ac05b406382d602a202fc92b0051016e0b5881480b300145a040579f3200a202ac16b00fd014e0b58078809f05ac031404d800a4442024c00521e9011e7d9802880873edc0144041800a326201fc005192d00f60028c9c8073001465b4033800a3292018c005174900be0028c84805b001460e402b800a305a013c005175500760028cd2802f001466d400d91da00a2005c0051979002602a800c800f001405d80a4800b001c002800b16ae008c016845f00120362005c02f000f0014000800b0046007415880511506001a005c00100ee005c09d806100a2)) (q (ReplayFast.packedGroup 3 0x1340af90fb02022fac0e48cf91cf6012a004c0030032050c011804d000a11c40fa905500a200ea002c02500060064101802300063b2c024804d000a0082003c0230091001607686e50b81000e00180070286001400180071e6a016c006806a8007001401a80031cf6065a001c00700060014075831d16ae3b2c0358e8d00860342002c44b0002089c003803700460ac4007800500121254005801100da013c037805300d2004c033815f1196018c1208ecd00f6015404e8031003a00e401780ad0c29004e00380370002003c0028009092a0044036800b025a008c158816300ca0154018801d007200ac22a80448023) (ReplayFast.packedGroup 1 0x5000601740018019004600045b6800300420132000c44b0002000c0038018800300240018019000a000401180150282))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25416 : (runProg 6 (evenMask 217) (s25416,get4 s25416 0) p25416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h8 h24 h68 h72 h74 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4839 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z1439 76),Z5862,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6867 u68 68) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),Z7819,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5103 u78 78) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1735,(R Z6192 u82 82),Z1735,Z1735⟩,⟨(R u116 Z2679 116),(R Z7184 u82 82),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3618⟩,⟨⟨(R Z885 u22 22),Z5266,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1933,Z6540,Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z7413,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩,⟨⟨(R u24 Z1191 24),(R Z5623 u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2135 u73 73),(R Z6710 u118 118),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u127 Z3163 127),(R Z7665 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4634⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4859 u8 8) u72 72) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1496,(R Z5971 u68 68),Z1496,Z1496⟩,⟨(R Z2502 u108 108),(R Z6930 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3373⟩,⟨⟨(R u15 Z634 15),(R Z5145 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1799,(R Z6232 u82 82),Z1799,Z1799⟩,⟨(R u116 Z2695 116),(R (R Z7233 u82 82) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3666⟩,⟨⟨Z961,Z5308,Z961,Z961⟩,⟨Z2002,Z6579,Z2002,Z2002⟩,⟨Z2987,Z7584,Z2987,Z2987⟩,Z3862⟩,⟨⟨Z1293,Z5715,Z1293,Z1293⟩,⟨Z2229,(R (R Z6755 u68 68) u82 82),Z2229,Z2229⟩,⟨Z3210,(R Z7716 u118 118),Z3210,Z3210⟩,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4878 u8 8) u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u86 Z1535 86),(R (R Z6011 u68 68) u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6993,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3500⟩,⟨⟨(R u15 Z732 15),(R Z5185 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1831,Z6310,Z1831,Z1831⟩,⟨Z2755,(R (R Z7260 u82 82) u108 108),Z2755,Z2755⟩,Z3701⟩,⟨⟨(R u116 Z1005 116),(R Z5520 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2032,Z6616,Z2032,Z2032⟩,⟨(R u127 Z3050 127),(R Z7610 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3886⟩,⟨⟨Z1371,Z5764,Z1371,Z1371⟩,⟨Z2318,(R Z6809 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z7749 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4900 u8 8) u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1654 u88 88),Z6070,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7017 u108 108),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3575⟩,⟨⟨(R u79 Z755 79),(R Z5234 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R Z6442 u118 118),Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z7331,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3747⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5554 u90 90) u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2073,(R Z6655 u108 108),Z2073,Z2073⟩,⟨(R Z3097 u52 52),Z7643,(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z1403,(R Z5808 u102 102),Z1403,Z1403⟩,⟨Z2352,(R Z6840 u68 68),Z2352,Z2352⟩,⟨(R u63 Z3265 63),Z7778,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R (R Z4820 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4846 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1452,Z5868,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6877 u68 68) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3316,(R Z7826 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5107 u78 78) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z6200 u82 82),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u116 Z2683 116),(R Z7216 u82 82),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3633⟩,⟨⟨(R Z889 u22 22),Z5275,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1937,(R Z6551 u108 108),Z1937,Z1937⟩,⟨(R u113 Z2947 113),(R Z7469 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩,⟨⟨Z1235,Z5650,Z1235,Z1235⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6719 u68 68),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3175,(R Z7671 u118 118),Z3175,Z3175⟩,(R (R (R Z4753 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4864 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1501,(R Z5988 u68 68),Z1501,Z1501⟩,⟨(R u49 Z2509 49),Z6967,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z5151 u78 78),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1813,Z6250,Z1813,Z1813⟩,⟨(R u116 Z2699 116),(R Z7241 u82 82),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3682⟩,⟨⟨Z967,(R Z5420 u90 90),Z967,Z967⟩,⟨Z2009,Z6588,Z2009,Z2009⟩,⟨(R u106 Z2994 106),Z7590,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3868⟩,⟨⟨Z1301,(R Z5721 u102 102),Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R (R (R Z6762 u68 68) u82 82) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3222,Z7733,Z3222,Z3222⟩,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4882 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6023 u68 68) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6997,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3519⟩,⟨⟨(R u79 Z743 79),(R Z5189 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 Z1847 116),(R Z6330 u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2776 u22 22),(R (R Z7273 u82 82) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3716⟩,⟨⟨(R Z1046 u22 22),(R Z5526 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2038,Z6627,Z2038,Z2038⟩,⟨(R u127 Z3061 127),Z7614,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z3996 u8 8) u72 72) u90 90)⟩,⟨⟨Z1382,Z5783,Z1382,Z1382⟩,⟨Z2330,(R Z6817 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R Z7757 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z5059 u78 78) u90 90),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1659,(R Z6083 u108 108),Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R Z7025 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3582⟩,⟨⟨(R u15 Z768 15),Z5241,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),(R Z6474 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,Z7355,Z2855,Z2855⟩,Z3759⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5572 u90 90),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2081 u72 72),(R Z6674 u108 108),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u116 Z3112 116),(R Z7647 u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z1412,(R Z5813 u102 102),Z1412,Z1412⟩,⟨Z2362,(R (R Z6846 u68 68) u118 118),Z2362,Z2362⟩,⟨(R u63 Z3269 63),(R (R Z7789 u108 108) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R (R Z4824 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4850 u8 8) u72 72) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1471,Z5915,Z1471,Z1471⟩,⟨Z2475,(R Z6907 u82 82),Z2475,Z2475⟩,⟨Z3322,(R (R Z7844 u108 108) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5112 u78 78) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1786,(R Z6212 u82 82),Z1786,Z1786⟩,⟨(R u116 Z2687 116),(R Z7223 u82 82),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3641⟩,⟨⟨Z940,(R Z5283 u102 102),Z940,Z940⟩,⟨Z1941,(R Z6562 u118 118),Z1941,Z1941⟩,⟨(R u113 Z2956 113),Z7567,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3847⟩,⟨⟨Z1274,Z5662,Z1274,Z1274⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z6726 u68 68) u108 108),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3195,(R Z7681 u108 108),Z3195,Z3195⟩,(R (R (R Z4758 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4868 u8 8) u72 72) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1507,(R Z5994 u68 68),Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z6973,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3467⟩,⟨⟨Z695,(R (R Z5161 u78 78) u102 102),Z695,Z695⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R Z7248 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3688⟩,⟨⟨Z973,(R Z5477 u102 102),Z973,Z973⟩,⟨Z2019,Z6603,Z2019,Z2019⟩,⟨(R u106 Z3008 106),(R Z7595 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3876⟩,⟨⟨Z1341,Z5728,Z1341,Z1341⟩,⟨Z2248,(R Z6769 u68 68),Z2248,Z2248⟩,⟨(R Z3227 u118 118),(R Z7739 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4892 u8 8) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R Z7007 u118 118),Z2541,Z2541⟩,Z3547⟩,⟨⟨(R u79 Z747 79),(R Z5223 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z6342 u118 118),Z1871,Z1871⟩,⟨Z2806,(R (R Z7283 u82 82) u108 108),Z2806,Z2806⟩,Z3725⟩,⟨⟨(R u86 Z1053 86),(R Z5532 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2047,(R Z6636 u108 108),Z2047,Z2047⟩,⟨Z3071,(R Z7626 u108 108),Z3071,Z3071⟩,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z1392,Z5788,Z1392,Z1392⟩,⟨Z2342,(R Z6821 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z7764 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z5064 u78 78) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6094 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7032 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5248,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1925,Z6500,Z1925,Z1925⟩,⟨(R u24 Z2875 24),(R Z7378 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3763⟩,⟨⟨Z1168,(R Z5583 u90 90),Z1168,Z1168⟩,⟨(R Z2105 u42 42),(R (R Z6684 u108 108) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3127 63),Z7652,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4220 u102 102)⟩,⟨⟨Z1425,Z5824,Z1425,Z1425⟩,⟨(R Z2369 u42 42),(R (R Z6854 u68 68) u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3273 63),(R Z7801 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R (R Z4829 u8 8) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4855 u8 8) u72 72),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1481,(R (R Z5963 u68 68) u82 82),Z1481,Z1481⟩,⟨Z2479,(R Z6913 u82 82),Z2479,Z2479⟩,Z3351⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z5135 u78 78),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1791,(R Z6220 u82 82),Z1791,Z1791⟩,⟨(R u116 Z2691 116),(R Z7229 u82 82),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3649⟩,⟨⟨Z950,Z5301,Z950,Z950⟩,⟨Z1977,Z6568,Z1977,Z1977⟩,⟨Z2969,Z7574,Z2969,Z2969⟩,Z3858⟩,⟨⟨(R (R Z1286 u73 73) u90 90),Z5683,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2191,(R (R Z6748 u68 68) u82 82),Z2191,Z2191⟩,⟨Z3200,Z7690,Z3200,Z3200⟩,(R (R (R Z4764 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4873 u8 8) u72 72) u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1516,(R Z6003 u68 68),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6978,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3493⟩,⟨⟨(R u15 Z727 15),(R Z5171 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1823,Z6280,Z1823,Z1823⟩,⟨(R u113 Z2743 113),(R Z7253 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3694⟩,⟨⟨(R u24 Z981 24),(R Z5511 u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2028,(R Z6611 u108 108),Z2028,Z2028⟩,⟨(R u63 Z3025 63),Z7601,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩,⟨⟨Z1364,Z5748,Z1364,Z1364⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6786 u68 68),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u63 Z3233 63),(R Z7743 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4896 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1606,Z6058,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z7012,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3560⟩,⟨⟨(R u79 Z751 79),(R Z5227 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,Z6416,Z1894,Z1894⟩,⟨(R u127 Z2837 127),(R Z7289 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩,⟨⟨Z1063,(R Z5545 u90 90),Z1063,Z1063⟩,⟨(R Z2054 u8 8),(R Z6647 u118 118),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R Z3093 u52 52),Z7636,(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z1396,(R Z5793 u102 102),Z1396,Z1396⟩,⟨Z2347,(R Z6828 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7771 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R (R Z4815 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z5088 u78 78) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6099,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7178 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5258,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,Z6535,Z1929,Z1929⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7390 u108 108) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3810⟩,⟨⟨(R Z1180 u88 88),Z5606,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2110 106),(R Z6694 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3152 127),Z7659,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4392 u90 90)⟩,⟨⟨Z1429,Z5835,Z1429,Z1429⟩,⟨(R u106 Z2386 106),(R (R Z6861 u68 68) u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3293 127),(R Z7811 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R (R Z4835 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4840 u8 8) u72 72) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z1440 76),Z5863,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6868 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),Z7822,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z512,(R (R Z5104 u78 78) u90 90),Z512,Z512⟩,⟨(R Z1736 u42 42),(R Z6194 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2680 116),(R Z7195 u82 82),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3619⟩,⟨⟨(R Z886 u22 22),Z5267,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1934,Z6543,Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R Z7429 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩,⟨⟨(R u24 Z1200 24),Z5628,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u106 Z2167 106),(R Z6711 u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3164 127),Z7667,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4636⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4860 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1497,(R Z5978 u68 68),Z1497,Z1497⟩,⟨(R Z2503 u108 108),Z6961,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3375⟩,⟨⟨(R u79 Z658 79),(R Z5146 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,Z6242,Z1800,Z1800⟩,⟨(R u116 Z2696 116),(R Z7234 u82 82),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3668⟩,⟨⟨Z964,Z5309,Z964,Z964⟩,⟨Z2004,(R Z6583 u108 108),Z2004,Z2004⟩,⟨(R Z2989 u42 42),Z7587,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3863⟩,⟨⟨Z1295,(R Z5717 u102 102),Z1295,Z1295⟩,⟨Z2235,(R (R Z6757 u68 68) u82 82),Z2235,Z2235⟩,⟨Z3213,Z7717,Z3213,Z3213⟩,(R (R (R Z4770 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4879 u8 8) u72 72),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u86 Z1541 86),(R (R Z6012 u68 68) u108 108),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2532 113),Z6994,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3505⟩,⟨⟨(R u15 Z735 15),(R Z5186 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1833,Z6311,Z1833,Z1833⟩,⟨Z2765,(R Z7265 u82 82),Z2765,Z2765⟩,Z3703⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5521 u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2033,(R Z6622 u118 118),Z2033,Z2033⟩,⟨(R u127 Z3051 127),Z7611,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z3980 u8 8) u72 72) u78 78)⟩,⟨⟨Z1375,Z5778,Z1375,Z1375⟩,⟨Z2319,(R Z6811 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z7750,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4901 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1655,Z6075,Z1655,Z1655⟩,⟨(R u113 Z2575 113),Z7018,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3578⟩,⟨⟨(R u79 Z757 79),Z5236,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1913,Z6447,Z1913,Z1913⟩,⟨(R u127 Z2849 127),Z7333,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3749⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5555 u90 90) u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6659,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u116 Z3099 116),Z7644,(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z1405,(R Z5809 u102 102),Z1405,Z1405⟩,⟨Z2356,(R Z6841 u68 68),Z2356,Z2356⟩,⟨(R u63 Z3266 63),(R Z7780 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R (R Z4821 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4847 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1465,Z5869,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6879 u68 68) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z7828 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5109 u78 78) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1765,(R Z6202 u82 82),Z1765,Z1765⟩,⟨(R u116 Z2684 116),(R Z7217 u82 82),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3635⟩,⟨⟨Z917,Z5276,Z917,Z917⟩,⟨Z1938,(R Z6552 u108 108),Z1938,Z1938⟩,⟨(R u113 Z2952 113),(R Z7472 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩,⟨⟨Z1236,Z5652,Z1236,Z1236⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z6721 u68 68),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3177,Z7672,Z3177,Z3177⟩,(R (R (R (R Z4754 u8 8) u72 72) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4865 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1503,(R Z5990 u68 68),Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R Z6969 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3456⟩,⟨⟨(R Z692 u10 10),(R Z5153 u78 78),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1814,Z6252,Z1814,Z1814⟩,⟨Z2700,(R (R Z7243 u82 82) u108 108),Z2700,Z2700⟩,Z3683⟩,⟨⟨Z969,(R Z5427 u90 90),Z969,Z969⟩,⟨Z2010,(R Z6595 u118 118),Z2010,Z2010⟩,⟨(R u106 Z2997 106),Z7591,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3873⟩,⟨⟨Z1303,(R Z5722 u102 102),Z1303,Z1303⟩,⟨(R Z2240 u108 108),(R (R Z6763 u68 68) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3224 u118 118),Z7734,(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4889 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6999 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3524⟩,⟨⟨(R u79 Z744 79),(R Z5190 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 Z1850 116),(R Z6332 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2777 u22 22),(R Z7274 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3719⟩,⟨⟨(R Z1048 u22 22),(R Z5528 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2041,Z6631,Z2041,Z2041⟩,⟨(R u127 Z3062 127),Z7617,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z1388,Z5784,Z1388,Z1388⟩,⟨Z2338,(R Z6818 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z7759 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5061 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6084 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7027 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3585⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5243,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1920 u102 102),(R Z6476 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z7363,Z2859,Z2859⟩,Z3760⟩,⟨⟨Z1129,(R Z5573 u90 90),Z1129,Z1129⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z6675 u108 108),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u116 Z3115 116),Z7648,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R Z1415 u12 12),(R Z5814 u102 102),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2363,(R Z6847 u68 68),Z2363,Z2363⟩,⟨(R u63 Z3270 63),(R Z7790 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R (R Z4825 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4851 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1478,(R Z5954 u68 68),Z1478,Z1478⟩,⟨Z2476,(R Z6909 u82 82),Z2476,Z2476⟩,⟨Z3324,(R Z7845 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5114 u78 78) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1787,(R (R Z6214 u82 82) u108 108),Z1787,Z1787⟩,⟨(R u116 Z2688 116),(R Z7226 u82 82),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3642⟩,⟨⟨Z941,(R Z5284 u102 102),Z941,Z941⟩,⟨Z1942,(R Z6563 u118 118),Z1942,Z1942⟩,⟨(R u113 Z2958 113),Z7568,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3848⟩,⟨⟨(R (R Z1282 u73 73) u90 90),Z5668,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6727 u68 68),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3196,(R Z7683 u118 118),Z3196,Z3196⟩,(R (R (R (R Z4759 u8 8) u72 72) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4870 u8 8) u72 72) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1510,(R Z5995 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6974,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨(R Z696 u10 10),(R (R Z5163 u78 78) u102 102),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1819,(R Z6274 u108 108),Z1819,Z1819⟩,⟨(R u49 Z2719 49),(R Z7249 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3689⟩,⟨⟨(R u24 Z975 24),Z5504,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2024,Z6604,Z2024,Z2024⟩,⟨(R Z3013 u90 90),Z7596,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3878⟩,⟨⟨Z1343,Z5729,Z1343,Z1343⟩,⟨Z2250,(R Z6772 u68 68),Z2250,Z2250⟩,⟨(R Z3228 u118 118),Z7740,(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4893 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z7009,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3551⟩,⟨⟨(R u79 Z748 79),(R Z5224 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,Z6410,Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3726⟩,⟨⟨(R u86 Z1057 86),(R (R Z5533 u90 90) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2051,Z6638,Z2051,Z2051⟩,⟨Z3083,Z7629,Z3083,Z3083⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z1393,(R Z5790 u102 102),Z1393,Z1393⟩,⟨Z2343,(R Z6822 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z7765,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5067 u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6095 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7033,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5249 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1926,Z6507,Z1926,Z1926⟩,⟨(R Z2880 u52 52),Z7379,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3764⟩,⟨⟨(R Z1176 u88 88),Z5598,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2107 u42 42),(R Z6686 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3128 63),Z7653,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4316 u90 90)⟩,⟨⟨(R u76 Z1426 76),Z5828,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2375 106),(R Z6855 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3274 63),Z7802,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4830 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4856 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1490,(R (R Z5964 u68 68) u82 82),Z1490,Z1490⟩,⟨Z2494,(R (R Z6915 u82 82) u118 118),Z2494,Z2494⟩,Z3352⟩,⟨⟨Z618,(R Z5137 u78 78),Z618,Z618⟩,⟨Z1796,(R (R Z6226 u82 82) u118 118),Z1796,Z1796⟩,⟨(R u116 Z2692 116),(R Z7230 u82 82),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3651⟩,⟨⟨Z951,Z5302,Z951,Z951⟩,⟨Z1978,Z6571,Z1978,Z1978⟩,⟨Z2978,(R Z7576 u118 118),Z2978,Z2978⟩,Z3859⟩,⟨⟨Z1289,Z5694,Z1289,Z1289⟩,⟨Z2193,(R (R Z6751 u68 68) u82 82),Z2193,Z2193⟩,⟨Z3201,(R Z7700 u108 108),Z3201,Z3201⟩,(R (R (R Z4765 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z4874 u8 8) u72 72) u102 102),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1519,(R Z6004 u68 68),Z1519,Z1519⟩,⟨(R u113 Z2528 113),(R Z6980 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3495⟩,⟨⟨(R u15 Z728 15),(R Z5178 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1825,(R Z6286 u118 118),Z1825,Z1825⟩,⟨(R u113 Z2744 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3696⟩,⟨⟨(R u24 Z982 24),(R Z5515 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2029,(R Z6612 u108 108),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z7604,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩,⟨⟨Z1366,Z5750,Z1366,Z1366⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6788 u68 68) u108 108),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3237 63),Z7744,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R (R Z4799 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4897 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1629,Z6062,Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z7014 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3566⟩,⟨⟨(R u79 Z752 79),(R Z5229 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1896,Z6423,Z1896,Z1896⟩,⟨(R u127 Z2840 127),(R (R Z7292 u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3742⟩,⟨⟨Z1065,(R Z5547 u90 90),Z1065,Z1065⟩,⟨Z2061,(R Z6648 u118 118),Z2061,Z2061⟩,⟨Z3094,(R Z7638 u108 108),Z3094,Z3094⟩,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1398,(R Z5802 u102 102),Z1398,Z1398⟩,⟨Z2348,(R Z6832 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R Z7774 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R (R Z4816 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5098 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1712,(R Z6170 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z7179 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,Z6536,Z1930,Z1930⟩,⟨Z2912,(R Z7391 u108 108),Z2912,Z2912⟩,Z3811⟩,⟨⟨Z1181,Z5607,Z1181,Z1181⟩,⟨(R u106 Z2112 106),(R Z6695 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3153 127),Z7660,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4400 u90 90)⟩,⟨⟨(R u76 Z1430 76),Z5853,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6863 u68 68),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3294 127),(R Z7813 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R (R Z4836 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4841 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1442 u90 90),Z5864,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6869 u68 68) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7823 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z5105 u78 78) u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1737 u42 42),(R Z6195 u82 82),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u116 Z2681 116),(R (R Z7197 u82 82) u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3620⟩,⟨⟨(R Z887 u22 22),Z5271,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1935,Z6547,Z1935,Z1935⟩,⟨(R u113 Z2943 113),(R Z7456 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩,⟨⟨(R u24 (R Z1204 u22 22) 24),Z5639,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z6714 u68 68) u82 82),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3165 127),(R Z7668 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4678⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4862 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1499,(R Z5979 u68 68),Z1499,Z1499⟩,⟨Z2504,Z6962,Z2504,Z2504⟩,Z3378⟩,⟨⟨(R u79 Z659 79),(R Z5147 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,Z6244,Z1808,Z1808⟩,⟨(R u116 Z2697 116),(R (R Z7236 u82 82) u118 118),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3670⟩,⟨⟨Z965,(R Z5418 u90 90),Z965,Z965⟩,⟨Z2006,(R Z6584 u108 108),Z2006,Z2006⟩,⟨(R Z2990 u42 42),Z7588,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3864⟩,⟨⟨Z1297,(R Z5719 u102 102),Z1297,Z1297⟩,⟨(R Z2236 u108 108),(R (R (R Z6759 u68 68) u82 82) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3215,(R Z7726 u108 108),Z3215,Z3215⟩,(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4880 u8 8) u72 72),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z6015 u68 68),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2533 113),Z6995,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3506⟩,⟨⟨(R u15 Z741 15),(R Z5187 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1836,Z6318,Z1836,Z1836⟩,⟨Z2767,(R (R Z7270 u82 82) u118 118),Z2767,Z2767⟩,Z3704⟩,⟨⟨Z1023,(R Z5522 u90 90),Z1023,Z1023⟩,⟨Z2035,(R Z6623 u118 118),Z2035,Z2035⟩,⟨(R u127 Z3056 127),Z7612,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1376,Z5779,Z1376,Z1376⟩,⟨Z2326,(R (R Z6813 u68 68) u108 108),Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R Z7752 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R (R Z4804 u8 8) u72 72) u102 102)⟩⟩,⟨⟨⟨Z244,(R (R Z4902 u8 8) u72 72),Z244,Z244⟩,⟨(R Z1656 u88 88),Z6076,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,(R Z7020 u118 118),Z2594,Z2594⟩,Z3579⟩,⟨⟨(R u15 Z761 15),Z5237,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1917,Z6448,Z1917,Z1917⟩,⟨(R u127 Z2850 127),Z7336,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5558 u90 90) u102 102),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6667 u118 118),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u116 Z3106 116),Z7645,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z1407,(R Z5810 u102 102),Z1407,Z1407⟩,⟨Z2357,(R (R Z6843 u68 68) u108 108),Z2357,Z2357⟩,⟨(R u63 Z3267 63),Z7781,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R (R (R Z4822 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4848 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1468,Z5870,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6883 u68 68) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,Z7829,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5110 u78 78) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1770,(R Z6207 u82 82),Z1770,Z1770⟩,⟨(R u116 Z2685 116),(R Z7220 u82 82),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3637⟩,⟨⟨Z922,(R Z5280 u102 102),Z922,Z922⟩,⟨Z1939,Z6555,Z1939,Z1939⟩,⟨(R u113 Z2953 113),Z7473,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3831⟩,⟨⟨Z1259,(R Z5654 u102 102),Z1259,Z1259⟩,⟨(R u106 Z2179 106),(R Z6723 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3182,(R Z7676 u118 118),Z3182,Z3182⟩,(R (R (R Z4756 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4866 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1504,(R Z5991 u68 68),Z1504,Z1504⟩,⟨(R u49 Z2511 49),Z6970,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3458⟩,⟨⟨(R Z693 u10 10),(R (R Z5159 u78 78) u102 102),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1815,Z6254,Z1815,Z1815⟩,⟨(R u49 Z2705 49),(R Z7244 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3684⟩,⟨⟨Z970,(R Z5430 u90 90),Z970,Z970⟩,⟨Z2015,Z6599,Z2015,Z2015⟩,⟨(R u106 Z3003 106),(R Z7592 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3874⟩,⟨⟨Z1306,(R Z5723 u102 102),Z1306,Z1306⟩,⟨Z2241,(R Z6766 u68 68),Z2241,Z2241⟩,⟨(R Z3225 u118 118),(R Z7736 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R (R (R Z4775 u8 8) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4890 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z7000,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3525⟩,⟨⟨(R u79 Z745 79),(R Z5208 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u116 Z1856 116),Z6334,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2778 u22 22),(R (R Z7276 u82 82) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3722⟩,⟨⟨(R u86 Z1051 86),(R Z5529 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2042,(R Z6634 u108 108),Z2042,Z2042⟩,⟨(R u127 Z3063 127),(R Z7623 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1389,Z5785,Z1389,Z1389⟩,⟨Z2339,(R Z6819 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u22 22),(R Z5062 u78 78),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6086,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7029 u108 108) u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3586⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5245,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1922 u102 102),Z6495,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u24 Z2869 24),(R Z7365 u108 108),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3761⟩,⟨⟨(R u24 Z1130 24),(R Z5577 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2083,(R (R Z6682 u108 108) u118 118),Z2083,Z2083⟩,⟨(R Z3120 u108 108),(R Z7650 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1416,(R Z5815 u102 102),Z1416,Z1416⟩,⟨Z2364,(R Z6849 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3271 63),(R Z7798 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4853 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1479,(R Z5955 u68 68),Z1479,Z1479⟩,⟨Z2477,(R Z6910 u82 82),Z2477,Z2477⟩,Z3326⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z5127 u78 78),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1788,(R (R Z6216 u82 82) u108 108),Z1788,Z1788⟩,⟨(R u116 Z2689 116),(R Z7227 u82 82),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3644⟩,⟨⟨Z948,Z5287,Z948,Z948⟩,⟨Z1943,(R Z6564 u118 118),Z1943,Z1943⟩,⟨Z2961,Z7571,Z2961,Z2961⟩,Z3849⟩,⟨⟨(R Z1283 u90 90),(R Z5674 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6729 u68 68) u118 118),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3197,Z7684,Z3197,Z3197⟩,(R (R (R Z4760 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4871 u8 8) u72 72) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1512,(R Z5996 u68 68),Z1512,Z1512⟩,⟨(R u113 Z2525 113),Z6975,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨(R Z697 u10 10),(R (R Z5164 u78 78) u102 102),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1820,(R Z6276 u108 108),Z1820,Z1820⟩,⟨(R u113 Z2738 113),(R Z7250 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3690⟩,⟨⟨(R u24 Z976 24),(R Z5509 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2025,Z6607,Z2025,Z2025⟩,⟨Z3018,Z7598,Z3018,Z3018⟩,Z3879⟩,⟨⟨Z1355,Z5741,Z1355,Z1355⟩,⟨Z2259,(R (R Z6774 u68 68) u108 108),Z2259,Z2259⟩,⟨(R Z3229 u118 118),Z7741,(R Z3229 u118 118),(R Z3229 u118 118)⟩,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4894 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6042,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z7010,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3553⟩,⟨⟨(R u79 Z749 79),(R Z5225 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1892,Z6411,Z1892,Z1892⟩,⟨(R u63 Z2826 63),(R (R Z7286 u82 82) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3729⟩,⟨⟨(R u86 Z1058 86),(R Z5539 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2052 u8 8),Z6639,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3087,(R Z7632 u118 118),Z3087,Z3087⟩,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z1394,(R Z5791 u102 102),Z1394,Z1394⟩,⟨Z2344,(R (R Z6824 u68 68) u108 108),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7768 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R (R Z4813 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5069 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6096 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z7036 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5252,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1927,(R Z6514 u108 108),Z1927,Z1927⟩,⟨(R u116 Z2891 116),(R Z7381 u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3765⟩,⟨⟨(R Z1177 u88 88),(R Z5599 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2108 u42 42),(R Z6687 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),(R Z7655 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4372 u90 90)⟩,⟨⟨Z1427,Z5833,Z1427,Z1427⟩,⟨Z2377,(R Z6856 u68 68),Z2377,Z2377⟩,⟨(R u127 Z3291 127),(R Z7806 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R (R Z4832 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4857 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1492,(R Z5966 u68 68),Z1492,Z1492⟩,⟨Z2495,(R Z6916 u82 82),Z2495,Z2495⟩,Z3357⟩,⟨⟨(R u15 Z621 15),(R (R Z5139 u78 78) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1797,(R (R Z6227 u82 82) u118 118),Z1797,Z1797⟩,⟨(R u116 Z2693 116),(R Z7231 u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3661⟩,⟨⟨Z952,Z5303,Z952,Z952⟩,⟨Z1989,Z6575,Z1989,Z1989⟩,⟨Z2980,Z7577,Z2980,Z2980⟩,Z3860⟩,⟨⟨Z1290,Z5700,Z1290,Z1290⟩,⟨Z2212,(R (R Z6752 u68 68) u82 82),Z2212,Z2212⟩,⟨Z3203,(R Z7713 u108 108),Z3203,Z3203⟩,(R (R (R Z4766 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4875 u8 8) u72 72) u102 102),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u86 Z1528 86),(R Z6007 u68 68),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2529 113),Z6985,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3496⟩,⟨⟨(R u15 Z730 15),(R Z5179 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1827,Z6290,Z1827,Z1827⟩,⟨(R u113 Z2745 113),(R Z7256 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩,⟨⟨Z984,(R Z5517 u90 90),Z984,Z984⟩,⟨Z2030,Z6614,Z2030,Z2030⟩,⟨(R u127 Z3045 127),(R Z7607 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3884⟩,⟨⟨Z1369,Z5752,Z1369,Z1369⟩,⟨Z2295,(R Z6806 u68 68),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z7746 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4898 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1644,Z6063,Z1644,Z1644⟩,⟨(R u49 Z2551 49),Z7015,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3572⟩,⟨⟨(R u79 Z753 79),(R Z5230 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,(R Z6430 u108 108),Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z7322,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3745⟩,⟨⟨Z1075,(R Z5550 u90 90),Z1075,Z1075⟩,⟨Z2062,Z6651,Z2062,Z2062⟩,⟨(R Z3095 u52 52),(R Z7641 u118 118),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z1399,(R Z5806 u102 102),Z1399,Z1399⟩,⟨Z2350,(R (R Z6834 u68 68) u108 108),Z2350,Z2350⟩,⟨(R u127 Z3263 127),Z7776,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R (R (R Z4817 u8 8) u72 72) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z5100 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1733 u42 42),(R Z6172 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2636 113),(R Z7181 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5263,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,Z6538,Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R Z7393 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩,⟨⟨(R u24 Z1187 24),Z5613,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u106 Z2115 106),(R Z6696 u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3154 127),(R Z7662 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4412 u90 90)⟩,⟨⟨(R u76 Z1437 76),Z5855,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2401,(R (R Z6864 u68 68) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3295 127),(R Z7817 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R (R Z4837 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4845 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1447,Z5865,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7825 u108 108) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5106 u78 78) u90 90) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 Z1752 106),(R Z6196 u82 82),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2682 116),(R Z7215 u82 82),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3632⟩,⟨⟨Z888,Z5273,Z888,Z888⟩,⟨Z1936,Z6548,Z1936,Z1936⟩,⟨(R u113 Z2946 113),Z7461,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3827⟩,⟨⟨(R u24 (R (R Z1208 u8 8) u22 22) 24),Z5640,(R u24 (R (R Z1208 u8 8) u22 22) 24),(R u24 (R (R Z1208 u8 8) u22 22) 24)⟩,⟨(R u106 Z2170 106),(R Z6718 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3166 127),Z7669,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4751 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4863 u8 8) u72 72),Z88,Z88⟩,⟨Z1500,(R Z5980 u68 68),Z1500,Z1500⟩,⟨(R Z2505 u108 108),(R Z6966 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3380⟩,⟨⟨(R u79 Z660 79),(R (R Z5148 u78 78) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,Z6246,Z1812,Z1812⟩,⟨(R u116 Z2698 116),(R Z7237 u82 82),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3680⟩,⟨⟨Z966,(R Z5419 u90 90),Z966,Z966⟩,⟨Z2007,Z6587,Z2007,Z2007⟩,⟨Z2992,Z7589,Z2992,Z2992⟩,Z3866⟩,⟨⟨Z1299,(R Z5720 u102 102),Z1299,Z1299⟩,⟨(R Z2237 u108 108),(R (R Z6760 u68 68) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3219,Z7729,Z3219,Z3219⟩,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,(R (R Z4881 u8 8) u72 72),Z194,Z194⟩,⟨Z1553,(R Z6016 u68 68),Z1553,Z1553⟩,⟨(R u113 Z2534 113),(R Z6996 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨(R u79 Z742 79),(R Z5188 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1845,Z6323,Z1845,Z1845⟩,⟨(R Z2775 u22 22),(R Z7272 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3706⟩,⟨⟨(R Z1045 u22 22),(R (R Z5523 u90 90) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2036,(R Z6624 u118 118),Z2036,Z2036⟩,⟨(R u127 Z3057 127),(R Z7613 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z1381,Z5781,Z1381,Z1381⟩,⟨Z2329,(R (R Z6816 u68 68) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7753,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4805 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z4903 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1657 u88 88),(R Z6082 u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2607 49),Z7021,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3581⟩,⟨⟨(R u15 Z762 15),(R Z5238 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),Z6455,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R Z7338 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5562 u90 90),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6671,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u116 Z3108 116),Z7646,(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z1409,(R Z5812 u102 102),Z1409,Z1409⟩,⟨Z2358,(R Z6844 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R Z7782 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R (R Z4823 u8 8) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4849 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1470,Z5871,Z1470,Z1470⟩,⟨Z2454,(R Z6905 u82 82),Z2454,Z2454⟩,⟨Z3320,(R Z7832 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5111 u78 78) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1782,(R Z6211 u82 82),Z1782,Z1782⟩,⟨(R u116 Z2686 116),(R (R Z7222 u82 82) u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3639⟩,⟨⟨Z938,(R Z5281 u102 102),Z938,Z938⟩,⟨Z1940,Z6556,Z1940,Z1940⟩,⟨(R u113 Z2955 113),(R Z7482 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3842⟩,⟨⟨Z1260,Z5660,Z1260,Z1260⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6724 u68 68),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3194,(R (R Z7680 u108 108) u118 118),Z3194,Z3194⟩,(R (R (R Z4757 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4867 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1506,(R Z5992 u68 68),Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z6972,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R Z694 u10 10),(R (R Z5160 u78 78) u102 102),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1817,Z6256,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z7247 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨(R u24 Z971 24),Z5469,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2016,Z6600,Z2016,Z2016⟩,⟨(R u106 Z3005 106),Z7593,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3875⟩,⟨⟨(R Z1309 u10 10),(R Z5724 u102 102),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2247,(R Z6767 u68 68),Z2247,Z2247⟩,⟨Z3226,Z7737,Z3226,Z3226⟩,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4891 u8 8) u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z7001,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3546⟩,⟨⟨(R u79 Z746 79),(R Z5222 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6336,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2779 u22 22),(R Z7277 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3724⟩,⟨⟨(R u86 Z1052 86),(R Z5531 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2044,(R Z6635 u108 108),Z2044,Z2044⟩,⟨Z3068,(R (R Z7625 u108 108) u118 118),Z3068,Z3068⟩,(R (R Z4005 u8 8) u72 72)⟩,⟨⟨Z1390,Z5786,Z1390,Z1390⟩,⟨Z2341,(R Z6820 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3254 127),(R Z7762 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u72 72) u78 78) u102 102),(R Z5063 u78 78),(R (R (R (R Z295 u66 66) u72 72) u78 78) u102 102),(R (R (R (R Z295 u66 66) u72 72) u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6088,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7030 u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3589⟩,⟨⟨(R u79 Z794 79),Z5247,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,Z6496,Z1923,Z1923⟩,⟨(R u24 Z2874 24),Z7377,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3762⟩,⟨⟨Z1167,(R Z5581 u90 90),Z1167,Z1167⟩,⟨(R Z2104 u42 42),(R (R Z6683 u108 108) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,Z7651,Z3124,Z3124⟩,(R Z4200 u90 90)⟩,⟨⟨(R Z1418 u12 12),(R Z5816 u102 102),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2368,(R (R Z6851 u68 68) u108 108),Z2368,Z2368⟩,⟨(R u63 Z3272 63),Z7799,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4828 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4854 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1480,(R (R Z5962 u68 68) u82 82),Z1480,Z1480⟩,⟨Z2478,(R (R Z6912 u82 82) u108 108),Z2478,Z2478⟩,Z3328⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z5129 u78 78) u102 102),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1789,(R Z6218 u82 82),Z1789,Z1789⟩,⟨(R u116 Z2690 116),(R Z7228 u82 82),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3647⟩,⟨⟨Z949,Z5299,Z949,Z949⟩,⟨Z1944,Z6567,Z1944,Z1944⟩,⟨Z2965,(R Z7573 u108 108),Z2965,Z2965⟩,Z3854⟩,⟨⟨(R (R Z1285 u73 73) u90 90),(R Z5678 u102 102),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2189,(R Z6730 u68 68),Z2189,Z2189⟩,⟨Z3199,(R Z7687 u118 118),Z3199,Z3199⟩,(R (R (R Z4762 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4872 u8 8) u72 72) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1513,(R Z5999 u68 68),Z1513,Z1513⟩,⟨(R u113 Z2526 113),(R Z6977 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491⟩,⟨⟨(R u15 Z726 15),(R Z5168 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,Z6278,Z1822,Z1822⟩,⟨(R u113 Z2739 113),(R (R Z7252 u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3691⟩,⟨⟨Z978,(R Z5510 u90 90),Z978,Z978⟩,⟨Z2027,(R Z6610 u108 108),Z2027,Z2027⟩,⟨(R u63 Z3024 63),(R Z7600 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩,⟨⟨Z1363,Z5747,Z1363,Z1363⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6775 u68 68),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3232 63),Z7742,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4895 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6050,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R Z7011 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3555⟩,⟨⟨(R u79 Z750 79),(R (R Z5226 u90 90) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1893,Z6412,Z1893,Z1893⟩,⟨(R u127 Z2834 127),(R (R Z7288 u82 82) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩,⟨⟨(R u86 Z1059 86),(R Z5541 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2053 u8 8),Z6640,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z3092 u52 52),Z7633,(R Z3092 u52 52),(R Z3092 u52 52)⟩,(R (R (R Z4016 u8 8) u72 72) u102 102)⟩,⟨⟨Z1395,(R Z5792 u102 102),Z1395,Z1395⟩,⟨Z2345,(R (R Z6827 u68 68) u118 118),Z2345,Z2345⟩,⟨(R u127 Z3259 127),Z7769,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R (R Z4814 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5071 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6098,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7176 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5254,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1928,(R Z6516 u108 108),Z1928,Z1928⟩,⟨(R u116 Z2902 116),Z7382,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3774⟩,⟨⟨(R Z1179 u88 88),Z5605,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2109,(R Z6688 u108 108),Z2109,Z2109⟩,⟨(R u127 Z3151 127),(R Z7658 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4388 u90 90) u102 102)⟩,⟨⟨(R u76 Z1428 76),Z5834,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u106 Z2380 106),(R (R Z6858 u68 68) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3292 127),(R (R Z7810 u108 108) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R (R Z4834 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4858 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1495,(R Z5968 u68 68),Z1495,Z1495⟩,⟨(R Z2501 u108 108),Z6925,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3359⟩,⟨⟨(R u15 Z622 15),(R Z5144 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1798,(R Z6231 u82 82),Z1798,Z1798⟩,⟨(R u116 Z2694 116),(R Z7232 u82 82),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3665⟩,⟨⟨Z960,Z5306,Z960,Z960⟩,⟨Z2001,Z6576,Z2001,Z2001⟩,⟨(R Z2986 u42 42),Z7581,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3861⟩,⟨⟨Z1292,Z5713,Z1292,Z1292⟩,⟨Z2214,(R (R Z6754 u68 68) u82 82),Z2214,Z2214⟩,⟨Z3209,Z7714,Z3209,Z3209⟩,(R (R (R Z4767 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4877 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1530,(R Z6008 u68 68),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6992,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨(R u15 Z731 15),(R Z5183 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1829,Z6292,Z1829,Z1829⟩,⟨(R Z2750 u118 118),(R Z7258 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3699⟩,⟨⟨(R u24 Z987 24),(R Z5518 u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2031,Z6615,Z2031,Z2031⟩,⟨(R u127 Z3049 127),Z7608,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3885⟩,⟨⟨Z1370,Z5763,Z1370,Z1370⟩,⟨Z2300,(R Z6808 u68 68),Z2300,Z2300⟩,⟨(R u63 Z3241 63),Z7747,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4899 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1653 u88 88),Z6064,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7016,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3574⟩,⟨⟨(R u79 Z754 79),(R Z5231 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z6432 u108 108),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z7325,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3746⟩,⟨⟨(R u86 Z1110 86),(R (R Z5553 u90 90) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2064,(R Z6654 u108 108),Z2064,Z2064⟩,⟨(R Z3096 u52 52),Z7642,(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z1401,(R Z5807 u102 102),Z1401,Z1401⟩,⟨Z2351,(R Z6839 u68 68),Z2351,Z2351⟩,⟨Z3264,(R Z7777 u108 108),Z3264,Z3264⟩,(R (R (R Z4818 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z5102 u78 78) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1734 u42 42),(R Z6184 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2678 116),(R (R Z7183 u82 82) u108 108),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3617⟩,⟨⟨Z878,Z5264,Z878,Z878⟩,⟨Z1932,Z6539,Z1932,Z1932⟩,⟨(R u49 Z2921 49),(R Z7397 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3814⟩,⟨⟨(R u24 Z1189 24),Z5615,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2121,Z6700,Z2121,Z2121⟩,⟨(R u127 Z3162 127),Z7663,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4574⟩,⟨⟨Z1438,Z5859,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6865 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7818 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R (R Z4838 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25416 ok25416)
