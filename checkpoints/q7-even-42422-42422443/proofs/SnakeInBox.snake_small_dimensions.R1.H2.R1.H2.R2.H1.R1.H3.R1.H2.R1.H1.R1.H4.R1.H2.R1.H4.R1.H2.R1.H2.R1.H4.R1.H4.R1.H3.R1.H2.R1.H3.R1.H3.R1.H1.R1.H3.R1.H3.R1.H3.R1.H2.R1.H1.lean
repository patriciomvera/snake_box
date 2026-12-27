import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s36755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 107759119597636) (lf 57349)) (node (lf 1318945) (lf 783705503086870544) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 9150449853951027707962) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 108861046964236) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490004101) (lf 3473791) (lf 13490004101) (lf 13490004101)) (node (lf 11745452199) (lf 9150566924451595370512) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 1117005970708299854) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410180837560) (lf 134150351650836) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 2214731785) (lf 1135014318951071772) (lf 2214731785) (lf 2214731785)) (node (lf 66524279136281) (lf 131948912214040) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 9298276025712291807322) (lf 843877) (lf 843877)) (node (lf 1153058960071049406) (lf 103366441533496) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1946378259) (lf 1116998271643877440) (lf 1946378259) (lf 1946378259)) (node (lf 12953559225) (lf 819750795330633774) (lf 12953559225) (lf 12953559225)) (node (lf 16040943787) (lf 118754235899992) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 1062940778773151782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3244381) (lf 9002984000946279481426) (lf 1597575)) (node (lf 417827) (lf 918820095554453520) (lf 417827) (lf 417827)) (node (lf 129756131049612) (lf 9298239979323086733370) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104933028069) (lf 6789203536828359393292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 89619862028304) (lf 13624369291) (lf 13624369291)) (node (lf 1974465) (lf 112161863352344) (lf 1974465) (lf 1974465)) (node (lf 118211661586583) (lf 1135043458961997944) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 882786896999645204) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1080959579020197934) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 900819991501651996) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 909804096918732812) (lf 1925315) (lf 1925315)) (node (lf 2105537) (lf 12617318460) (lf 2105537) (lf 2105537))) (node (node (lf 8043618171440365453450) (lf 131954818703472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 927837186387722286) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057823949) (lf 93467615510536) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309875) (lf 846777891995222072) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 837748701165731856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 184725470298128) (lf 1135019269169315904) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577880247) (lf 846753701934104588) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093893) (lf 13691805720) (lf 112710479093893) (lf 112710479093893)) (node (lf 16443187379) (lf 112162668757016) (lf 16443187379) (lf 16443187379)) (node (lf 136903762043081) (lf 1135026966556016730) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067180221) (lf 101166210285606) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182981046451145187346) (lf 864793393975787578) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723839311931) (lf 8855301932278463594524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 13556768842) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 13556842570) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 136353133650040) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 9150449851752004452406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 7748461248061741924360) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 9002920936257845018680) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 1135017066924834832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327403610195) (lf 9150566950839874437184) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950812216) (lf 1098955282677727244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 109962102800412) (lf 5301985295) (lf 5301985295)) (node (lf 31339772698647) (lf 131954818023448) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605909) (lf 9298276019115222040654) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 118758665027626) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 109964048203811) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 1135019266753396764) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044900) (lf 1062950674377728056) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244315) (lf 16375513192) (lf 3244315) (lf 3244315))) (node (node (lf 516123) (lf 131954482479188) (lf 516123) (lf 516123)) (node (lf 118760746303684) (lf 963870381587464246) (lf 118760746303684) (lf 118760746303684)) (node (lf 13577380161132323242088) (lf 74773770764296) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 9002956967253887303740) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548869) (lf 3473751) (lf 9002956972751445442630) (lf 548869)) (node (lf 2214797329) (lf 109960826650640) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478226456770) (lf 1080973874214862906) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007157) (lf 9395994636) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 89619861536784) (lf 2885787659) (lf 2885787659)) (node (lf 16040452263) (lf 837755296490422296) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 131954818023508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615707) (lf 7231952420594004721684) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520417976457) (lf 864786796906020910) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622839) (lf 1080981565829988376) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 9127583752) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 115461069619256) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644171) (lf 13691846691) (lf 3959644171) (lf 3959644171)) (node (lf 9445602264933595545760) (lf 918839888777314350) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9224444023324234301610) (lf 76974940848136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440941) (lf 7231952432688632627242) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3318163) (lf 9003074072938827055186) (lf 1335443)) (node (lf 1368103) (lf 9297861653864642740240) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 109964048367680) (lf 5302214727) (lf 5302214727)) (node (lf 1135043461982863588) (lf 7231952416195958210572) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957195) (lf 1080953530431176720) (lf 1140957195) (lf 1140957195)) (node (lf 32439284424723) (lf 864791188308672536) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108004270018969750) (lf 1135020369486250062) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 70926889492541) (lf 7748542319452104507412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 7084387479601361141788) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 1062926485121916940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 115461874925636) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 138551888470140) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 1080959575597416494) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135039063399416036) (lf 107761266884616) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506487) (lf 7969876246530466807864) (lf 3506487) (lf 3506487)))) (node (node (node (lf 882786900221427845) (lf 3375473) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12349390984) (lf 864770298930003984) (lf 12349390984) (lf 12349390984)) (node (lf 102158438020456222141603906) (lf 9150512907644345892928) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 882782498953134092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918820095555379338) (lf 131948911812632) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685090965) (lf 112163071459352) (lf 12685090965) (lf 12685090965)) (node (lf 51133398278219) (lf 963883575726997582) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 111061815083046) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312403) (lf 112162669617210) (lf 10537312403) (lf 10537312403)) (node (lf 4362575901) (lf 927851484870721564) (lf 4362575901) (lf 4362575901)) (node (lf 7047274535) (lf 852031) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 14093615186) (lf 3408145) (lf 3408145))) (node (node (lf 6936696433977169445004) (lf 963883580894396494) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023060679) (lf 109963377279030) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943823) (lf 7748479262460251439112) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 8707809059874974351416) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 981896878617214992) (lf 7315218445) (lf 7315218445)) (node (lf 51132995624981) (lf 9298276011418640646208) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554777) (lf 93468420816916) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892722831) (lf 112161126055964) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 13690896408) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846287716436) (lf 1080983764853276756) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 909407) (lf 134151828045866) (lf 909407) (lf 909407))) (node (node (lf 31337759301641) (lf 112163072270400) (lf 31337759301641) (lf 31337759301641)) (node (lf 516151) (lf 9150512887853136592924) (lf 516151) (lf 516151)) (node (lf 1621361844068098150) (lf 1062957271447494724) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473693) (lf 6936741474914936373286) (lf 3473693) (lf 3473693))) (node (node (lf 516111) (lf 1080981569252753494) (lf 516111) (lf 516111)) (node (lf 118760746287240) (lf 8043744286519220420662) (lf 118760746287240) (lf 118760746287240)) (node (lf 1990771) (lf 6272559594774731063308) (lf 1990771) (lf 1990771)) (node (lf 3178833) (lf 1098981670956793916) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1098987168515031110) (lf 1106053)) (node (lf 12953329821) (lf 963849490866044944) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 1117004870257147962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 6272640659568023879692) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033517067) (lf 837759150552727568) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 927827290380009496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 1080981571735781462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 9002839851673342902292) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 112163273687086) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711688377) (lf 1117024657037197336) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 972852292678778888) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 129754720993336) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 113263121031246) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 927851486078681134) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 630578721601978376) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408175) (lf 1098971775352143914) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 7084369458605781860368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130855776895174) (lf 1117002671636545600) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121147479) (lf 7969822179145682452492) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946263557) (lf 107212852920344) (lf 1946263557) (lf 1946263557)) (node (lf 12282388627) (lf 100061195714584) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 136353133035604) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419804) (lf 9002956945263654748180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 112163273752630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 837755298235498524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 81370236551188) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 134153572876356) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 13691543636) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 918844288368394372) (lf 7084387493895012302902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1135039063399366860) (lf 118756383326216) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3473723) (lf 9002893914660080746552) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 7181033515) (lf 9150449830861283524624) (lf 7181033515) (lf 7181033515)) (node (lf 133605092909203) (lf 1080969471202066496) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440295481) (lf 909804096717406220) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140973579) (lf 138549404860440) (lf 1140973579) (lf 1140973579)) (node (lf 103366442500244) (lf 981890277923356696) (lf 103366442500244) (lf 103366442500244)) (node (lf 104576584825608357357895706) (lf 1135020364117213262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910140) (lf 129753513033766) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1677910023) (lf 102265520816186) (lf 1677910023) (lf 1677910023)) (node (lf 12953559227) (lf 1080973872201596956) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 16375513183) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 14496268376) (lf 3277077) (lf 3277077))) (node (node (lf 846763051944411276) (lf 1135020366734786638) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7896134315035445444742) (lf 1117002670965456950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040714415) (lf 9002857859474782650376) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 9002983986652628320312) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188959098322862084) (lf 3441021) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351139265865924620) (lf 981863889644453904) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51133264076869) (lf 119860459274330) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283577) (lf 107762072190996) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706439) (lf 89620667334684) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 136353133035544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 1135043453861691476) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 108863597101106) (lf 2105583) (lf 2105583))) (node (node (lf 31338296188937) (lf 105564055699520) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564855) (lf 1116978477548601372) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1062958370959122502) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 846767995585265702) (lf 3408159) (lf 3408159))) (node (node (lf 1319055) (lf 1117012565295038554) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 9150666024534118629430) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 666609716838957068) (lf 7852679219) (lf 7852679219)) (node (lf 3293521) (lf 7748542345840383574084) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1098989367538188362) (lf 1597573)) (node (lf 1581217) (lf 1134986279256260624) (lf 1581217) (lf 1581217)) (node (lf 130305886822541) (lf 1080966172667183162) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936103172250566740) (lf 8707610877302113878028) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624254603) (lf 109964250185744) (lf 13624254603) (lf 13624254603)) (node (lf 12953444497) (lf 1134992876326060056) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748119) (lf 1117012567778066522) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 846758099980615700) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 95663149309998) (lf 5570207763) (lf 5570207763)) (node (lf 94902964506261946789871642) (lf 918829991964557340) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990887) (lf 9396019212) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 111063291478076) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 119860190797914) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1135017068938100782) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 7748299118475156291592) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522863) (lf 7305757431078695960632) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 7896026197850478526480) (lf 15503581351) (lf 15503581351)) (node (lf 1071970524325265550) (lf 963882483328925760) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130791) (lf 7231970430594467725324) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479093899) (lf 105564055535640) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816619585683) (lf 1116992771199516696) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691900403601495457816) (lf 1117010369023246422) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 114852565098911132447113276) (lf 1098959680724238356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46731190542357) (lf 1080963977066709046) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 900825489059872796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 11409285162) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 13288407110) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736230924) (lf 119860459233370) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 7600923349557583544374) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 134149546344456) (lf 7449960527) (lf 7449960527)) (node (lf 3408193) (lf 7748542339243313807416) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 129205167022219) (lf 109960827142160) (lf 129205167022219) (lf 129205167022219)) (node (lf 1089990970752647314) (lf 8855401031261475225664) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621024313) (lf 972854492306014220) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3154239499) (lf 837759151358033948) (lf 3154239499) (lf 3154239499)) (node (lf 134153036562580) (lf 113263120072728) (lf 134153036562580) (lf 134153036562580)) (node (lf 120410617757850) (lf 9298122896727891165262) (lf 120410617757850) (lf 120410617757850)) (node (lf 1056887) (lf 103365502009386) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 1080966176089964602) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 112160655704092) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 828755796300333098) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 852060) (lf 3408153) (lf 3408153))) (node (node (lf 270351) (lf 119859854393428) (lf 270351) (lf 270351)) (node (lf 119310502125765) (lf 1117004869988712502) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211049) (lf 8707773004689676255240) (lf 7584211049) (lf 7584211049)) (node (lf 3293511) (lf 9002893916859104002108) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9731907719) (lf 3359103) (lf 9731907719) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 8855401004873196158992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972254741) (lf 113263120121934) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284664) (lf 118757188632596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 981897974504865816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1769632) (lf 9150666042126304673878) (lf 1769632) (lf 1769632)) (node (lf 2056383) (lf 11946131506) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252196339615170568) (lf 981890282822516800) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705601592) (lf 8855419025868775440412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 1062960569982378058) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 891803991859052582) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 1135039058432458864) (lf 1564827) (lf 1564827)) (node (lf 113813212455051) (lf 7600923351756606799930) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662547) (lf 97865930522636) (lf 16443662547) (lf 16443662547)) (node (lf 3227987) (lf 945863680062013508) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 1098986069003305028) (lf 90117)) (node (lf 2214830105) (lf 819734300642705424) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 9298023806540972556346) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 111060070252556) (lf 16846315699) (lf 16846315699))) (node (node (lf 13490069641) (lf 3506559) (lf 13490069641) (lf 13490069641)) (node (lf 11745452175) (lf 9298140877041540218896) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 1135020369217814606) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 6936723450620822208532) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 819750800632234030) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023577) (lf 136347495596056) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 9298276037806919712880) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 107764488110136) (lf 2105473) (lf 2105473))) (node (node (lf 1946378251) (lf 1116999922857476160) (lf 1946378251) (lf 1946378251)) (node (lf 12953559201) (lf 9150404811357684154414) (lf 12953559201) (lf 12953559201)) (node (lf 16846250187) (lf 1062968266563772504) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 6789203553321033809962) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3277149) (lf 115455700992082) (lf 1204363)) (node (lf 1368227) (lf 702640712344371216) (lf 1368227) (lf 1368227)) (node (lf 1062962225558880396) (lf 9298276008120105762874) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980582645) (lf 6936777489418304241676) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624500363) (lf 107212048072720) (lf 13624500363) (lf 13624500363)) (node (lf 1974417) (lf 95663149137944) (lf 1974417) (lf 1974417)) (node (lf 1108004270019068102) (lf 113263388557390) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732084845) (lf 882786897804951572) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 918834390011133980) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 945832893937762316) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 129754989428796) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 138551887888419) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 9150512897748741242926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091597) (lf 97865662087176) (lf 139104396091597) (lf 139104396091597)) (node (lf 3326259) (lf 8707709980683172020280) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 9297996761853464100880) (lf 1515687) (lf 1515687)) (node (lf 22549495824) (lf 927847081992372288) (lf 22549495824) (lf 22549495824)) (node (lf 16577781975) (lf 846753702739410956) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 113260637044760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685041813) (lf 1080966172666970136) (lf 12685041813) (lf 12685041813)) (node (lf 16711885001) (lf 1117024662674407536) (lf 16711885001) (lf 16711885001)) (node (lf 141304224719085) (lf 103365233573926) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981044251920580612) (lf 878307492936286266) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094124061) (lf 9150449837458353291292) (lf 4094124061) (lf 4094124061)) (node (lf 7449944167) (lf 14093639762) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 129755928952906) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638229) (lf 138552156905596) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393167559) (lf 9298023804341949300790) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 828737104401334280) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 7969939296925250109496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 927853683088670736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 9298140903429819285568) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643491687329514818043960) (lf 1098955282677825548) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956875) (lf 109961632309276) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 136352864600088) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294557) (lf 981902372551442516) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 11409260586) (lf 1007711) (lf 1007711))) (node (node (lf 963870385950048390) (lf 109964049014848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135012671898730652) (lf 927827290783072284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 972885278027612228) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 134156257230956) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 138549404860500) (lf 778267) (lf 778267)) (node (lf 110514207752328) (lf 1080963973643927606) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194349) (lf 1098953083654471688) (lf 16175194349) (lf 16175194349)) (node (lf 3260747) (lf 972880880585080892) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 90119) (lf 3490135) (lf 108858631225414) (lf 90119)) (node (lf 4362346521) (lf 112159849906192) (lf 4362346521) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 1117002671233892410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727597867123) (lf 9396092940) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033271307) (lf 734172510832263184) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 864776894657298456) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 136352864600148) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 828743701471100948) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 878307492130979886) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 1117010363385823256) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 891787499385962504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 118759604551736) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 13691846819) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 864786791604420654) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 6936606350433440595976) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 7748461266753439596586) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1098997064119582808) (lf 1597587)) (node (lf 30239724199943) (lf 900815592649768976) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644899552838074382) (lf 963880284305670208) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 7305739392490930634764) (lf 2023543) (lf 2023543))) (node (node (lf 1946263563) (lf 1116982327450206224) (lf 1946263563) (lf 1946263563)) (node (lf 11289920813158002606098) (lf 109963377033240) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108003719927611542) (lf 117661435084884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329366109) (lf 7969939277134040809492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 900822190524940316) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 9932890132) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 13154091076) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569877) (lf 113263389204558) (lf 51131384569877) (lf 51131384569877)) (node (lf 125907571875973) (lf 1116988373153251374) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080994218402152652) (lf 108860778528776) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359035) (lf 882806688208945208) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 7896071233846752313360) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 9298086860234290741312) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 9002893890470824935436) (lf 2039929) (lf 2039929))) (node (node (lf 918820095354028164) (lf 131952334995480) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16443220153) (lf 927847081589604376) (lf 16443220153) (lf 16443220153)) (node (lf 67626072694811) (lf 981897974504915022) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975724) (lf 118758396592166) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537312389) (lf 112163273785402) (lf 10537312389) (lf 10537312389)) (node (lf 8389140541) (lf 109961632448540) (lf 8389140541) (lf 8389140541)) (node (lf 7449927719) (lf 852063) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 14093713490) (lf 3457297) (lf 3457297))) (node (node (lf 720662262378037388) (lf 981897979403911246) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118210990497927) (lf 963880283634581558) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943791) (lf 846751502910849032) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 9002956965054864048184) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 7315365901) (lf 1080976070419546128) (lf 7315365901) (lf 7315365901)) (node (lf 64327135158341) (lf 113263389507662) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 97866467393556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222795) (lf 112160655564828) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 117661435084824) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567303803656110108) (lf 1117012562409111636) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 115457138689183988937637950) (lf 101167015591986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 112163273834560) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 9298086840443081441308) (lf 516143) (lf 516143)) (node (lf 1621361844068098148) (lf 909835982755938374) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490077) (lf 6936804525309719674918) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614215221262) (lf 1135024764781297750) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 6789068428839538032652) (lf 7986913395) (lf 7986913395)) (node (lf 3211601) (lf 1098981670956892220) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 945866978596896842) (lf 1138821)) (node (lf 1319069) (lf 981863889643962384) (lf 1319069) (lf 1319069)) (node (lf 130305886871749) (lf 1135019268766662714) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724936103172250681428) (lf 6936723446222775697420) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 1581231) (lf 85767544340504) (lf 1581231) (lf 1581231)) (node (lf 103367511432038389123694614) (lf 1117010368754810966) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599003) (lf 7305757411287486660628) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 927837191689322542) (lf 1204243) (lf 1204243)) (node (lf 2039993) (lf 1135039055815114776) (lf 2039993) (lf 2039993)) (node (lf 1876163) (lf 74773166784520) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 134152767569976) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 13423370324) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 109962840408110) (lf 1614019) (lf 1614019)) (node (lf 8389533805) (lf 8707493781512778776584) (lf 8389533805) (lf 8389533805)) (node (lf 3440943) (lf 882803390479368242) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 900819990696345616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813011087502) (lf 1135017070146060352) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121147447) (lf 828739303424589836) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 95668450738200) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16308953267) (lf 963870381587218456) (lf 16308953267) (lf 16308953267)) (node (lf 66526426882073) (lf 138552156323924) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658419772) (lf 972858889547218964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220629) (lf 927841589735833654) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 8855274910680699322396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 81370840555540) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 111063962566726) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 13690896451) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 8043618185729653817398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 9127559176) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 7748524324844804292664) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3228021) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 9298023783451228373008) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 1116998268757901376) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 909804097522712588) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973575) (lf 138551552344088) (lf 1140973575) (lf 1140973575)) (node (lf 134153036562610) (lf 1080969471201902616) (lf 134153036562610) (lf 134153036562610)) (node (lf 138003407855819) (lf 8043744299713359953998) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054703804) (lf 134151559610406) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3691192343) (lf 107214866645050) (lf 3691192343) (lf 3691192343)) (node (lf 106115557187741) (lf 1117002669220626460) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911015) (lf 765703202493775910) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 14496366680) (lf 3293461) (lf 3293461))) (node (node (lf 846764701413179532) (lf 1135020368882270286) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8486430125394151096454) (lf 1135017069474971702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855513644349823500462) (lf 7748515291257270468616) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 1098979471933538360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188963496369373188) (lf 3473789) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 164933992415244) (lf 1080943082922999824) (lf 164933992415244) (lf 164933992415244)) (node (lf 64327672078421) (lf 131955087179888) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641107641) (lf 108861583835156) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892968591) (lf 107212853379100) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 138552156323864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 8855419057754612645974) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 111062620389426) (lf 2105535) (lf 2105535))) (node (node (lf 48932092846089) (lf 107215269298240) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564847) (lf 1134992876326518812) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 945866978798223434) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 9002857875967457067046) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 1135026963804553306) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 9298276005921082507318) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 8707529812508821061644) (lf 7718199347) (lf 7718199347)) (node (lf 3342673) (lf 909834883042984004) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1062960569982451786) (lf 1138823)) (node (lf 1335331) (lf 6862891436130552741904) (lf 1335331) (lf 1335331)) (node (lf 129756131049668) (lf 1135009369000935482) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104933028083) (lf 6567806579146423091212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 112161125957648) (lf 11476787339) (lf 11476787339)) (node (lf 16174817455) (lf 819750793317302296) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415303) (lf 1135026966287581274) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 9002857866071852417044) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422773267) (lf 107214061338670) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665770) (lf 783712102706954268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892547) (lf 747674510333100044) (lf 1892547) (lf 1892547)) (node (lf 2105593) (lf 115461338054716) (lf 2105593) (lf 2105593))) (node (node (lf 12550627467) (lf 131954818023459) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 927853685101936686) (lf 1613893) (lf 1613893)) (node (lf 132507057873101) (lf 8707529810309797806088) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162419) (lf 7453331383668640809016) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 9150404794865009737744) (lf 12282290311) (lf 12282290311)) (node (lf 7583948817) (lf 981896881838440512) (lf 7583948817) (lf 7583948817)) (node (lf 16712130775) (lf 7305757406889440149516) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321394720901) (lf 107215269134360) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 1135007169977434136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486494232) (lf 1135024767532761174) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 114852675792886373586534460) (lf 1098959680724336660) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190509573) (lf 1116999922186387510) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548349) (lf 918839887569354780) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 12819333180) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 129755660517446) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 131955086876784) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 864791189650931766) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960495) (lf 6936723444023752441864) (lf 7449960495) (lf 7449960495)) (node (lf 3440961) (lf 909828285973217336) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 837765199679471754) (lf 981894679593959440) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 9150548936441364922432) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 8707836057283482812428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301723147) (lf 864780749122306076) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 13422460952) (lf 1499191) (lf 1499191)) (node (lf 137453652033690) (lf 8855419053356566134862) (lf 137453652033690) (lf 137453652033690)) (node (lf 1056879) (lf 107763548586026) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 1116994973108994106) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 963882480913006620) (lf 12953559197) (lf 12953559197)) (node (lf 1108016365720617126) (lf 972870984376451114) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424537) (lf 15838576732) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 131948912214051) (lf 778273) (lf 778273)) (node (lf 110514274869385) (lf 1135019268498227254) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194665) (lf 945830694713180168) (lf 7584194665) (lf 7584194665)) (node (lf 3342663) (lf 7453376421863937851452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594852390) (lf 9150548910053085855760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610133) (lf 963883583377424462) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445854497302812229816) (lf 9932865556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1140973581) (lf 1080953531236483100) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 1080977167783411736) (lf 1515577) (lf 1515577)) (node (lf 17181638816) (lf 9298239994716249522262) (lf 17181638816) (lf 17181638816)) (node (lf 2023663) (lf 11946229810) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107210760) (lf 981891934036115520) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788228421268288241696) (lf 9298239962830412316700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 115455097012306) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 8707755006783841157158) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 1135039060579942512) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 864793388674187322) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662515) (lf 101164465455116) (lf 16443662515) (lf 16443662515)) (node (lf 3277139) (lf 9002956971651933814852) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 1062957271447568452) (lf 155653)) (node (lf 2214830097) (lf 837748699420622864) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 927851486883987514) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 115458116829196) (lf 16309182643) (lf 16309182643))) (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 9298275985030361579536) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 117661166649428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389615731) (lf 6936741465019331723284) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956877) (lf 837765199141748782) (lf 9731956877) (lf 9731956877)) (node (lf 12953526455) (lf 138546787287064) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 630578720997998600) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 108863999754296) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 17248559293) (lf 837765193840148526) (lf 17248559293) (lf 17248559293)) (node (lf 16846250155) (lf 6980100188) (lf 16846250155) (lf 16846250155)) (node (lf 3375405) (lf 6936777505910978658346) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3293533) (lf 1098993765584699474) (lf 1335435)) (node (lf 1400995) (lf 8043483056850111528976) (lf 1400995) (lf 1400995)) (node (lf 129756131000460) (lf 112163609378880) (lf 129756131000460) (lf 129756131000460)) (node (lf 16712114405) (lf 8707664920497642422284) (lf 16712114405) (lf 16712114405))) (node (node (lf 7453250302387237781643) (lf 963859940119330832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 1116988373152940056) (lf 131954281660560) (lf 131954281660560)) (node (lf 972895731106496662) (lf 981897982155374670) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727732019261) (lf 9002893894868871446548) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393267) (lf 819740899725983772) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 972854491702034444) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 134153036005436) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069845) (lf 138551888207996) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940565910645915652) (lf 963865983540953134) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127590605) (lf 101164197019656) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359031) (lf 9002857885863061717048) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 900825488254566416) (lf 1368201) (lf 1368201)) (node (lf 1728595) (lf 7896134310629814681664) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8707709956493916209164) (lf 16577781943) (lf 16577781943))) (node (node (lf 7526974222789667537028) (lf 13086916632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443220147) (lf 1135009369000722456) (lf 16443220147) (lf 16443220147)) (node (lf 136354006221000) (lf 1135039061183922288) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224719037) (lf 107763280150566) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10182981046450943836164) (lf 109963646361658) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389107771) (lf 9298023790048298139676) (lf 8389107771) (lf 8389107771)) (node (lf 7986815079) (lf 14496292952) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 134153975529546) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 113260637093966) (lf 103914654638221) (lf 103914654638221)) (node (lf 127007486189767) (lf 112163609296950) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194319) (lf 9002839845076273135624) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 945857082992246840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (node (lf 4093992973) (lf 112159850397712) (lf 4093992973) (lf 4093992973)) (node (lf 51132995625029) (lf 9150666030031676768320) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445145505848) (lf 9003074034455920082956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956871) (lf 109964250284060) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 138551887888408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1080981565829988436) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 11409358890) (lf 974959) (lf 974959))) (node (node (lf 13745439023113) (lf 109964048228416) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 7896134290838605381660) (lf 532543) (lf 532543)) (node (lf 1621357445551800420) (lf 107758515617860) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391773) (lf 6567806593440074252326) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 138551552344148) (lf 188431) (lf 188431)) (node (lf 972888033719779464) (lf 1116992771199762486) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17248952557) (lf 1098953083654569992) (lf 17248952557) (lf 17248952557)) (node (lf 3342667) (lf 9002983988851651575868) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3539287) (lf 1098987168514932806) (lf 155655)) (node (lf 4362346513) (lf 927820693310210064) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 1135017069743407162) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727329415253) (lf 129751768203276) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2885804043) (lf 783715955024183312) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 109961631989784) (lf 131403384971431) (lf 131403384971431)) (node (lf 103366625961301253300994070) (lf 138551887888468) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255135803) (lf 828743702276407316) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 109964250431534) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1080983764853276696) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 909801897895477256) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 12348784696) (lf 8658034753) (lf 8658034753))) (node (node (lf 85232590957988797898440714) (lf 13691846851) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 581699) (lf 9150449847353957941294) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 7231754255613330292744) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506477) (lf 8707691958588081111082) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 134148204068956) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 918829991159250960) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 981894682815184960) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147507) (lf 7453313345080875483148) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140957189) (lf 1134996725959720976) (lf 1140957189) (lf 1140957189)) (node (lf 11289920815357025861650) (lf 112162400288792) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 119860458373204) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 945837291782946836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 878307492667850806) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 918836589034422300) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 909808494965243924) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 13154189380) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569869) (lf 113263389466702) (lf 51131384569869) (lf 51131384569869)) (node (lf 125907840311429) (lf 1135002771931168814) (lf 125907840311429) (lf 125907840311429)) (node (lf 1135039063399416012) (lf 111059801817096) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3391803) (lf 882806689014251576) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1006706695) (lf 1006706695)) (node (lf 3959808043) (lf 8043645186436697161744) (lf 3959808043) (lf 3959808043)) (node (lf 133605361377491) (lf 963875879145603136) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 891789698207891468) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 918820095555379332) (lf 131948912074776) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443187349) (lf 105558753935384) (lf 16443187349) (lf 16443187349)) (node (lf 67626072629275) (lf 1080977167783460942) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131196) (lf 11140825126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85771907383428) (lf 927843788759089210) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311901) (lf 963880281889751068) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 15838576703) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 129756465823826) (lf 3490065) (lf 3490065))) (node (node (lf 846764701413228692) (lf 981897981551394894) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 127008023109831) (lf 981894682144096310) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 846751503716155400) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 972878681561825336) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (node (lf 164930771042316) (lf 1117004867438575632) (lf 164930771042316) (lf 164930771042316)) (node (lf 46734814781461) (lf 13691846740) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 101165002326036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706443) (lf 112163273539612) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 119860458373144) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287667228) (lf 1117024657037197396) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2105595) (lf 103366038880306) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 927847087293972544) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 963856087936303132) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 972886377539240006) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 7305739406784581795878) (lf 3522845) (lf 3522845))) (node (node (lf 1319067) (lf 1135024766928781398) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 9298122883533751631926) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255348851) (lf 7231790286609372577804) (lf 8255348851) (lf 8255348851)) (node (lf 3244369) (lf 891820484533469252) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 9002956974950468698186) (lf 1204357)) (node (lf 12953329809) (lf 1080943082922508304) (lf 12953329809) (lf 12953329809)) (node (lf 112713566560397) (lf 9298086856935755857978) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724918087124272316500) (lf 7231871351402665394188) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403029131) (lf 878307490117713936) (lf 10403029131) (lf 10403029131)) (node (lf 1433745) (lf 1080949679992307736) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 1135024767264325718) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 7453331363877431509012) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 95663149137955) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 1135043453861691416) (lf 16711688377) (lf 16711688377)) (node (lf 1876131) (lf 1062924286098661384) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 107764756545596) (lf 2105597) (lf 2105597))) (node (node (lf 14698127515) (lf 117661167542358) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1080973873409556526) (lf 1630403) (lf 1630403)) (node (lf 8389501029) (lf 81372987424776) (lf 8389501029) (lf 8389501029)) (node (lf 3457327) (lf 8707809056576439468082) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 918834389205827600) (lf 12282355879) (lf 12282355879)) (node (lf 130855776895118) (lf 927853686309896256) (lf 130855776895118) (lf 130855776895118)) (node (lf 7986667575) (lf 828739304229896204) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720907) (lf 107214597963800) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550824083) (lf 981884780365135896) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 981902380201885782) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658288700) (lf 9002983966861419020308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496403) (lf 100066497560630) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029082) (lf 9150422815860589019164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1062930883168428052) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 115462009143366) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 13691805780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 900825490804703286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211023) (lf 9127657480) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 891813887463702584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 112163608985616) (lf 129205167055019) (lf 129205167055019)) (node (lf 981902380672499858) (lf 1135012667535818816) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 7969939272735994298380) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 783715955829489692) (lf 3154255887) (lf 3154255887)) (node (lf 134152768077972) (lf 1135012667535654936) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003407790235) (lf 8855401038958056620110) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609204256956) (lf 97867943788586) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 5838675991) (lf 981886984287633466) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 1135017067730141212) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 1062940778773078054) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 129756868477016) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 117660831105108) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 112162400534582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 9002893888271801679880) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 1062950674377801784) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188963496839159814) (lf 3506557) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1433647) (lf 1116971880478834704) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 136353133691000) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956054201) (lf 111060607123476) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 113255335444504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248755873) (lf 9150566962934502342742) (lf 17248755873) (lf 17248755873)) (node (lf 2056439) (lf 115460666966066) (lf 2056439) (lf 2056439))) (node (node (lf 84628054144109948558278664) (lf 963875884313002048) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581121) (lf 8043744272225569259548) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 972888576562495562) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 7305793449980110340134) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 900825491073138746) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 9002920942854914785348) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1098989367538286666) (lf 1204359)) (node (lf 319523) (lf 7084252365015470014480) (lf 319523) (lf 319523)) (node (lf 112713499443340) (lf 8043744288718243676218) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712114419) (lf 6789167508031340363788) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 112163273441296) (lf 13624270987) (lf 13624270987)) (node (lf 16174669969) (lf 864786790262095896) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 1117024662405972080) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 7748515297854340235284) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 963865988708352046) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 9297942725255005323292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 765688908842614796) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 118759872987196) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 131954818441328) (lf 14698111115) (lf 14698111115)) (node (lf 1459221260487139394) (lf 112161863663662) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104127639757) (lf 9002677715489687502856) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195187) (lf 7969840217733447778360) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 7084387473004291375120) (lf 15503646887) (lf 15503646887)) (node (lf 22549495886) (lf 1080976073640771648) (lf 22549495886) (lf 22549495886)) (node (lf 16712130743) (lf 7453331359479384997900) (lf 16712130743) (lf 16712130743))) (node (node (lf 112709673787525) (lf 13423370264) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685090995) (lf 864793387331960856) (lf 12685090995) (lf 12685090995)) (node (lf 14564384969) (lf 1080983771027472474) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245805) (lf 93469628776486) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182728842672787832836) (lf 1135007172595253302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575931) (lf 7600923335263932383260) (lf 4362575931) (lf 4362575931)) (node (lf 16443547845) (lf 13154115652) (lf 16443547845) (lf 16443547845)) (node (lf 3260681) (lf 134153707094086) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186389) (lf 136353133035555) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504854511682) (lf 8043645207327418089526) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 747672311108517896) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 909828286778523704) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422562) (lf 1080973871396290576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076883) (lf 9298122889031309770816) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943320) (lf 9002983962463372509196) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154239495) (lf 878307490923020316) (lf 3154239495) (lf 3154239495)) (node (lf 31339772796967) (lf 117661166649368) (lf 31339772796967) (lf 31339772796967)) (node (lf 137453651968154) (lf 9150566958536455831630) (lf 137453651968154) (lf 137453651968154)) (node (lf 1056863) (lf 108863060230186) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 1080976071224852508) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642343) (lf 93464864456746) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 16375513180) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 131952334995540) (lf 221207) (lf 221207)) (node (lf 119310502125705) (lf 927841584434233398) (lf 119310502125705) (lf 119310502125705)) (node (lf 8657969261) (lf 8707809033486695284744) (lf 8657969261) (lf 8657969261)) (node (lf 3162443) (lf 9002902924058358759484) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490004103) (lf 3408255) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 9298122862643030704144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 981897981886939214) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521802424) (lf 9932963860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140973577) (lf 1116982328255512604) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558553) (lf 1117005965339246616) (lf 35737953558553) (lf 35737953558553)) (node (lf 2097312) (lf 9298276023513268551766) (lf 2097312) (lf 2097312)) (node (lf 2023615) (lf 129754318340146) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107194376) (lf 1080969474624847936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806492703664705601568) (lf 9298275991627431346204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 1062964968028889170) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 9002902911963730853926) (lf 3211559) (lf 3211559))) (node (node (lf 1564815) (lf 1135043456478969976) (lf 1564815) (lf 1564815)) (node (lf 120410282221707) (lf 8043645209526441345082) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880275) (lf 103363488743436) (lf 16577880275) (lf 16577880275)) (node (lf 3391829) (lf 972885277826285636) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 1098986069003403332) (lf 286725)) (node (lf 4362346525) (lf 864770297587499024) (lf 4362346525) (lf 4362346525)) (node (lf 129207314768011) (lf 109963645714490) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224480056519836713138) (lf 118756651761676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 89619861889040) (lf 1138699) (lf 1138699)) (node (lf 11745419407) (lf 819740897712504856) (lf 11745419407) (lf 11745419407)) (node (lf 102762089264516544363790356) (lf 119860189937748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389615723) (lf 6936804515414115024916) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956873) (lf 878304193596047406) (lf 9731956873) (lf 9731956873)) (node (lf 1515703) (lf 981902372551442456) (lf 1515703) (lf 1515703)) (node (lf 942183) (lf 666607518017028104) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 111063023042616) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 1135014321366990912) (lf 6107144219) (lf 6107144219)) (node (lf 12953526433) (lf 900825490267832366) (lf 12953526433) (lf 12953526433)) (node (lf 15772246187) (lf 129749620613212) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 6936804527508742930474) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3342685) (lf 1098993765584797778) (lf 1597579)) (node (lf 1466531) (lf 9150287701274697891856) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 927851487286640704) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 6936804511016068513804) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 981874338628845584) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1135002771930857496) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 1117005970976735310) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 70926889558125) (lf 7748524305053594992660) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 1135014320159031342) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 9150404801462079504412) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 76972190040076) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 138551887888451) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 981880382318870574) (lf 125907840344261) (lf 125907840344261)) (node (lf 9298240007368016167116) (lf 103363220307976) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424567) (lf 7748515317645549535288) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 1515657) (lf 918839886764048400) (lf 1515657) (lf 1515657)) (node (lf 50033618231379) (lf 8043708263219759530048) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 9002857861673805905932) (lf 16577650871) (lf 16577650871))) (node (node (lf 918813498284261508) (lf 119857706909720) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443138197) (lf 109964048203800) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 1135043459230433400) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 108862791794726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182981046451145187332) (lf 109964250529850) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723570860061) (lf 112163609083932) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 778332) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 118761349382226) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 113262784577614) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986823) (lf 927851486615552054) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194287) (lf 7231970428395444469768) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 945857083797553208) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 7315365931) (lf 963882480107700240) (lf 7315365931) (lf 7315365931)) (node (lf 64327672045651) (lf 9298239982621621616704) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955257345633878072) (lf 91269397528596) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745239183) (lf 112160655302684) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 113263388508184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 1135024762163740756) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 129753781469226) (lf 974943) (lf 974943))) (node (node (lf 31337759301653) (lf 109964250579008) (lf 31337759301653) (lf 31337759301653)) (node (lf 516155) (lf 8043708243428550230044) (lf 516155) (lf 516155)) (node (lf 1621361843598311524) (lf 107759119622212) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440925) (lf 6789167522324991524902) (lf 3440925) (lf 3440925))) (node (node (lf 778263) (lf 981902379597906006) (lf 778263) (lf 778263)) (node (lf 118760746303624) (lf 1135007169977679926) (lf 118760746303624) (lf 118760746303624)) (node (lf 140753663541484) (lf 81373255860236) (lf 140753663541484) (lf 140753663541484)) (node (lf 3490127) (lf 103361073086524) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 1062958370959196230) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 79170474541072) (lf 10805813393) (lf 10805813393)) (node (lf 8634058123378647646346) (lf 112162668970042) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867093) (lf 134149814779916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885902347) (lf 819744752043212816) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971407) (lf 112160655245336) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 981902379933450326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 8707691946493453205524) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715081) (lf 112161864310830) (lf 10805715081) (lf 10805715081)) (node (lf 1581241) (lf 1135026961187029016) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 945830694914506760) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 12348883000) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 113263120769102) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 112163609231406) (lf 614467) (lf 614467)) (node (lf 8389501035) (lf 630578720796672008) (lf 8389501035) (lf 8389501035)) (node (lf 3359023) (lf 8707709972986590625834) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 783705505637187600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813078204559) (lf 1080973874617516096) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 7748461250260765179916) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946296333) (lf 1135014318145765392) (lf 1946296333) (lf 1946296333)) (node (lf 12550856883) (lf 927841584031383576) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 131955086458964) (lf 66526426882133) (lf 66526426882133)) (node (lf 68726792364093) (lf 8707809040083765051412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 109964250497078) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 7600896313666168111132) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 972858889748545556) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 129755526299716) (lf 3285391) (lf 3285391))) (node (node (lf 85835946946058649289785356) (lf 13690896419) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026932878649893058) (lf 9298140893534214635566) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1135037413930598604) (lf 115457848393736) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3440955) (lf 8707746009480191049784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 3178869) (lf 1543577607) (lf 1543577607)) (node (lf 3154468875) (lf 8855301925681393827856) (lf 3154468875) (lf 3154468875)) (node (lf 120410953375891) (lf 981890277923520576) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393785) (lf 891789699013197836) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1171471) (lf 136352529055768) (lf 1171471) (lf 1171471)) (node (lf 16443220117) (lf 963875879145439256) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357961242) (lf 1117005965339295822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 11140923430) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237015) (lf 927848738104918074) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 981894680399265820) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 15838576735) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 134154512400466) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413228684) (lf 1117005968225271886) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8486466157489772093634) (lf 1080973873946427446) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911023) (lf 8707709954294892953608) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 8707836081472738623544) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (node (lf 164933992415274) (lf 963849490866536464) (lf 164933992415274) (lf 164933992415274)) (node (lf 64327135158293) (lf 117661436018774) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283609) (lf 103364025614356) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222791) (lf 927831143905607708) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 131955086458904) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 1135039055815114836) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 107764085456946) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846101) (lf 927848738507571264) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 1080949679992766492) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 108858027245638) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 7305757421183091310630) (lf 3359007) (lf 3359007))) (node (node (lf 1319063) (lf 1080983768276009050) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 9298140897932261146678) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 7969660049559096819724) (lf 7852679251) (lf 7852679251)) (node (lf 3260753) (lf 9002902928456405270596) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 111057654480970) (lf 1335429)) (node (lf 1319057) (lf 1116971880478343184) (lf 1319057) (lf 1319057)) (node (lf 130305886871693) (lf 963872580610719802) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936101522781798484) (lf 747674510131773452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476770955) (lf 109962102702096) (lf 11476770955) (lf 11476770955)) (node (lf 1974447) (lf 1116978477548142616) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 1080983770759037018) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 7748479269057321205780) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 95668451049518) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 900815593455075356) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 666609717040283660) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 108864268189756) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 119860190535770) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1117002670428586030) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 7231790284410349322248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506479) (lf 7231970454783723536440) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 819734302656217104) (lf 11745419399) (lf 11745419399)) (node (lf 130855776862350) (lf 112163071623232) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712130803) (lf 9002839847275296391180) (lf 16712130803) (lf 16712130803))) (node (node (lf 112709673787531) (lf 102265520603160) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308986035) (lf 1080963973643681816) (lf 16308986035) (lf 16308986035)) (node (lf 1549304248486510676) (lf 1080981572004216918) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792889672121417788) (lf 81370840530964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944596496389) (lf 107214598209590) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150619963546) (lf 9297996768450533867548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 11140587558) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 13288308806) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 117661435977814) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026932878448541828) (lf 918839889314185270) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584210991) (lf 129751499767816) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 9002902921859335503928) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 129204361715851) (lf 927851484065415184) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089988771729391762) (lf 8043744292016778559552) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 945832893736435724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 5301739535) (lf 5301739535)) (node (lf 134153036513428) (lf 13691846680) (lf 134153036513428) (lf 134153036513428)) (node (lf 137453652033738) (lf 9150548944137946316878) (lf 137453652033738) (lf 137453652033738)) (node (lf 1056891) (lf 101166478721066) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 927853683893977116) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 801734198536060970) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 134154915053656) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 119857706909780) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 963882482657837110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856946281) (lf 9002902895471056437256) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 882808887232200764) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188963496839159812) (lf 3539325) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 61026049777679) (lf 1134986279256752144) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 138552156946556) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315284696) (lf 115458653700116) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187857) (lf 981874339434151964) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 963883575726948376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2097368) (lf 9298140915524447191126) (lf 2097368) (lf 2097368)) (node (lf 2056431) (lf 118759201898546) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210772) (lf 963877535526600768) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806208975238779568160) (lf 9298122869240100470812) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 111057050501194) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 882796793409601574) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1117024659922944112) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 918839889582620730) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846332147) (lf 93467883945996) (lf 16846332147) (lf 16846332147)) (node (lf 3195219) (lf 7969939303522319876164) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 972892974407680082) (lf 1335431)) (node (lf 352291) (lf 900805697044971536) (lf 352291) (lf 352291)) (node (lf 1062962225558880396) (lf 9150566947541339553850) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549875) (lf 6936741460621285212172) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476885643) (lf 927831143100301328) (lf 11476885643) (lf 11476885643)) (node (lf 1581201) (lf 109962840096792) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 1135039060915486832) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 7969876226739257507860) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 981880387217866798) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 7084369465202851627036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 891789698409218060) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 12617220156) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 131954818023491) (lf 14698373275) (lf 14698373275)) (node (lf 1459212463387459588) (lf 1117004869451841582) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104396091621) (lf 91268592222216) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277107) (lf 846777891189915704) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 900822189719633936) (lf 15503515783) (lf 15503515783)) (node (lf 22549217296) (lf 1117004870659801152) (lf 22549217296) (lf 22549217296)) (node (lf 16577880279) (lf 7748479264659274694668) (lf 16577880279) (lf 16577880279))) (node (node (lf 112710479126669) (lf 13691543576) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606357) (lf 109963645501464) (lf 12416606357) (lf 12416606357)) (node (lf 16711885015) (lf 1117012568046501978) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 97867675353126) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 83418980732527781374738436) (lf 1135014320695902262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738222026781) (lf 864776895999770652) (lf 35738222026781) (lf 35738222026781)) (node (lf 134156258156740) (lf 13288333382) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293449) (lf 13556744266) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 136353133035587) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736546106338197510) (lf 8855301946572114755638) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 6936804508817045258248) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506497) (lf 8707773031077955321912) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981793255562) (lf 1117002668415320080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369477) (lf 8855419045659984740416) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950943288) (lf 76972794019852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723143) (lf 109961632047132) (lf 5301723143) (lf 5301723143)) (node (lf 31339772796951) (lf 119860189937688) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020317460381850) (lf 9298140911126400680014) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007735) (lf 115460130095146) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472861) (lf 1117004868243882012) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642341) (lf 1062942977796333610) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522841) (lf 15838576744) (lf 3522841) (lf 3522841))) (node (node (lf 221199) (lf 131948912214083) (lf 221199) (lf 221199)) (node (lf 119310502109321) (lf 9150512902146787754038) (lf 119310502109321) (lf 119310502109321)) (node (lf 8657969257) (lf 9002956938666584981512) (lf 8657969257) (lf 8657969257)) (node (lf 3195211) (lf 9002920938456868274236) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594819598) (lf 8855419019271705673744) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 1080977173689270350) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 129752305074196) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1140957193) (lf 1134996726765027356) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023607) (lf 1135020364117164056) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181638816) (lf 9150666044325327929434) (lf 17181638816) (lf 17181638816)) (node (lf 1958079) (lf 134152364916786) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 7084369475098456277038) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 118753631895640) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 909818390368567334) (lf 3260711) (lf 3260711))) (node (node (lf 855771900466610318) (lf 702640708586242064) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 129206375243915) (lf 8855301948771138011194) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577880243) (lf 107761535320076) (lf 16577880243) (lf 16577880243)) (node (lf 3424597) (lf 9002983993249698086980) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p36755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec3d547a590f61e92423c84710a9208e4238822902b211c40a418d90b20632410c85910411fb642c87ec8fc321643f0474590b21d122dfc8690b7d204643488108fd721a43f5477990ce1de2391c8670e451fd643387f48dd722043754845910a1baa419c87d0dd520c644186ea905f21fc375482d90f21baa2dfc8450b7d142e417850a8ef320b428547779066142a3bac8310a1507ae3bb81ea8ee71dd40f5476f8ef207aa3b0c77303d51cce3b781ea831b1d840c6400f8e66003a398c731001d1cb6396800e8e571cac00747278e4e003a391c723001d443e02383b686330d9c18c431d86ce0c7218fc367063d133e27784ce891f13c4247449389e2124a246c4f1091912462788490885713cc21543ef871e0fba1f9c38f07e50fb61c783ec88970e4422550f7844a443a38bc36f21ed0ed61c983b486db0db438b50eb844a43aa86fc36f21bd439e1cc90e6a13b0e5c84e5091872e42421d2c38b0749424e1cb9092a10f0e34843506586de4192148c3730521096e112825a84bf089412f425d844a0972817c397205d0ece1c983b2875f0e4c1d74411872e1042205c397081510261cb840885e70dc417942f786e20bda17cc37105f1114e1cc845286730dbc19c433386de0cca198c36f06610906111824084c3089413050418136410222dc39908b511561cc845487ab0e541ea42f186e20bc217ac37105e90aee11382ba84c7089413143d7872a0f5a1e9c39507a50f3e1ca83ce87a30e541e8440d872e1032207c397081d11661cc845887130db41c450478b8a411a882c3952209433611290cca0e30dc4838511b808e414a3adc8610eb51dc63b881eaa23342f41d151178f52202e415880a8f4f21843d351158c2a0e8c889c7cd10ad444608b90eca21f0a0c04d825ea21b1d4c42b510b8aae19e2884c5990b3e14a2883c19d20d54416033855907ad440e11386950d1e0aea880c0ef01d600b21d1c38b07453aae755846108f611dc74e4eab9d5611bc2358e9e9d573aac2418ff688af0e6422b50ff840e0cfc87ec185036543ee2378ff88edb1f0c3b641b1836609ac0d850f983161a3422384cea1ef1a5419950dda1ba3ca473884691e550ed602083b4a1eb170c2e0852890bf218442f4c5998a231642238c5ea1e73a947ff84631ff543c675c900308da4092877c6ef0dea1b2a876c38b0076050c85e83a288af181422b50e3a1c62d0c19e8b349fc3190c1e484a89d373a6c7f0846d1fb1115e0978456a1d70e5c2c38528a1d3010c834433586de0cd2873c12508b143962ab85530e010aae11082aaa1c70d0c1a48c00a1c30e640928456a1bf1a5419a50dda1ba39dc2328e7aa1bb11fc2368f48a1171c4c84547178e2e0e2286dc39908ad43662a380530ace435e03990d5907a1cfe414873e9fdf3fbc2148ff4a1a7035413f433786de0cda868c36f0d2a0cda867c193039d43362c380a304c1432e2988566a193173c2e58528873f0e2c1cf50c78e3e13fa862ca55015e2d1a861c6f50dda19fa860c7070d691f3641487cc8ea720a43a950bf871606a41d29089217b1f3c3aac7b50ea942ee10990b98dda13f26edcddb090211a46ef4ddb9bb611bc6f150b781d210d285ac36d0e4208641c450b38e4213f2858c5b706d6035413e50af8e120dea856c38b0a6a0e82855d0950e221c02853c721214d42a60b6847b02851e6e433879aa14f086427f50a581d20442172c36905c9428e39c87c6a14300d41d0509f872a018407983d6a13b06540c8840aa13716c4016818f03fd42663db878f90f61e3a84bc1f303fa04423b2c86f0ec94256348868f0a5103362bf85d28193032400980cca1270264206478381e61e0a848c099081d423e021905b005942361b7869d2117170438041d386de1a7c38041d183a207b40e950898906045c0a250878a9e01541e0473990d21ce2340c6950e0119f634086ef0cf9421638986caa0c7418c2cb508382ee4206401887b0ead41fe35584810c2d41f601e810b018d41ee06181bb038207fa83cc32703fd210e42c88428213071408480c2a0ef07140df81fea0eb151c839c5db0ac91cbe39788550c2d41c6323816105e91f763ee88670f890e9629b803b09060e92837c46f02320512836c64702c2129a3a8c8470ea1218e3ae882b10c541ae34984daa0d3025c0615067872e161c051840ca0cb1a7419950638a0a1592830c0970502097a82dc121023e07fa3bdd05b0ef51e0e2e884348dab174421c43b187260ec2369c6d30dda1b5239ac7350f05417e3c087d990521f623e8c8670fb90ede1c983b68e4b1c943e84007800e00042a48230a0bb1f4482dc8671069414e1c99052a0b31f4c3ef47fb8e5e1fea004c0090002415e2a383be906f159c394c729106d1e7e397879e8fa71ca43e9505587260ed23bec8690ef9414e29e83b6a0a3219c3bd504f8a92159a3a5c84b0e9516c60ad815f005916b62d8850f0b5941360ae81590059412e3499049832a136a823c3f5086907a60f481df0d160c7c35b87ab10f621aa1bec36506f9411603c807f0059410e0578102a083088c145825aa07f07c40fb81cea07b11f42328fcaa077196c0b98af0a073111c4db50378de61bb40c983349f473e842ed8fa2a06b017c03181fea05f01148175033a06240cc0188de6a0673654818c033006e3622817c415076d) (ReplayFast.packedGroup 6 0x31293cd19d036549de2a383bca4eb1bcc939c1f309f949c624a926f80ba0f52936c0910aea0fca60dc33f069a306a5bfc65308f6185254ecb7f06022a72935c419076d49a62fc8628a4cf04bc30282baa4cb15ec2d343b380820eca931c045076d49861808ad4a4bf10641d94bbf98ca0c045df525d8f32211292dc36f06e6495a92cc36f06e645da92bc09704b549562a380530781494e29e83b4a4a3492c124524f8a8e432a926c49521c1492e29e924987be0ed2923c6f30dfa19e2922c5f921cd487e259921ea4870d9c345882c8f4b1e943db52418f82211291fc451095517fe30185fea47b1a2c35b523b8e3e44d291cc6ef095148de05f9235841e073a919c051006a01cc851839ea4630ee41f1522f833e1a7c26d522d81c60394016522b8e36488a914c71509f9489e4369125a24a0dfa18ec1850d160c72912c2192165488e10984faa443085c27f517d869e09348be521f82aa18c4247521d8f4e1eba90dc2a70c120b5a8a8c34722a14866826802d05620bd2847c097044a423a90bc30102a618cc17352158b261aea909c161095548463188660a41f04b409481fe8323073c867819104c12f5e0a9815517ad430634484e1218148361b7819303fd469e07885c5234d482e0c98336a413297c64e843b1901481e00e801f0042006c10780bf208a03940885205846a0a428d9c25f0b9246ca901c5d101e610da8eec15723b9480619e824d229947fe1fc841ca3fb070c82d51fb863e0df48fcc7ad0f7147de04b91f4a387470c1d051f58afa097a8f9d09904f9463e1ac918e8db7093419e82710f0a1e2c3c787bd04fa1b6c1be51f18326437a8f7d1db033e455419b47a982ae18d40f587a905c947b601e80c2a3d7014411951e98b0a09828f3c6890d6d47568ea81b2a3cb00fc04251e382b20bc28f0c16109512e8e06b80d5174507a612681e8a3a70e641cb84d8a163093485891d3063d477e0c981cca3bb18d417251db87fa067426e51d987ea475a3acc759035d475e37686f109ba07dc21a514fa29e06d28eac76b0f65474e3d68790a2a306143459151036947463ad8760a39f14c41d0477580a215243ba51cda29e1ad28e5c043018547261b387ab0e660c740a782a705e9471e0fb84dca38b1ca428547478e8e1f3a8e1c56723831ca43e351bf83a240fc0e78111007e01ec8ca515fa2be0dfa8c3c36f230d46f601f9061005946ee1e18430a37301041d851b78eb646d63dd837ea367161c21a51a58e26168c8d251378d2644da8d8c765036946be2d185e6a35b06540e751ab833e0cd28aac25f04b6161c8aa51a9854616b28d3c3c7086d469636891a38dee179a8d0c21322f1467e1be81b5233b1dac3df519b80d60f8a8ccc18f032241128cbc0bb213545ee0c2917aa32b063c0c8802ca2f70d1c8bd519382a605ea8c8c5f921c1463e0c990d0a31b1bbc37a86d0a3171c5434a86d0a31318fc38051878d320cd42ffc5ff0e0146162de827ca3071a7419b51818d261b428a1c34d228545fe37d8290a2fb06148bdc68b063d45e638f84fca2ef15f412e51758a7a41528b9c70922e30df48b7c6b722db21543dc516b849a0c7a8b4c7152281459e02283b0a2cb1c5489a516383ee41aa8b0c37b22bf1d740bd515da09a0bda8adc69f09bd456609c8176a2af18d40ab8490a2ab067c26e51538eca1dc28a8c6b7229f1db443b514d83161a3418f42b985720bc28a5c5c70bcd452629d83aea28f44941be514582aa05ea8a1c70906f9450610984fca27f065426e513d8ab20f5289dc1f7022113460c384e50d12134289cc7b510e944de1fa84dca26b085c27e513387ea1e0a869c8490f1e1eac869827c83d31a2c35b81e910d61e3c13e5131833e1a7c26e512f827206ca896c3c3086e1bec254512b840e44a6387837ca24f16cc13e51258e9a1efa891c37d224309cc88fc78b0f7944760c381b4a22b026406550f98dae0df2426c7c1109943ce39187c48eb31d943ac475d8eba1efa869c1df063d42fe0c38689088e133a857c5bd04fd42a63fd87caa1431a24267508b90aa1ada844c0bf039541fe1eb83e2a0f7026c0518434a0c3015c02c81fe8eeb1cc43ba505783d620c2821c537222922162e285e691070f0c25448819b2a11bc6dc487f8d6a14cc35b487d808641ea43dceab21e521e601990a890df14cc83f486d840a410a434c4ef21f1219e348908a90c30dac869485986ca42ba425c38b214120ae01d90be90530e3482b4109807a042240dc03b21111f0e112906086ff0d941bf427d86d609f21dec38d07790f061c683c085cf0da41734233843a08ca118c21d046108be10e822e84ff0dac13f427986d609e21f8c38f07e10c6e1b3831a84f70dac13d42ad84420ab21bdc36506f50de61b2837886ef0d941bb43a187160e821cec38b07390efe1c683be88930e4422444d189de13423b7c7c30edd1f063e187c08f331f0c3cc475f8f861d7a0f5c82b03d51dae415876a8fcf20ac3f347b59056206a3a6c82b0e991d76415875c801f1ed400747478f6a1d1a3a0c7b50e811e8e3da87a28e6320a43984825905220923f8c8290fe11e5642587948f17212c3c547ff90c21ffa403c861100d2156437886c903321bc40c47fd90de1ff23d6c86f0f591e1e4378786905b21ec416473390f61cca40bc87b102d200e43d88028f57)) (q (ReplayFast.packedGroup 6 0x4a261b59288a17f138c85f53cb82ba4f2a91fc349225546b631f923e863b0d1c18e5143840e450a859c2132359085610a90b2a7c34f849f1895d067e23fa9f1c341069a23629f0c941130a0d1c46d53df9da6399c2418ec4a7bb14c44255115808a105488a53db8a6e0e8a9ecc5270a4a16c401683cb095146fe10791bea7af0fe40768432a3c3191c8f042e58c660b929eac21309f14f4e03283d0a7a307d40f781caa79f15fc20853cd80c207fa9e5c23b05ed4f2607085bd08554f1e1bb909910c14f1610780e503fd4f0e23e84831d6d4f062a48230a77f03a40ff53bd841605da9ddc223072a156484a53b9840e083410589fea76f111c2718eaca76b172429451d987ea476427e81ed03e2137437b8434a76717ec31453b1812e09829d7c6f10dee1b2a9d6c21107114eae2f882aaa75314f493152f182324bc29d3c1a9011602ca9d2c1c721d14e8e3a08070a7430c8417a539f8a7215f49cc539da4224b4e401885aa097132482592d2a53b00cc94e539b81fe02ca9ccc6c90b514e5e2378614a72b00ec1d187c50f36045c155921721d94e4e3e493919086165a9c7d0510e6d4e3604b825ea71715f43e153898e821f6a92fc53b008a497a9c3c04520a94e161ec9054a52b087c2969294a70704742f987a2a7030a8c2d4537f8046004c0a6537da382432a9bdc5ef0c294de6152824305214dde214936c8ac7158c3e350738a5a41ca9bac5490ac94dbe2be8260a60b4dbc0594837906e2142396c38f260a047439653738afa16a2982c4c926094dc642f882ea6df1d14038536d80aa153c1df510d8bde4434837526b808a14ec935472d8ff61cb29b5c72b26d31f8498d472f8e5e1f2a959c50d25654d9e29d910ea6cb0e041b15315a62a1f3a9b1c0a30b0e104206fc01b0185036e06d80df0e454d868b686b2a21b443430b535f85ea0bdc159935d847a14a29adc0e12309204640887c6a3e703842de91f28e8b1d1439d53598e1e0de29abd16d0d694d56092845aa6a7049422a53138be2045c1d187c50f9e1f2c3cd875526254d463e38729269f1f3c3a087c50e4a4a629a6c57b08114d2e02e83d0a6931a7c0cf8336a68f0d341a38abca2e31c243449170a27b019c89e534586ae437a9a1c7190cfd1a063898680a6830e7499fd1c10ac94cf690790daa27707b489d533b8e3644d299bc05504614b4e04592d2a0971424225479f808236e4825879f008217bc2379337082604646d68db30352132422587f9104213aa99bd04b008236dc2f78041005e4cdc42b875320de4ce60d48db2a66f01044378db2a66b48bc208479f8f3e412a991c6fb0bcd412e02080471b291e7e991904b0f3d4cc63aa906ea65f194c25b504b808211bc3bf8013088a36cc0d49331265e4cd4207904b16b14cd66d984451b5a132465693338d26135a997cdb3088a4cba998cdb3088a16bc997c5790af636b426b84c919594cb62be85aea65715f42d55329850247d2993c57b08194c8e3cf846f008236dc6da85db0082004c6578db726461c7c2f353238b8e1704134825f1b4122062c3840e8f3f01046dc477f808a0104023853d0a760eb41d58c6d1102004c3cf877f08de383a3bfc0130f3e11bc7b081190a1e3d8c134826b1dd23c94130825f062e0c8413a82811dfe3b4c2f9854900a21dfc118479f9cfa36546f38e7f1d02143c2f7826904d64c8c7348e6f1cce098412f854900a20c5c19082751cd608c408e877f8efe1e7c15653258e2a1b32991c2691cd24c86140825ea63f15240288230a637022c98d531d8a8e014c1df531b8ae20fc2962c54725894c662a491eaa62f151c2b3477d8efa1c9a98ac7550285484e3239212a627211c156881b068e185a988c70d261f0dec986d2ff0cc14c2e8a193098e661eda983c3dd0109467e103919ea60b04742f9844aa6074a2441853018af616ba97fc7c110c91e8e15687778f461dda97ec70d25f7198443287c106fd4be6386837ea5ef04940a652f58a1e4bce28f8628a5e3132422552ef8e6a1f3a976c50705554bae1a38bfaa5d31c8c3a752e78f8a4b968288230a5c7005401180c6a5c300f404292df8036031a062c0150046031296ec0150046032a96dc30106062eea54dc2ff06062a6a950c51125414b6632a8614a5af08a496ac06b04914a0620b9280a5a713241f952c580a64b12968c54700a6176c967c071259b43542b252cb8a8e014c2148725077d4b263b7880d243d4b1e32d8566a58b10a41df52c38fc220e2960c5470ac9416682c83f0a533014c2a39298a57f17e486d52bd976a0c0461852bb8a3e098a95cc0350746428c03852b78916436a95ac0350f9e1f1c3a0872900e60c0486552b38a2e16ba958c36f06e20dcc941c25d2506096a957c7a70ec1158e3948562a55b14e4314851f0b4d4aae28685170b554aa609182baa54f055490892a590c605da951c3e309894a8628f85aea223120c888529f80a601ca94ec05302d601ca94dc7cd10954a6641480710876159294bc5870146098a8e2d1c50acd4a562b98778a52715d41f8529195e24a369468bd8a51f436c00a83b6a51b0bf41808c3e96ff045c5bf910d10f14a2e39487f696ff14bc5bf528989e603840f5528794060bfc5034b7f8be22dfa942c55900ce0902941c51700360902940c57b212149fe29d83b6a4fb0f6c1da527b8036) (q (ReplayFast.packedGroup 6 0x133e344818709ca133a54bcb2705fa2a5a5f9c20b040e2a5a49dc2bb05ad233e49d88ce966b2fcc1a0834d16692fce5be833f18452c5658a82fd17e5286e50d8a528cc74bfc331512f80aa08ca51ec4e7225d286e50d8a1d068e28f2aaacfe10a5153aea758c4094370d041a68a1aaaa74bfc90855518416080c50e554f8d122ff2aa6c3d3095554eea9d802caa9704bc22c5507905a1a8c32e544b855e541c19a5287a89613fa51dc03d010928c651d928706060c045184a3b94a2285c17e8a3aaa93294450b8a27150a534c53a554783da13f2aa2c70d0e16293aaa1c76b02f955063188a38aa7f0f1c034527b802249eaa9ec1ef05ed546610183692a312a1e54582ff150d22d6a7082ff116924ee4c182fd127554ee37f945b824e516aa1dc19b287554e6387837aaa6f1c341bd5535867e3052a99c341165554c62a883d6aa5f03a4219552d81ca01a2a39cab705fe2b4a5dfd473177d54ae6178c9d06062b825f5c6310c662faaa94d3cb2431549e25a84b31909549656d8add095e2b8aa91c551079d548600f801b002208ec8268068aa3f319c5a0834717fd500e0aa9288979705540a98bca8db3128c36c49358e1a0dec3dd885f2806198c49a860f1279307e0c38185183d547629a9400a993146ca64551b8afe1032a8cc1850f51545e04a809303fd545602280c2aa27004400980f4aa2301841e9550f8b02097aa86c09f03fd542e0dd80caaa130abc9a2950783ea0bd2a82c0110036032aa81c0432a03032c011814ca9d30c04a7454ff844a089c4bc942d128153f638694fb860653baa7cc30329f1535ea6b8756a9f312d4a6954f78b464ebaa7ac399245e27d2a79c58104b953c640587bea9df0d2409c84e3288953b639a931ea54b4a9433254eb89ca30eaa74c705040612d409c94e78c1e5342a72c3df0835538e22684daa9c322ec180892ca9bf007c1e954dd840e0d3442c94dba5fe52a2a6cc17f0671535e0c38732a88b080ca22837aa9ab07bc27e54d38272082c1a684e710b251163dd87bf0eb61daca2254d182a618cca4254cf83de129a8d5c2b7235553360c28732a7cf0ccc9f38334a997066c12f51d182aa4742a62d4c505f1532629085d2a70708849c154c789864882a62c1f50671530e222921ea98304e4a4254bf8aee16a2a5ec19306aa0abc19a54bb8446089c17954b98b024e32a22d44502ed52de25a921f0ffb12243fe8804a96b21ac35a54b389e242fc34494b1903220caa57c4e7063a0d1c0c291d4a95b15dc2d553b58b9a4ed2a55c2b7066952a6382860f0cc1529e82d814c90c7218c9de54a3860e08d4a5147398066142c39c8070a94b010c0a654a385660bca251c399072a128aa50c22707321814294549f85660bd2333c63502ae1bdc37d88070f4e199aa4ec68d0316133a36cc5b10951199e24791dd088a0a9c30346638cce1b64331549b80220902a4cc19508b1525e1a0868b292b183c35a549381ea07faa48c09b04bd523e86d84dea2c305548b0548d8f5a1dc218dc68b063548c60359230a91704e40be540f8626503aa44c30728fd521e3d5917ca90b4a94330548386420972a40c4bd218d51fe1579070a8fb058417c547b843248a2a3cc157091d4e260299255271201c2a0ad415266d51de223848ea8eb327425a8c88a8e70c0c17e8bf0a8e342040bd546f860e0b62a36c4bd23c151ae157934485cb054c172546980e21c9e39c8726a8cf137426b819921b5519631884908eb3080c3ac8176a8c744141f142e78f4e0b9aa04c05328124b02a30c2d5056a0d8aa2fd05b02c5517631983010cc947468e88176a8b704ac0ff545981d2025404c93bf283e10caa2bc19f032e1162a2ac17b10c61982a29c83520a24cdaa28c16105ed513e25f867ea89b007404253378a9e4cdaa25c1ef095151260f784fea88f081c1a6885883af20643dc41b9830e453c8f341b786420b520bec1b703aa06e20bcc17d03ae05e2a22c1dd0365510e43586b2a8832b5c612830318e950fe1908362a87b30bc5e782fd15c150ee0cb9044a8731c348b0543786aa032a8b0c20b22c1505e04a9416a86b01040425433995e164c65954318b263102a17c59318ed49063199240a85b067c19c50a3a14601daa15d2ff06f550a6768942780a25002a12c549263e508e3bd85648f4b1c3410587a4a8434bfc332541f80ca12741ea4c5f98a2317c2708c66a83b1cdc0384ebb9d464f0c75d541b8c66054c82b40df8022037aa0cd2951069505e0df80c2a82b1e043ec9086a82712cc8a25411812a06fc06553f780264fda327c64f10591e9690b87a506f5503e37886fb0c4a19e2a06c0331b51502e1938260a813435403854078046030aa02c23505ed500e3198664a80300d403893ffa146212a9fec7cd27b94fee14685d2a7f3025c06352e9a5d205129fbc01b01094fd619b920b0336032a9f9c051263e4e3e9c78070a7e301741e940078a92159441a883d20a21f3400383a0a7df17c408b82aca7db4cfc1d052efa5de0e829f5c11727554fa642d8660a7cf027c12f538387224e0a396c2210e594436237910ca38714c48e15227841a489a953c4b3254d1ea627887a8a7b318fc9ec52d98a5e4b629e3c20d278d48563839214a3df1a7c8f753e5821647b29ccc53927314bc623492f08d030dbc34053e380720e8a83ac52d20e9) (ReplayFast.packedGroup 6 0x14ac28884f32cda125442587c70fd610fc07b8d19082e4b8c86d567189e232aab37c52b2cd213cc27880a7007242a41d087c70fd610fc07f8d451a8659b424a8d77083a11f4655566d892a144428684f108a6436c00e83d707aa0fd41ee8cab08fa344a3fdc4490ff61f2c1ce566b8faa1c943f087c507de000c1d0566989e211dc329839d096f204425b566788d65982b32c4bd214d598e01f92f6ac9f13cc277964eacc3348c68b8d1f249a3492b2fc4f309de13c46438ccb19c60f0c25e83e0acb313bcb2c50a988d60e8c854844989de13c42f78448acbb0264016565b812e00b2b2cc6ab09d1595e15180c6acab024c04c8434aca701c43a087f2a4ef13cc2789276aca31254642564f81160fbab26c5db0879592e20c80c8ac930494016555587260e9caaa56478e3e13dab22c71f1109590e023853b08260edab20c65b0ad50fce2b883f2a56b00c403851eb8a9201443e292b520a247aa83dc5c520f647d294bd4f3252e10d2b1fc3710c7a1c02440c0a3110158ce0339632ac7b18ec33c563b8de210dab1cc71f0b8a13f40f88436ac6f005c01280c6ac6b40d412056338ab20f4a8f4c32923d147560c291d522f558c630085fd0e0158be31f87010c0212aa794c4671e5158b623e962b88d63d22b14c47d090639ea82ed05d2581589e10182051415589622196238fda1f22b10c5f70bea1c02aa9c20d0e1a554c1bf561f840a0d3c05781b4ac3b1a5419c46b18d121384358561b841a58661a5837cac2f05240a59100ac2b0cd4098869f0d32114a857c0e1215d420609c84b102ee420424756138c7218dc29456118b6e2182b07c57d27613f4638e83112c053f0e38c91090c6e186c33c4fa99f863f442358fa8ac1b18c4259866491070f0c441960b83f610dab04c1550c621c341bf87bb0eb6201c42f93bd243e11bc330546582aa12cca325607897a0f0c1f35605854a578607985d12bc1580e1ad93ac8ebb1d74ab556018e221b2aaffc3c32405132e2de836b09de1eec3df87b7100e4a2441684cb091d57f610781caabf700a486d40778c7612a203ac077000201d2afcc355241557de38d95f5898613daaf9c14b01820742af8c57b082157be1e795232bdb155438055eba0aa1092af4c5b50b6e2e42af3c421083a579629d9054abc7088c14855e18f06577e8668290a2ff45fc17c406180c20f42aeed2250549576e106837cabb313842239024a4bb13cc1b585bd24ba09faaebc6ef228157561068662a28f08348a38102a5e714e497985a8aba70e5c1c985210a2616a420d54df8a3a537aae8c2910549573e88082a4ab9b1a2c0a355cb8a1a145c2d455c984ce3c82ae3c4e10c1e43c2a10d42106fd5716102834f015e06e2ae1c047076147ee2bc85a883b30c3c85a4147867a093438785b7028e09f40ec81df23f5051e3c8878f0f5a1edc18f81d52251050638d84fe800b051c0028140ab832cf45fc8347189556fe1a08b7aa7f716049fd557b8d2a55eaaa8c2092aa1531e34984dca93f1904a4f54a38c82528a172c30105c946ae34f91aaa8a31c6ca6351f18c8e51428d6c15b23590d661ac91f08f4708843d155bd85a21b2416a55899e22176cac455bbab6a3c8aadbcdff04d23b6aadad5b72b695626ac495b984d23b92adbc26b04ce37daadad5a71bf956ce43d8eab08f2117c75855b1a19a1072acdc17b0eba0ddaaccd59b2b320994702846b1c1d56be61b834916b156b66fa82651d795696ad28f54ab5356a478855ab855e1c5a9fdc55327f556a676b82691bf5511609c9444a71f00c49c755a784d209ac76c55a3ab463622ad2cee104d2381aad1c2691b4156860a682d4ab3f039c088482b905636ca949c0912525118e23184752049567623d847308c23ab2acdcedb04ca37faacccee91db611ac76f5107a20e4c9a415cdb91b5236246ca882b1b45565e1328da0ab2b14eca565593811206a405955919e9239ec2378f5cab1f14dc7b04dd5823211b48764dd385b2559c16942e985b20ba416b4d9d8a6a14c47af4d999b32120c2368fca9b333ec42378fa69b2f374c6cb8d9908d636726e9cdd3090611b46ef4dd39baa11bc6e9558d8c4e187c87a557d867e55f2ac5cc6d18e231d45a38c2515ae1c34a774aaf85fe2abaac4c5db1c150a36146950ea46711e491955879cf205ac785472d81221cb2066c42d0199428e4258035214554ee113953a9ef7014c0288f7aa08700ec2419042aa971814aa5479f8f3e3772ac2c4291e81560e6368ad7096a31d2ac0c6270a7d55feabf8b3906862fd2abfc349067a2caaabec185233d2ee61808bb8aaf70d5c19b4a97987e30dc59d8ac9187a2edc385813904060c04a684a87950e2a5aabcc7b10f2a4d6aabbc5db1e41198e386866306fd55d61a18bf6aae7483c22a557186920cf45994a8786062a1a55bc2ff06062adaab7c017004a032aa92c24d26b5324e10b8110919f5494a938c8b0962324a45ac8b5119d55b6756846b1d4155ae387837ea9c30bfc1818aac916b22d418194e09767061c0c28bb2aad3082c0ba556782460532ab2c24d04f5558e1118248aac3085c852555f8e1e1782aaec6230cf1556e311867a8c0f4bdc3035559816e02f4826535f860e52ec9af535d860e52ec0b09451293e4d72a65c7172996437aaabc1ef03f60442611c6f122692c9e10582071519)))) (q (q (ReplayFast.packedGroup 6 0x11262978d390fd61f1cb1640039aa21f5c0018d69089211f46c344498a5e35a4b348d83073a1f1439287f524ee11246b88d7d092a350c1f6c4ef09e2338a001c0030fae1f6c3fb8d3d082e35042798d510a5e1f8c1ce87c70fd610f42ea87cb10461f143e884b709de0fb4b26856d19a616a46ae86a109d11f8e297847d090611ac6bb8d311af61f8c93b8d6f249a146428f927119a6344c6ae884b0fba59323f1c4f309de59aa3edc7d7000610743fb87d70006354429784b709e613bc2bd87f91a0e0e743e287cb0f8e1c9441187eb24ee10f42ea87e30fb635ba3f1cd510a5e0e743e287f508921f1c3f58d0b0fc6204c6bd4d0b89e63544297839d0f8e1fac21e85d50f96208c2bd84b709de1f6e3ed84e89a0f1f5c69e481387ba13bc278849526960fd467147f99a7a14bc279847d0906349c698803907421f143e387250fd649dc3f1843f1ade00fc02e80f7260d1fde3eb80031aa21fe420e87f7102634166b1847d1afd204e2979669101f11cc6b247f98a5e105c3fc96691a791fe629784f309de358c6ba8d7f08fa597c1ce91310f8a1f441f7964d010e4dbc6ad47f79a8a15ec3eb8d510a5e12dc27984ef2cd24cbc6b288130fda208421e84e90baa1f6e35085a88faf000c25b880f1a2a106420987d71a4a35d4b2787df0fa61fac6948d1124fa35b23ebc4b71aa21f5c3ed87e90e4a1f443fc964f1a4e12043fb47f9a49213c46bb8d0d090249546968d6b008e4e123edc4b70fae49246a887e309021f6c3ef87d30fee34a4683804720aa0f6493b8d0a8fef49242788d051a2e495402393851a3d1f6e92484f309de343c6908d051a2e0fbcb268047010e347482a83d91a3e49dc8fa93290fb609d4a768d1a8fc7349c6948d128faf12dc6a892490fae11243fb87f90fd61f8441087e31a1f34a4b278d0c8fc713cc68747d789e613c43f18d231abe347c93b87d70faa208c3f687e11a1f10f42ea8d188fc7492427887e32c9e35cc6868d290fd21c9492a8d5f1ad51f8e92487e30fbe208c3f58d291a1e344c92484ef09d6068c0d48d07008e4bda694c4f32cad34566aa8d291a9e203c6c184b71aa213cc27892491a2a03fc21f87e90e4a1fd492a84491ae235f46afc3d92ca135564078d83096e13c40228d550fbe1f4c92490551a2a0f6492a8d709aab000c20a880f1b0635e4b268d5f09e613bc1f6856d19a713cc27784f127624e34898878318fb334c25e8c7c9a9f203c6c18003096e13cc27784f11a9e34a4022841520aa35e41ec8d7124ee1f543f083ed2c9a15b46af87c31aaa4e3413a94149a9f12dc4078d83249234546a884f301fe10fc3f4872524ee35c41ec90551b0e011c2408d34901f000c6a88d4f2cea000c6a784b71aa213cc277932f101e204c39287d10fda208493b843f1ae203dcb338d29008a10546bc8d872c9a13ac6af81a320d1599e07f927d1a29353e20c8413096e35442798d4f08e6349c6bb964f0fbe1f4c3f59277087e35bc07f927d1a25353e25b8d5109e64cbc40788130e4a1f443f6882124ee10fc21e85d51a32593c07f8d6b24fa343268cc4f309de349c69084e907da1a842b685a89a131c6c27b40038006342425b8041076d34260018d4f26ce000c6a78d091a32599c8a48d5109e25a4cb488caaad2713cc1e18ca32d2334c423d8d7eaccf354427984f1229234bc6559607194534be23984811a5d59862bd85289a33342425b83e7075d34269358d1922920f6425b924909e6342469f80ff24ee10fc3f687d4acaf03fc21f40039a7a000c6a751bb8bc61c02001c4b71aa213cc2789691000610fc21e80f70baa16aca56856d0a3e15ec8b480c92cae02bc8628b5723762d6ab2bc52f2cd213cc2778d2107da1f7c3e887d30f8a49dc1d296670739000e297966909e613bc3f487eb0e4a1f443e392770742212c1d2839d005e000c01c847d08d60fbcb4985ab1aee595cb308d22acaf0264b2b5661acc2347c68285191a4a49c61ee9270ad27147c2bd8d731ad635d49268d2cad2335442979669096e13cc27785af0b5a15b428f857b0baa10f43f487eb0e4a1f443e3927707da0e941ce8d6b1aea34b4235924d1ae5593627984ef2c995a3e38a9220acf345a415180c8a0c7042c9704d4b8e2a13da25bc4b70a5635446a5967920c6351ab46c43d2d171fac3ef50638bb613cc3558841887a1fac3f88841107a418ab44c4ad2c8d5a1e2e296858e32179ab41c63b0ced5a062838560acff026483e4d6da4ee35b2b3ec7d50fda10f2b3dc7f1107a15aab3cc53b1a9d59de00e814caceb11cc6c3532f89e24cbab39c3db076159be1ee91e4896f12dc69e566dace212f4636564d81220fba854c4170ff7026406344b79aa214442958d4b0ff612dc01d90a908fa59a41ce87c52c9a1fd422450a98a2214ac6c38d311a7259a43f487eb1afe1c943e39277073a35bc235924d1af512de3fd85110a5642a425b83a12c9b1f143e387250fd649dc69c8d871afa35c423e8d83092a114c6a1c4f309e259c420d83f5199134e6279964c896f13c423b8653096e0e8a3fdc52b09e613bcb1687c50e4a1f4493b8d4307d60fbc043809109e614acb1687c50e4a49dcb34850f09de13c46a28d3f0ff634e424a826104be44c43c18cd2ac5b0e7423e8d469a8734fc29596692cde35046a2966d0ff758b43fd8d42acdb) (ReplayFast.packedGroup 6 0x1fbe18280030bf21bbc25381ef09f1169e18286ed0de2000c2fc85a707ea412426d81ed03ee10dc377871b0e3e1c5439084f90fde0f0c5a385110fde149428f935d095a000c30481db0dba2a5c4ba8cb315e6331c5ed8139060653424bac0030c121b8c0f181db0dba0d344ba8be919622f345784be9895a1b9c5f4966c92eb2f545ec94f915591fbe2788cab197234cc5ad45a78862344c21a44079a1e10da200c5390b4d0c16200840709fe07bc0f8912d060a13bc64391d918d9101e25e830509de321c8ec966c88030c1427784f119c6348c182c407060a45a469884070fde0c1469a80030c12100437b84fd244a07b44ba91d309b617e486d8029276a14f469649758dce13bc0ed81e70dba13c469c94c1160d10064ba84070fde0c14325800309ee13f491281ed03e207cc21a84372c4213141cb83c507b234b469c86930802136cafd85289a7313bc2788c5706062c1a696cd2d000525d64ba8305000614f4696c5392b0125d69128305080e000c27784f11a72315c4bb89751a3634b420084fd0bea14a40f88555086d34e637387ef0dba000c3048d350cc221943e081db06fd34d625684f697d30bfca6e4305a282101c698830523b21fbc20384f1197613c469980030c121b9c37181e303b6079c36e84f1214e12b45758139179a521419d82fb21690c1600187ef080e182437184ef03c6076c36e84f119ee34d462b8b0729d22f345f4833b060a42d269ad4f9160d34ce61c8cbb29f22baa698c4ef09e22dd48ec8b5a9a5f17dc2fc90489a53067c34f83348fef21dc3e0837c8fdf101c3f784f709de13c42618d2919e91fbe20387f70fdd34b63498d2ba4e61c023fbd1d90fed349e1a68bcc8fdf101c3f74d2583e213f2690c37f25fe197a68fc5150a4e18a2682c29f14412f3627391cd1479101e5e68003080e476427b84bd097e450425686090dce076c0f386dd244a51045a394c115ad2f3627b840723b212f425f8c74889b14f41d7440789ee12f400184f7095a13bc25f8c9915be113417d8407060630b410c82c5071111362778c990006182437381db03ce1b74226480f8b9a0f3421b44b7848e5582226d485027245045a7440785f60c048388bcc87db35a46c1847908be34d48738d7c80ef0e5c29c966080070fb427b8d2500ee0fb400184b71aa213cc37786ed0946341468f93d509f207b40f784dd09b63f84254844d0796349c40784070fc63482693c9c50a520fec6514d1f87da34140018d5109e6349c68f8c789a4f0fb46828003096e35442799055008e348463c4d0587da349468288838de21bbc4414d05896e01dc8ec8d5100060fb469286f118da341421883c3075e347a692c07709e613c46928d270e36335c694d1d91971349e1f684f69a4b0fb427b8d511a4a183c03b84f309e21c5466c91d919753416682880e9a4b13cc2788cc900ee348e8ec96709a43360423d8d329a0b0fd468283b6833306640164407889e11342948407005a34160238d2f2d21203e6828477101d347e68f8d809a2707dc21784de9a17050431d94ce86f745bc1bd47dba33a0dea03bc3ed09de13c403b87db1a9633da3edc3ed09e213bc03b8d510fb61c6c67a860f19c51f6e85384f109de315c9118b75069a1f6c3b287b922851f6e27784f1160e078c0ed8a3d19c501de1f68d0b0006354403b83c31a2634243ed4d1387da352a03bd0a709e613bc69081ef03e2084c25480770df610dc6658c4719ba2be45b38139096a344a690c14109fe1bbc37887150952582c3edc4f309de1f6c6654d1f88ee359a68bc43108661bec687c1fb0955343621884330dee471a642c19f22b50fb62788d0d07da130c64283ed0986345a409c71b09f91fde2788c6e87db343425680031aa213bc27887f719ea0fb4583860f19ee45a438a8b750272343c17d830318ae08641ae83888fef34344098d5109e2346c3fb91d91a3d1fde27984f10fed346e38a8d1a9a3f32e465d860f19551f6e27984ef0fb5346eaa394c69a1b12f468b8d0c9a33126c3804d158d2e1a6c2944d0d800612b425e84bf244a3432669c5c50869204e4098d15097a334a686cc8b0dce076c36e8adb1a1a30a2669c4b7000635446698c6c9a2b13c468a8c851a2a345e00184b719a6354268ad225102612b40018d5109e2130c61c967119722bac1818d0f09023612688c4f109e6130c63d4813800612dc6a884f309e2204c1fa8d111a2a335c2618cd3199134560018d8510260fd42788d1109e6489462284ad1aa2332427884f309022bdc689c3031a1d344640983f5000612dc6a884f3097a334c63c4d0f8dce076c0f386dd2549343618194209027204c25e8d0b800612dc6a884ef19a6321a683c0e9086d334e6c2847d0902359c6998863808e4152420d63108a5204e27884ef244a315c25680031aa2204c67a8ce309de13c437381e70dba183c67b9169160e2dd409c830310c61992409c4ef09e2130c64747f79992335c3078cd88fdf13bc2788c8e8fc7005c014814c8fb733743078cde8893017451d40038892351c3f187db07b2000c2ed8d51096e13cc21e87ef104659642409055008e34aa224cd51000611243fb8d648ff31c542f347f79aa2000c35585db0a5e13cc42047e38006176c279843d0fd21c9493b8d3e8fb7354400185db0a5e13cc6a286532cf610f23ebc7eb0879)) (q (ReplayFast.packedGroup 6 0x36069be93dc9aff1a7419c4d7d8a924b1a6bdc275266d35e62ac824320e209026bbd31d20be4c7a6bac0a30b0e097a6b9d63108b135c60a992af05c935be19f912a837313940dc4d6d84b603b494b4d6b85fa464a6b4c47d27c5359e2ff82ba8633061418c4d6582c2191c11a82f89ac70c8c15d46ff842e026485b86f10dfe1734a2c92209ac3083c0e64d5f977e2c426aec03f2c91356e1b481530edd35566aa848108ea3d5a6aacf5d08f63d426a8c1f50669353e384818709ca467a6a3c7870f21351626190a69a871a64a554d418a624ae269fc25b1a7b026ca864d398c4619f269ac63d0cfd34ce747846d1f5d34c62e6926e9a5f552c9094d2d87be46e24b4c96b12d200b2460c8c1117e00b2693c24523e1348e83884c49a4305e4689c20b236d34462bd840e916b22d44b589c1136a270c49888c104161c14a734d0fa8be07fa685c5230a2a16ba3a3c03907421d1c0594cf7883a57c42124cf584d637ea66dcc41068a2fda609c34b067a304a66bc59322e13356298958e9993332466a8cb909622bc266ac4af096a2baa664cae9195612cc6584cbb844a578a654c63d05e9323e15882f098fb46540e44c7bab6e3cba3bec77d0461315e0858a3a988b0e7488992d8983b152416e8567106a41443cd8233001a0aaa5f4c21f01121c8a225c11908de17bc2254bcd807639aa57bc53b24c91bce10990c68dcf0654371c21303991b762708868860b206440241e7a9ae05da0f1c3730b9e1c020edc35b03b1000e0f184f109de0c142798c7d03c612b418280030c121b9c27981db03ce1b7427892250dc612f42618cc9188a335c57b8303156a52143308b650266219410991a1032a07343e08cd5067654e2371c4f3060a489461381e317d212fc5e6922500061b8c10991a122d245040ca8d2f1a3e1bb437991d309b618a422784990a7a14e40ff8425018202fcae74af9858a41c2371c30509e630743718af91691307618284f315b12be60f18be9097e000c18286090dce13cc0ed81e70dba2be46404be9860a13cc2788c7a979b2f34182800317d2084c8b49141032a34bc37684dd0c52143c84990b3059e072a5f4cbcd244a0c1400186090dce13cc0ed81e70dba2d5c5738ca3186a2be46534bcd83c60c1425f8d1095f30c0c55a46e3860a13cc63c41e38006078c3718a979a9614f427c84f703da1c6c9348bcc83c7078c371c4f3060a13bc8538c470006182437181db0dba4f5427b8af916ce1c6c38f871519ba336c54b8cde83c7429c18280030c121b8c27981e303b61b746a58c1d0a26145429c8c8f09f207b40f784f7179a1bbc376871b09ba315c2278be9095210946548c791906309c64094f915b132a61f483cb1779323e27c8003060a13cc9ea8b4907d201ac8538b3d09e22d9430486e703b6079c36e81ed1522323c8368d0b150e2da4a2a84b516c5323e27893d5060a13cc5b2844f0006307418284f327aa2d241f083e900ba14e428a851309ee1bb45ab84dd177a109262bcd4b214e0c1400186090dc613cc0f181db0dba13c462b4c1da7aa352c853830500061b8c27981e303b61b742788c8f195231145b28cd91992182460e4ca9800617d42fc85f7094e07d426d4c8f9a96000c684862898af33246228cd9183b349c57b4be9986a32a45738d2719452f3626d86ed09ed06660ce8198977b00f4b2e4ab5827212d4a4249758d9216ba2d3c7f70d65101e68a807709b90fb68a786b4860b169c00183050dda1bcc20383ed0e361c5439084f523ae100c4ba84bd095a476430486e703b61b7463a8c2528824bea4bad1d909e232e465589751a620654824919121b64cf40e5801501d2031a4bac4f11a65169e1f691d9060a1c8438a871f09e2169c4ba8cb7187232ec00186090dc6076c36e84f127aa2bac5ad8a9786060d3455a93612a6d25d62d383ed23b20c1438d84f11971169e00183050e2a0fb48ec88830e42182437181e303b61b749ea8b47184a31dc56b8d2718d90fb6182872107da169c2778a971a7212f44ba4a97860a1c841f685a709de34e4390888312eb2b7c1818c2c87db13bc27883ed191e169c27883050e3e13bc1f68cf30e42315c55a87150c96101c001860912ea12b454b8629058214e46b049758b4e13c4182871f09de0fb4679872118ae2ad400189750a7a14e46b08b07848e0fa21f6c3050e3e13bc1f68c97097a220a1f6c3050e42169c00186090dce13bc36e83ed095a12f433088650f8230b40ed86dd06fd0fb618287210b4e101c00184ef110630b44ba853d0a722ad41f68c86956b000c30486e703b61b742ed8d2092eb0c1438a85a70c96101c31480028b4f0c142d384ef09e21c6c67a45a7860a13bc38d85a7110632623f7c21709f1169e182871b09de12f464c4407860a1bc437780030c1213bc2fd85f90b4e1c6c38a87210fde12b454b8407078632643f780030c120c142fd85a70e361c5439084ad152e13bc4ba82fb20e22c1c18182ff15692c1e5688301177925d618287150e36000c3f786090bf6169c39084ad152e1bbc37885f9080e0f0c277897518592a5e37384ef03b61b742788cf718ae33d45838d39261d1fbe18287210e36169c3f78a96960f13bc278833b069a0d045ba903718392a5e27884ef19ea315c5838d3909e213bc54b84b519c52a5e00189758c121b9c0ed86dd25f5) (q (ReplayFast.packedGroup 6 0x22d490995d9136d22d645889b5115e0a74a5589b909c21494b2785130c522704251802b0042009c1c98019073224c446095c7060204cca6b830f116922c6b27947d053b27044578705053a128c47988d7244a22541a088b10606082ca1594a891a7592418286dc915f0a74b2789010d6b51f44e1429d9382593c35a829d121622bc38588d292170e5c1cc86830d1a135c4fa48af93820d9cb2786b5053a279474d955b072a0e5c1cc88af13a65374afd91d9124e27ec68b89e713ea16dca5889ec915f593c35a829d115e234e75489fa915f593c35a829d11a6578c45748d389e62704b27829d2ab60d9c2da8185040a035c82b890b11a53a6e1cb839909c63a6c4fa429d872e0e6414e84e509ce276474dd1d313c3135c0f690b8853b3a6c14e88c491470e541cb839923b2345c21889e70b66415a14ece9b126e0d1c4e087050d1606141b396571236537447a89c72b6e52cc27987b7114620b40739493053a2782b2bd45f040606148be87b30ed64a24b0f89c71176228a74dc34713821ad40d185250a26593c314831700560e4c00c83990c1e053474d83630a26009c290839300320e5c15085a9053e030c20f48779a2e274a35ad64f0d6a1a2c4e146b5ac9e1ad44e184e713691ad6b2789c1138626d438283470c1e1ad443588770f561f048a188f522fa2442b27d3332c9d1c9e3938072a96352c44345651841655aab27d64f22d258b49129651112951163869444aca3270438684a3005600840138019136a23b446084e3067e51161819444926f27041ca8399126d593e4dc962d87260e5cb16841cac93111ca3c49378c6218cc49b551f9c92395c2358e60938359244e08ea9a476547a753c395072e0e6475484291d4d59362c59172ac930e4c1cb89c1083a574cb16c027003245a4b11d1650185241e1b3836b120d556e1ca83990c62556a1a9c353225d582e11490aea3bf0d548ef49e789e213bc4f355e3a476574aadbc303288d56ce1a390fcab1f18cc172916f0cc1242e1ca839902aa054c485555b8c66242a46bc395073218c431988d6a60716f49815297869a353a7e5d29708ee117c7e544bb89762046408839e8947128caad88bd0962264aaadc4ad1d69128e25184ad1d6a265293cd2792bb5128e25684a30dde0e541cc84a5a8921292a73c6890e121ad2a60d1f9063952ce057919ea7ff18f417951eb8e5e0e72897c193066142fe0f884fe9d6b0e4c1ca83e09aa3109c949498785e60bc4377944893070abc17982f10dea35424bdd1eb27b925de29893dd23824b024b9c351216925be85382a492d74ffc03949698dea1bb433d49678e22556a4a1c4c924d924fe2a7912e925b3ad42369020921724fc90989ec91770e541cb952e912b22ec44a9165130d22ee47a82a5112a261c01080190056009c4b485a31175237625695b283d30d140f44895912a2374350947d12d522ee1c9839708352256a6088f512160dac4b589671306563c38290bf112a22ec41987ad22f922ee27784f312f647644b74895912a080c45d4895a9820e641cb8943190a25ec0c3896713061c14ac788f512160dac85f84ef108a22543b7892d12ee52cc4b9492d872a0e64909892d02a622eaa60c39707321a2ca7350bf91ea242c1ca83970b6616f4218896e912b23d44858395072e035407095e31129259ea76897712e653044bd90bf12ce2252a60c71b298142fe0c38205217e0d3cadb4967a8a2259aafdc395072e5212af1d52f12dd573e04183e291eb0a5447a497f872e0e644a38c8513310db62c98f1086bf08441af836c91eb0a4c4bf48d791ae484c47a55bf862242d2999c39707324ccaadbc81d0eda28f445d558f872a0e643198631125a484c4bb5539855e0b4a4bfc29712fd547e8d08027072600641cb80c3083925fe44a94dd12de10ec4bf550d8986352aa76c63b097e128aa6ec5d129b9539e4a18689190a25eaa6ec395072e03cc21c54d787260e647d58fc508d63f4aa68c1f503de0732a67d01f1ffa11ac81554c1aa8e474aa5ac3032c1152ae0ca91d2a9270e541cb85b30b6a10e44e354858b8a10c2a3ed1a12ba551c69a28695058e1b3aa2fc3950732054c0aa89368dab03cc36a49d5855e32a249bc9372426275274cc29704bd3a5e74a8e9909923a5aa2cc689217e1c1430788172969063e0c78149039951563008452a843183c25a94d0836f06dc16c5415861251fa9f1c5390b553f1e38084d31ae53eb6b1184409d1b3a347d6846d1f8d4e16312867ca6fb1b04959535d8aaa18ec937532f842e0502994c5770af21c02987d517292535566aa8e789843189429f4b33aa3e4c3c599834d18414c3e19f95bea60f360c97fc12f20d94bee2fc8458a58f1bec378867e880b03b420252b99b3a3cbc2968f2ca55f186c3108528a54b3d4c32a8f56a52f3e9c2308fb09d433a942398ea0a4ef097c12d92718b0a0cd2932c39d0a924cfa8ebc03907414736112805d072a00f4b2d51c787ae145c20851b9a7660b428dbc03b0741464e07480e3081911461ca83c902b611428b7c5f10559001e298800688a3129c2288528a2b700e48a7c5310a924fb2896cf0f0ca63c4a566d225159910162028434a233382c0d48e7ca22712cc0aa947128c93a3e2e295308eff0ec43bf83ae9b0f1c6c25f9220983b17c460e4d85a23200126c1c64728f9) (ReplayFast.packedGroup 6 0x22ee48f8393117624121afc31112120cf41a58905117a24921a9c6930d9d0c5627294e686230c541a98310863b0b9490e831c86230c4448188b3062a248c180835f06db0c3c78043158622240c1af8227004a088c00b871d062a0a7c446836d275a235406180af1c26389c16e8e2286db0a7c4468223054224841888903044e14540128523002e0db41ae8fd1124a16a446a80c30b2602bc70c82dd1c490db61508921062a1454291835d124a16a41b6435392460c4448188b306ba0d6c49288dd11a90c4618582270446360c48e93ff05e60bc431586ef0df607bc0fd838906220d74492431192460d7c1888353120a1a2c38282a1124223b445984f106a624141b3887110d6201c41694650b6a0ee421b891291db1c1c2c986b286bf0c3c19d8353120a089c16982d106be24941a388d51fa2347a1afc35f0fc50c4618888d50c12089c1ad88ec862318241138311124a0d74476c30f05a523960d18025002e223406180af1bf90c460d188e50c12089c3f1831105a92396491860f122d0d4e113822506a623541a8833103da0ccc37683891166088c0fa86f505f2240c45e89250622248c46ed4e9122d0e4e0cf8392917b089c11283570e2d22ee103833f06fa1edc3d5818522ca2494345917b1176467c13491729177459449284e7122d1aee2e582908d731aec36b86b8913309342db90d30bc1198631981530eb61e9c42f817705ca1984099921a8d1b062c346831f04e21e2c3d84895892a44f243dc335066220762c2938c8ebb583496994648eaf19a433787008d6b14149c9452188fe11b47e245138c72156a251ceab10f6237449644618e124d5c1bc439988ee11847fc439788e611c422e8ffa8727089c112869f06710a761038205112505a69dc8376804f44ec0e4402184161d749de4019903a0a7426180270a420e4c47a825f112a05a42898021053a00641cc8899121a3f4406188e5015e53b47178e1d1326093448543938a261d5c01083970d6a082cab587bb0f721d6c42a87570e1e008414e84a307260e64a768995132605549de8d990272182431188e5135252ac2c986b11331144e189829c82d30a74189851302d245944c687570baa574a289c0270a420a5412f87570baa0084289810b2b1245942d44757872e26844c982a1112a22f43ab898c903b128c010829d06263c2a3abc021094658b48d089a929a6239236ec6352c91008601086b5917a0e5e476829c8043008435a829d28a20e5a35ac021053a0a7c44a82fd1176514438d86b50baa251c497829529922434b1f8683028d0e5638c8678804300841c9839507c20084261829c82d30e541c983e280571c44aae40218042537444c8991052e10ec4d040218946008400c80850d6a0e541cc89070056484c0b48947113224344ca88f90412035427881550e661dbc3ab881d02ea04cc14e83930732264c6cb81390c4623944d494ab0dba2662479d5a31b6d05a60b4890c82e31bdc367416991e608a40b48171072a0e6401592130d6a241c4a38899132a035427888f903d61e5c126827891f3062c0c2899929562392479c02100320214292c2fb0491146e38e8719054900ae44c890d0d6a23cc44a892f053a008428d82410056149415d80270a42098c00c89471fa22394061824d015e386c16e8e1091e70bf449746b5853a1ad4476c4c31d691ad635a82fd125e0bec14e89d511af1c6ca6a48c58e36130c33f48c186ca061c98548af86aa083c05f90ce914718f417b489d81aa454cb0f46b585f625cc44a46858c7a19e20f3c4ef03cd129601a896a872f0a8c4d0429d872a0e6414e86b50e2a0e5c25e84a483cf04e40f343978d6a58b44c6429d8d6a58b48b48685053a26b447689b50056008401380191182053409c8ea6853b1ad4b16829d22d223b40c38685136e4ccc4f389c1005600840138019072a0e5ca6e952f0866244444e80cf06d60814460815525911a164da90390539142e34386850a150a7614e83970732252c64289b890ef111c24781dd21411ad635a89e5136a000ca3e88f313260e641cb829d12a632144ec81870d1227043828937136a128c1c98395118a517c1018877138e228c48d88f5069a0c0c8cd943891470dac98148778406517c1ca839729ba10cc48d80cf06d6228a35ac6b510ee1494289862900560e4c00c839911ae23e423288ae91f300ac00c8399204a11fc0a68eb091af00ac00c839908fa11ac241814d1d591ad643b88d70a4a144c3148395072e0e6435a8213234213f4378843111f210a48048465201923e6ae989ac90ef21dc46b85250a2618a41c98395072e0e64a5586b520063fbc7fd84c913722734afd95d28d6b270430786b490ef235c29285130c5227041c98395072e0e64493893111f2183c48094f509c63fe47f68447085221dc4f648f987260e648018ffb099223e427394f4926314942898629053a27041c9895f12ae183c2709002924f14942898629053a27041c98395072e0e646428d0d12be253c3078fee91af1494289862907260e5c1cc89271fe23fd423388d6924f14942898629072e0e64493901508ca235a493c5250a2618a423e88d692172654223897e91af0e4c1cb83991fe6404c2359018916b18cc17f866091631bd436748af829a43c214ec9c1115e1494289964f0c520e541cc829d295622c44da89b90c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc46d430b920a089c11288f50e2e06cc13a8025002e0c2c483884d018656ec15285a31135241e8b288f486170dd414f8905044e089447a87170366009400b830b112124160ec890501ee089c11288f50e2e009400b89170186241cadd85a31291241e48380f7004a005c06182050366035411280af2b6a1b6a48fc7150a4e00a427b84fd098612fc0f688d3132d247638a9180922f06cc07b88fa920f03dc113822511ea1c5c4a081b3004a005c185c0c3049a0c2a482c343044e089447a871703b222cc4a049039282061446d4901836623ee13a82a491f3089c480436d91ea0894add85a311d10c2e1138223044a0d0c7b48f851c3e02bc449830b111e0b741b648f583b223ec00b802511ea030c47c8905122e06cc1128903049a387c48388db015e224a483c1b3049a243c3db878f0f564d6c900917d11ee4764477490391ea247c48e8903122d23ee47a891f123a245c0d9923b11f60934481c90711b123ee28a85230b5223d448e8905122e07641128f8f0b26256447d897d22f647e48a148f991ea2414112956f120523d647a81b311f2093448282251a1656ec7c789232c6d23e648e894911eb145429188f5036607644828275044a23e4add4923844a245cada8593017e248615189ba923f241478f491d844e089448dc33103da42e41994905922e0764113822506960d3c482912f11b5245e0ec8227044a261448b833d0692257489788fe922f07644c2891705f60c1c189893d11a227f4105870d2a6e1eec33084b513c5245e11382250366245c126895d0662064c480491783b226141138223044a3da47c28f8705ba24f448489fd06062342489c9291212256a488c6830d121a2ca7f490f8e12576c8a1888a9217084c4094909844e088c18693fe8fc31f84949490789ce25421c4c4e111e10c2e113822306160bcc17886ef03de0e22481cd0b2b7524063f182d091cb0c1c17848d58e12586a465c713235d21364498891067e222a1afd55f109a4d620d9c1b3052a0d7a459c33d06922362434c7e30a4e00a486d88fb13ba232c4f4831113dd193e106956a86bf193c11388690dda089411181b30de20a440fb833903e222cc38d87210e2a1c0c14b835f1a3e23549ea81cd095a04cc16982fb11ca24044828903067a2242482c985068a2502481c43b067a2532480c97d067a2562472c8e5120225f44fc89dd119624e44fb820d2841235646a8025002e030a46ac64f044e21a43768225044606cc378829103ee0ce43908715052e40fc9f085150a4608942d495ba8c9f089c43486ed044a088c0d986f1052207dc19c81f111661c6c39087150e06193c14b835f0a2a148c00b88d527aa12b42d4890303961094164905507be0922481cd1f0676089c0e382d505f62394480897d13f2277449c89f706f218cc307930c920310ec4b689d1139e24cc4a68365041a4d64319868b126a1f0400185d91089239644f88a9112622b44558891111e13cc2da836526b21a2c92048d5844e21a43768225044606cc378829103ee0ce4390871506c522ee4548893111622b445088ab112244ac273916d292d21a60d9864f052e009400b914111760a4c061886911aa0e4c28a8523052e16a4012835f0822108246ec9d711e225c44f180af1a9d235628a85230b52005c01280c3044a4f841b195ba90d3005c01280c306be149c1138029044608949148d4b2a1a08040f681ef03e212b425e961d22fe436c8358cf707be092417d88d5067621a44498901114121a647283770f7e1ed446e886913ba10ec4e24869920627bc4ac89e909c621a2481c70f0876272c4e794fb11852376477843b11f5235646e89dd114223544b848dd91ba224c480c889114a582445548dd91ba23964b6843b12f9237646a88cb13ee58244f448d58e1e55ac21d87bb139e230c330893291a7436c83548bb86be0a5c4c7889708762672459c2270446089437786f105f207ec148488d8682576a327c1b3052a226c0d9864f052e26ea327c1b306be10ec4d5435f81e6174465d4305860a21a218ac63511a50c4609c93b68367243c0d9831122ca0a940d983151202145400b85a32bd50c5618a81b312060c4448487152a1a13dc48b8923116612f4181960912390c560d984ad1a9506ce4928315123e0e4c482868b062223940d9819512121c241af890306fa1ee442a87b712020d9428a85232342084c48391d9124216a40e5888d1226164c47682c9267613cc2da8f110c9e248a18ac925062a138448b4315924a0c44484835f120606cc8b8859311b906ce49288e5062223541b18393062224241af8709123e061c27294b3111a240c2938029044a245c22c9143117645c43df87b904d21dac42a8edf036611bc18a490192062394188890b122224041c983629223005c0129623121745a4485490d8e262212485c0bf111a240c4808907a3424764490843b1225240e1888909041622ca480c925123e0c4448480a706be24042c989212342353c46a49018622242438480a706be06e446a88f9817e240247ad1a10b51239647c88d506be239447a85150a4645949c048f991ea145429188f922d24e0247cc311120123d618888f511f224068d082a491f323d41af82252b7602fc48748f5844a0d7cadd80a7004a005c46a80c31176459449248bb86be0c4448487091a9e22ea46ed1a11241) (ReplayFast.packedGroup 6 0x581c469476386160cecaed83770e1a244c17e88b68e9302bc0d980d506160cec1b5876b0e9a06bc436800303d6059445b46b7815e0c2c1c4835d117a0d840128017018614941c981b301aa094413a86db0b1624341524525872606cc06a836b044e088c112890311b62504057824d0a3a347470d8e1103d60b8c0a788e512550e4e106820511b50e2614e830b07120834102898506b623fa1c4c29d06160e244ae839306aa0d444f988ff030e02bc4c281b301aa0c2c19d874910da01ac29287bf0ed61ada292c30b0676088c29283768e9327cc47f8187015e0c2c19d87490eca1ade0da84e311b90e2614e830b0712061447f835b234224021c4c1b301aa147400181b306d6089c11181eb029e0e24472893c8a3b06cc126830b06761e5c3d983ed84fa1b848b5438982a6234214ec29d071206cc13a95dc87131a8412888b90542224c384825106160cec8d091d90e3e222c48788a70f721a2427288550d6d0a769128901115209448ec91a10b8a0c2c19d801f0a3a0e2448888db12f20814057818709ca587c3b1881709a20fac14e89810e0a0fb4307897087130c2c35083630e3e0cec1138225041a1c241be87b910aa0e2447b88c329661adc0bf868306711ade45d86b691871a84185833b09ce23721c4c20d0e120c2c19d871f117645c457b83889177162c44248b99a165912454c30b067606cc45482a106a20d6c4dd894911d21a2c0c290b091531a846858251036609d4b2282a491431a4c365489f8c7619ea44bc2691ec521fe25991608daf0e04152429d8e3610d421881f109fe130c25f83d484a3225c48088970616094445e8361053a32ec4c7429d804a005c061829d06160cec0d9887f049a4d6c3cb876b0dae240c46d8205015e22e40d746d7853a083436b487f8a4e00a40128523128a25246a592290b4612f40f6842121b641ac20846d786160cec0d988c3049a1b5c386935b0f221eb48b59201030a247c47e4251a342225c001830b067606cc1b58527044e00a40128017113e23bc46d88ff0b7a1c2448787b70f720d8c061878f10aa23c418b8393215e4d6c47b845904a21a2427091e7105a21fc134854d1bf24e0c702489f853a00a40128017113e030c46889e3029a02bc09c8de6913f0a7444b830b0676227c1c988a10f7e243c012801701860a7444b8029015e22e40a68de691430814185833b0ed61d344508979015e139488e48a183660354185833b044602bc436929700d60924463831311ba53e44f8489f86c60c2a44bc897061e429c150899d0986253214ec29d112e0a84454429d853a225c8d088a8853b224c45088ad113e0c2c19d81b311160a741b18393121e229c3db84e5252e31f48b848a1914222ec44d48c386160cec0d9824d23e60df245dc8971152168c0d9889f01c2000c1138515004a089400b947b22d2352c91488931116222410081ed027258744488185117641540618424917712b40d9836b2a1a12f445588a50606474244bc8c3112e22ec4568d4b245254344449225095a12f410088ab1142224ca5a88a49177228445d95f7115522ee32592251126183c45d888b11124f541058303096a12f4b0488a49177224c2ea87070d420c2c19d81a3228622ec3dc839310aa430445348c38876263c65d89d10e0e230c912896c91870c2c19d820d2bb61eec42f88c3126612b44e28d09139d271625a89c4926732ec4e889332bee273a499c9c50606089c11196090c1e272445a8d83126532ee6a592292a1a230c91284ad097a08044e789c512da52d44e44c8f849a55e48be4c7d8f1e09a49ad49f9832a27e25dec06527992bde27295c4950f558485b8a872a5e1bc41ee9220950f03a4ab090b71a6210ca19ac19f0d3e48bc22b8334947b274c0e549fb8dda468a4fcc20f2111050e078802c80030004006814293ef0254a8549f58df61bc433c456b816e04422b4c56b0a0215a24f7c5512bd927b682f9336860b0c1436e401980324aba4f4c0191ab9101e00c840693cf00645de49e5803234520ccc0190331276600c8c7c93ab00648cb49d3803246524e6c0191f85272e00c9612938f0064b0b49c3803245724e0c0192a7526e600c958c936f0064aac49b580324d7a4d6c019287526ae00c919893530064a9049a5803254a24d0c0192769266600c91be932f00649164995803248624c9c019211d264600c90c8931b00648de497f803244224bec01921e925ae00c90aa92c7006484d495f803242524adc019209916c600c85b092b30064822402d803200b2294c0190a51255e1a6944712a745b435c48b99172236c09c897092a30e2c8eb803921e51e8e08b85f10f452386470899712c64a5c4d2494f8416566a4a6c30b06b60d7429382270052145400b86292b41252e11295a8928f136c67b49398c7613049a1493783f21c0249ac20d06fd2236384888c873311cc1cc493180ce35e2497c30913a924b60958d62925314dc6b4492782b2323a492c41315ed248e1ab95aa8b93025c8f444058b92101248bc01904ea06cc8804907a882562a482c369283523e61ba8a8691eb080c51e48b38e12525a3d4c3690f51118e23d8462909b03c4a9f46978d2e538a3d2c2fd0f490c2e185916911e90c2e47a9165109a06cc13a830b11f20db618782a486170c2c012801701860db2426c227044a23d438b830b03b2)) (q (ReplayFast.packedGroup 6 0xf242ad50158d3a14a2809c37313de427a804d631267938c671886531c6925064a08301176d3fe690193629feb0c9c0df83629fe73fcc23f84811f613fce7d584831fa53fc623e8e8a9fdf11e423d847520053fb64f783d29d6f408c75b846f20593f967458fd308de3f127f1c6450c8214a27edc9e51f87066426e4f9d89364412559c63315653e3e1308f858a3e0aea2c1c5830e013e0e25a94a89edf09d40d9832104aa094416a4f698cd619c43804f678c921c02725c57d0a51293601181629497392c6f684811c9128767818f0d08fe39b2188ca1d149a0c4452547a9830e1ea27b2c701067217fc3244f35a3fa070c0de8d5c9dbf0c9c04f936e9d6b09d40d983730d8e16742d296310a513ac636086c70e013ab633686750e013a764e781fe97ff0d3c56a499792b2265c0524b4196820d0c5ff4b839d3a2e0c7f586571fc52e0e32a865b1fc92a965c182fd15493aae2d7868f0a513aa69c888389d4f272c33c4ea5815e2ce274ecfa51f42194c7ce4c1d8caa14bc60e4e9b8d9e1bd42ad895e9c7b0f8c24e83e88d9b1a543664e25812e21ec12d4e2381424c9a70fc0950185386e2f88653106d38661c6838f1fb52f0e9308bc29c2749d42ff82ed265214a2708d27503fe256cb1a46cd8c461c443664d6193a635826ccc1f703e207326cbc6f50dda19e268fcd851a3e2ce26c2c34b06922d526c1cd8306960d245b94501806a01442804d8398aa0d3c59f4d799e6e3c9c2328f349ad300ec68e4d63812e161c99a90cc9abf2d441a48c2e8a0301c4a0087370a024b926aec16303fd35662a48f6e9aaf151c68e494b92961f1a6a9c6c32c41353e0228419018d34c678c84291e2d347e1a78c329a3b14c49f64d178a624cfc8eb4d1580a215249674d0d9c7a10a471d4d0b970e2a7c1818b969977545c06340098a6210a400483a098fb4d0c33e85391395312670586551c1d2f7e091802c97b3043408281fe977f38342968e0a95f3257c3654a89a87e0b524f9c19909b527c600e845a93a3279426b49cf824e058a4e4cbbf28e6357a4e2cc4905fa2f7a37cc6f909b926ee7e281a91c5d26961818ad8931f309c21d8c2e9303160c208497993ca13724b6c119035200dc448874f02890ff61fe84d892bb380479d82691db925560cd894d832e00b24a5c7290ad12526050840e928b13e427b81ef2471250617e830317b124f69e295049267265c088492b8b6e559248fd3492a95244e07f8dd09223479c89c90a0912b0f6444a490f89ce230a486c60f09ce1ae2481c917052124061408d7491ff00dc0d4906e90fb14bc827407b80b201ec02b887c9037120c40d90bd27b523f60dd81fe91df23bc47e8eb108fa3a7247ec46508ce3a92477d56d1d71239625a915891bb50bc63948db860e2692205c40d0816160c26d48d98c76130433f48d382ca06ba463c8c711a605cc0b68e6c91a736940b78d94918f561c6d848c38e0a52523edc207067e1f6c87f48bd8852014cb2984409177088c35e86c30b3a439429448378a5e20dc30a48b98e3612fcb4148b7806603fcac948ad8afa0974455cd75226122a628283f08a1314241f848a78a9e1de2452d37708524da43ea489b8a6e4442449c02304c122463e887f52095223e0b790ec911700ec6c2480b8076051485e839e8a3b14745aa44939016124a444c36501ae23541069308910f52348b54877899211a465648758a3e14442d5481780224b7a3b2c4590bf21a3c3674763ac9a179a3a4c36f0e2a1a544f746e987620ebc008850d07a51ade06b91848a4b56b4761451daa662ce21c9d34715120d04545438985962be2171c8750f6a21c4403887685c318d4a3c42df8bca46ea154c59b0b4214a214ec59d0b4a272a128c6250c3a14a210dc2bb058a4d2208ec2bb057a4d2206cc30b067606cc14e8389115a0d7445e8361112622444458207030a03643d987bf21f245aa06cc389053a22b445e8891044e088c405821b01b20aa408e888f1b0624244528889243e22aa10dc389053a22b40d988bd1122093411382251da9036610d8389053a22b41858361111608944438025002e030c0d988bd1122093416f80dd01b209446fb80b10e621e843c0889b05c20e24185829d115a0d740d988bd1122093413a82251dce168c15242e1844608942c58ebd12960b74976823284a30e2414e88ad117a2244185833b06c2222c0d9835d1126081c17d83770f6e1eac90088a705be033c12882751136411c15242df87120c2c14e88ad06ba0d8444588bd112206140d9824d1126081c19d836b0a3a0b7c17d830706ee222444787b702a61e3c0f586e904f90b7e1c4830b053a22b41b0888b117a22440c2835d0a3a06cc1268893040e0dac1138223044a0e4c44782df1eca355c7c182e103d50b7e0d9836b0446089429281eb05c60b7c7b34525844608946a982dd1ab10e4e1c4830b053a22b41b0888b117a22440c2835d0a3a224c10381b306d6089c1118d8305e222940a784f103d50e260d980d504a20c2c19d8025002e0e241ae88bd06c2030c292839311b2093435b95db0f6e1e3c3d5827d24021b8447b916b02fe44dc47446b786160d841138029002e1c3447e83130c4656821c9c30b07120d7445e8361004a005c0618525072606cc06a82510a4e00a435b87630f7e1d343a4886d02fe061c0358955128a) (q (ReplayFast.packedGroup 6 0x40024a3c1ed128d160e2bf85828c4318844b54f698b0a16047b454d786e218f499454c9a99235d29e1cebb278611fc8164ea78e223a9a869c37121a54aee19592bb0575158e2838562a993480c833517b85b245ec16a54738b0a47a4a398260a63300e498c4b738616028c5b990cc8cef1bd43768676a96b11948105497869a2fd2303d5670c0d2dcea4b802c96632cc45b98341167d19c601595ca8cd719c433554b38a2216a2a55c077083951f64d0843689a7134c20e5001a00e120480054218a721b0c99485aa90ff1c3443f48bb94ea33c45b88af719d51df608b877c80f7006c03d48898b4a22ea279c4f3111121fe181887e85c7138417144ef840e13ba879c7052841276618589d8a103082ca5548b584064202145c28b21e5206e01d881a8c071c3445a421b8bf6086a2b5c0e30ad50ff634c947c833b06741fe42b982b20ae2154d4b305510cbe301832ea9670a8c06c54b1810201f404180d9005949e62cf859905460364294489d840a2272622c20524f1079e10181e68efb08743be4ab58a6e3112460c203156913be27788c0a8430c04a104d7186d235c2a55c4af2c11525e0cb9614a10305548405495869252caa22c4b5288951662719458a8e30d5ca3851d5868e47524ccc30b13312656a5d8994a62b25f42ad4fef987e31043078c369d7335d420d4ea188e23ae274fce9f1fde3a827fec03b262a0e7a74fcffd1ffe120474f4eb988ee3ae28d1c2f52976256a837d1a304460bc27fdc46920de3feaa49c2f105ee089c7f149c3a976270aa47cca115ca0c0c6194abb86060bfc55d548d960a0bf45f3547d856e0cca9b0c2b506610dee384837a90b31c249b08858a8f349d48e95473865a0b5aa2fd63113a146262d884a6a1f70cfc60650f180fe25642d8920f0955098e04f8262a0af43c482b90fb11dd25fe2cf871312fe257c8c451f98e2649d411191f8a07f40fc3805447816a02ec016543f840e0dfa472c20311c950ee0a4814b0059457e0aa915ea873083c05f8110a86f1c341bc542f9fc6156a946c9d3251950b62e085c304a227d2a15d22f08ae44ba872d27521c9508e0df8bd8a81744eca058420a8370114291540b9aea0ce2980c41326013f6e2978d1487970f241e58fdaa7db066426c46f983f21be29f0ce0904ca3b8a4b6c46912d94f660fa80a512b54f3601180a11ab94f164e98d0ea76f0cf41a48b2ca2230abc198466b8cd64442197c32f02560aea9dac5390c514eb634f948ea7230dc44ad802d03fe04ac17c53839e3a381c1328ee08a270f7428953818a724cca9bec023264d4976070925ca6d302fc9afd13b2bf94d5e0a9894ea2234ca41284e9da276425c8529110925b24b474e4d5da0c235729a3c70d2af94cfe6198ca115ca323464d94fd16a926de4db9556a66b41ec8fa801b07ad4cceb108628a647345c6fd45638a62158c1ce53198076379a321c6430ab54c3629490238c86408a985c0a513a6066c1b151eb99aa47aa1d9c53b07654c2637b86d0a6071524a119318a5ff1bbc99152ed8a2e0f5a972c363055e0ce296fd62523ad02ce3a180b2a5a719e4925867ea59f0d2c89152cd9b42099c6d352c9ab923b9295ecd1f032647ca958c1bf06460d8a957d5bb1c1a0994773529184d63c5a946c95506c5498628685190c5149060508199082148f628790549f5b3eb4856444188521104b459292a4773c6478b8faf8aea3eba91cc363057a44ba82ccebd04ce3b0a7d7c091085241649bb4c03a3e2131259bd5bb1653300c59b8b29068a2d127c4cfaf1c5209a47c4522d8b0a1c0290ec42926365a2c220521bab72382a90ccd972c7a57ba8fec50f075d2cde19e834b166d336e1c98a989827304c66d4c0386920d3c1a18c02a3f308f48e851f3a3e630cc1a28bf4a3e70d2c19e8c0ca3cf1dec49f4bd197a22b8c55582ff158d474eb1085ff05ad47462cc859f12be434a8dfc6c10af216ba5e8d2bd05fa0c0c5e851bda59a01d28ddcae5158e2a3494b8adea35f4a444a094e1159125064a0928ca35b15ec21a51a39fc60bd28cdca4514be1e945195199808e57928cbc09f28154656011825aa2a7454c1b15185813e0982228d3d908a246b28c0c70b0cc945fe19c869920293ae67f78eb8929b253470849f7808627da8bdc2af06c545b604b943724ad04c615e82c9026145ae37d86f10cf5458697f9070a11b0dbc3809045a11a41127caceaf27de3e528aec699067144de37a9136a0f341e469f5159939619da884c71322121c028a9c2bd067144e699485a8a217442c33c863d0481275605a89d48653161419451378b123f8a897c69f285944ae32a8ee89dbf3b7c2be949103fd3db62a485471ed935a62a38d688a47545c06545158a4614542d4511da0d2025c1aa825a949b006c5265111977a0f5a884c9ef07aa18fc4bf432986520972880d63121b543fe1fc8434a1f33fb49be83d2a1eb396432a8e5ca1e74ac40f894910a2e58d2876c5990e26167c36090d39fc61c02864c6f5064a0bd285ec3092163094433c50ab977a0f4284dc63d061200aa84acf0508523c1a847d0891e561204798508988fe120c7ae506f88fe23ba82bc8ef090643c2827c131005941365248a0f05fa28da825c579208b1a64294503fa312190c29450398e0a2bda303c2cf0c0d2ff691e91e717f92f0e5e18c68a047) (ReplayFast.packedGroup 6 0x4d4c0ca965eaceb10ec6534a5194a2289ca698a84ace3070c0de9060a89b0054a26566d99aa3cc42978f2ca77f084c0e5524183ee10dc9205391828610da8dad025185143fe9bf92f7231142ae016814321fd338610981c8818b036406289e696ef4efc8554a819a0610ec6704a7b96ee46d245aca8114f6289c45a8a16935326a49c855adab5a2a4a9e2c14b27892b3e567903eacd72d1c63684e318e145760f6915ca337466c5045537a77254da8acc2bf1a51098e38d9158839f073c8678262acd307c40a0550baa160f8ab33c03500763652b30c4571e520b5ab2fd0e126a614644bc5497892a115a7ecc49522090cc619888ee999737447f58d411fb12af657f8a1908762c4a28ecccb14e210ec67443478a3a2af4a4b8317068e1472b2ecc2f193e0d345a8565b9e423c743298f24acb301545f45649ac921c020a1c0ed0285595e02f8436a8cf10dc0768d1082e31bc40b84bf18de2156a458c6ef11612fae5f58bf10c6a33e2883d1072699190e1e68642a6fb114c86d937d28cd594e84f8290ac9343942e9562b9492288c19f8a408f532d645ce8a65195a2f54655962701aa1ea2230c34108c1538e4af86cea99f2dbc511843b16c50be64ad82f8a96b125442054558d2651525a7c4e1169d43ee5308c9f0876320a812cac7167230c4a748bb4994b33bc668843b14ed2fb621d8c4a96ef42043308bec95332d145be8a9921022dda534cca5197a10ec5344acf8dee538a554caa92c922b3a801c4c3097e0f427ffcc8d169613946434ff781fe37f2794d63121c10e66a789464872f0e5c1cc4acf9e523cc255ed0fb18652aa67ae962b1e55117e9bf840e872f0e5c22f847d1fed117e1cb94b51ffd0cc69a4954b06610e66a6783992006117c812433186660cc43009456860b2aa455e8ad1060a2b3ab27c19509b1593615f891f11dd10b620e842d19ed592623e84651e9d56b6ad68b70ac6f3c649498ed8a0bf417c49f46fd8dea1bec37e903e929315ec4a44ff788ce3fda48fc91f24cd58b64f78528aaeb3c7c73781a91bf94ede0e08cbaa75b0d0c1a78c0c9127161419688931acd1d163a28074a3574edcaba8b3a9f974d248d59067033e34a415a93ac9b9b01442a48fca9b7737346dd915b1b8d589632b865b1cc5588e933869f2a95587e5e28c2505fe31d2b0ec363058644baa03c015280d578ea489078990b44bc6ba8c84a89f18eca274bff97fe578c5454bff86922ffab0dc4c307d1585e24d9588ac2b2cfc62784e518a9584e5118a7109ca29dab04c2132c0f131427f55fb97ca0bf462955ef892e3f1aac9c6392b253a967528a4497b731045ed82fd15e535662a38d58abdb30cc57282fd17a5169e38485a6abd735d420e55e386962a6292dc2a301b250b4b424ff395ca0d2c5634ff1a59a36da748c7c5073d27b64f6936c9d133fcc7448ff11d2148b692d922d2761577e52f830314112c7e05788f991f22c7c5458301168557666458adb060630a2ae9c09d081d4f660fd93d8ab930d3c1a48bc2ab8f354c35e89ef24f157165c4824d17ed562e14b8d74aae30d141a58bf89f9300d48a746b587421ad468e485b90b61972699cd331f913b5e7828ed71d823ebc78353939e2255c478052a98a6a4e4c85650d7ab162b541a28abc9f97435c2b24fa99f963ea2750c2d325520b6266dc01107a922f607f88bc958b03d482d43938726336c56a833f15892cd659a8ea0a30f43ac8c390ccab772bbcadcca0b08762b9aadbcb59015e2992acfc2172b3d56b62598b6ca2971c7c8a543cfac660f3aad5d0db245d568e3ee929284af095c1484da19b5a3ebc6d055a18ba21b5407995dea027441480986baaacb5594744847b1f61566e2ed8568a7a73f8c17b43cfa3e20f3c9e9855505ed4ff698f93fd0f011dee98f877b10f956362e8958cab2718ec1ea4ee19dc23d52ac6c0f30521562e1a5833d1589562638089ef0c91561e0089676aaf33f8c1794811902212e244bce0f112e3ba2ab8c2671dad55be29885351fa955b60f886baaacb11dc23c8e90aabf2bbc2c98af2823f52949bf8121023e2f648e546198c323c42a18d43118794a0e1c2838306524a0ca7990410e020bbc83c555d9bf6099476b555ba8b60aea065c09701950f2e1e590e699eb0ea405e80488c3333d4780461386960d7a281c6190a06184aa98c5930e0e2bda718ce311c6d52ce142950e9dc33b841338f1ca5d738340d38e7e9d4354c4600834718d13a7e7508e9e9837147ca594b3198362cc49758c549d0b3d547428e06a4773b6491d8ec2aab3183c42c4c1b98362cc2957ccf116e213446754f578bce2214a8d4f47948e10ec61a4be182a62f8274acc39159212cc61f4e938b26315273ccf471cf211bc7ab4e8584d63c72429d5b5255d208641088529d073a147418e931f5e3a52a9ac34d2a6954fe74785e6aa77176c79655339946299421d8caeaa632cd45a1552f8ba254c2a94c8810f0506e638281b8aa430f141fb8528aa171e0c88244df8332137aa7fc30b038e1f8aa7ec9e509b522d622388b4a9eb0dc4a2d91e2a26f1bec89b54ed894212641f04b41aae22d02a10d4210b59538e811895ea0af0aa47fdc5c30ab523be82b88ef09023feaa70c445116934d638d8d34a9bb14e499486bd0b514f0e2f89294a003151c68b4ebb8e2219e24b5cebb2786)))) (q (q (ReplayFast.packedGroup 6 0xb5cb268d832b6e37f2923d24719e229dc5828be70e1a19843dd8934a48f082c1068a0ea22f314c6268bbb159a445ca32521998a631545dd8acd167e0c745fd5117a22e0b926e3c0ff1b8d4836857886114c547ae0648043276d4746994962ca3730124b4f44d3ac624404a5a9589280e134a07ac09301e9456ea0394a4a25715e4b0b9328959758c4ac446458c8a078a545d3b915152abe5578aca803300644e581e2a24b43941204f6b87b210ca5f8c65b23852dee3778bf0944b13845124b7996f22dbc2708b7a9c4f3e847cb8e2722b63daa827c9d3209d42f610691250205420626d89f309ae02848d3840c93cb1c042ad89e4a0ff272c1ca4ca5a3720b6257ac24507d12b1657a8b010876283a337d37f158a0532200d2ad080219bc33493289773011c6e94b8d86e23292484c909177124f649e8816938b2e344e24a4f8e1a293a74fc4ad1d3d031693d80c49ecb027c95d4eb986064202321c5cd0c85398638d944e84af1c24b0c40eb81d6095a145c1f705150a3e2c0828e97bf089c5ef4e4b844a392a490c92101b1267606c82a31339277606c82a313b9391e00d930a9c270c04ac74e118e0a541a6e5d1f71d71371630491ea86df0dbc7b2466186021982228c51108a1265e03f8996913b0dac44e4dc1a48e4862652c71323a12ee631e90bc9667088c7084a79844e384a447c479111d293e25a94fa880f14e42034a4385fa4d5a51cc393166628e429d83a9149e374c187824314860a92527c39327a9290e6a584f90b524dccab64a3987264f545838dd301020fa2513c3c72155140e42385029163597c28890e087270e4c06c8b330b4a1c54367895f116248a40f7859d136a1a3c34a817106a607c49128ea1144e0f647234a27854a5a8412183c505224d8cb07841c928f572447c44ef9b8a119c6e0439383b212f459980d9054a306c13a8a7907264dcc14083a720fe107405190cd066a114c67b920307ba2aa46c18dcb2d2a371c71c80ff2c250e4e06c8b33097a07641528a7906e6572c1c98419082e037c08f878307ae39821c9cc1b2b9612f459981d901b20a9453c920d0c920dcc256858b22560bec12382432b1a251c29d83d90752104c8fd94bf22725a0c4e882910e06033c0fb8337144e04cc1c98f1f177213bcaa88a42944f0b5c15383931e3e3a0c5138bb92a32293c27783112aa228e25dcce5717723292513cccf1cae289a4a3c1d9054a090cac696a11fce0f5c37886f70022006c27e9683128d44ae25682d91d425a8c6e990e1269200fc895946314625522a31cb7127c2566472b4b7196e2314c6758ced19e21c3c57b520d860e5a6c8bd4bb98a3a2bdca674a799836084c8a095f3031e1bb437890db122e29e49b99463074e107405c960f296200b4906806507c529e6afc969d1206090c7504a4f949e29cc50a908114f12e361818bb8954b2a945c643c7878e4e42b51c3a91ba538fe71f8f00a7c34f8478f5597a3f60ccc5944e61ad420b626f5ce87035a06ac6f54e579436119c4894df19be239842378e56aabb565c6d3512ba25655747805653a63e01449c7c0ff271d41fe06f84172b96025c8fb91ed0f0641fa7f3c247054a594c1f14fd784720a427b8d40503f648126e5cdcb1fae3dc49fe8fe6ad3f518c20e569d846a240ab4bc2432b1a0a92af8d4b30e01518e86680a31aea48bcaf8802d078e480a7cfc59d29953a1e7438f9f0352389a7d8d03d1f61344610989d896672ccc68893672d2e2ccca318d1126ce2c1c6e95697807e0fa2688c1d9097a4aacb4e85ad06a62ccc8b4937f1a22561c9b396972d3e0f5cb50c24707c55a7e3c182a4ad2f374c01f9696ad3b16b45999169060e5a6e6e9803f2a895a669ec82f4ad2f2cc4a858248a257312489582651c7f38fc792512ba2563b92b4acda71d864ff479056938afa532c8bb5691848e374a599c5ad0e2a5a4416c830710ea5a4c29d932b076e24ec599957aad275a4458382d8ad230b6418392ab10ea16b438a84bd0c925a4429d83b70b5624ec1b793289127224c380569190ea0b6425e85ad06a6114c18782a5048654a44779532aa5354a4ac64ccf99da29d421d8cceab833d1c1525545849254d611a82a486a71c541a9428f851e5242a31d1690b59516611a91f09cbb03fc6dc4e55848a518a43ec65510f91bf637786fc909b01f411d815d109938fe32a8f209bdf14ec1f44dc9a0960cda5bacfe313692cd637d8902966707b427f4b3187c64a141244a7b9bde39742378e5494a3130c91546e58dca0d7a521d61314f62944aa28a430c1e138427392a716e929ee5098abd1422285ca2c89fe9437372407f8e3e87272cc45998393166a1c2caa88a7b087628e450d4a7bab8229ec1a09535165d5a2e21884330de23492720ce4101fe372a521ca2914ee294c5218a8309c61f6a7a3d09f220a0a42501cf47187913be5088a031432281c50989ff02ae13ba49dc015008e24eab41d2f7123e0b5aa75d4eb167554665208a2314de283ca8c8a36944f289c09c8a1694731c2cab590810f76198451c4cf999fe111c67c545f878a17342184e478486156a37cc5190df2517a489c9131c8d59ee26196690869526e1db90e5293559de6538a6d0876330a9cec9a1086940ae50f8b5108762d2280fc4b30c6205549ce84909983138c6604eb39d6640ac237901eacbf) (q (ReplayFast.packedGroup 6 0x578a3cfc79f1b2542268b38bf9854616b407b88dd1e5e2fe48448e7ea5db008c15a936ea5bf22ac8974e579cae07fa966c95d146e4e2447952bb998e164c661528f8546557a6a0d5fd22a51cb66db8f5b1cfe3d0c7738f4d1dfa00cc3964bf99ebe3cec6db80531a812cbe5fc8b2f067a2cf25fcc34306922fe293dd4c72b9625e28c9c0e501d24bb48c9527389324cf2555c11715552f2e7bd807095570e34029946893e327c41eb415797962b740ab8aaaa4e3152411952479142260436552318b06464a90dd0a529be24ca749ce9318a1474e8c28290a3a30a8c46e91cb9a3e3c8a8dcd49124e234fa72cc5db1cb1445e7a985db1ea9423eabf8d1f0d2a4c9249bc9ef07a9135607191930816143c28f928e8143028426a8936a107115c16a4d2f9a5e41c2754c52d0bb63aa483a508180ce09227f3cc2916963ffc8cf4f8f8446019c01644419e463b6478b8f190bb611027c2cf5b1ec6120473f4e57aa5a4a32724d1151ed5385629e88629b930c2c6e446dd900e1b726e3c26b1b4d1036050840c9b8b49d499486c689ab135420746c78d8e1b0475882892c9136ee162917e813f027ca2d832b1f1d34ee37e84aa9533419454c4ce3a1aa01d260bd69326e52f969d68b55068a2caa5ddd13d05225634a91472f8a6e1cba5bbd13b212e2dda5c6c06925192df637a86ed29b92dc689e824896db0d2c1a48b7c95ab0c847c2948295972acc7af85331ec12ace297852d1ec51a6e91790cd04c21a6c26b4a9987fa14a2525c26b1c1528de90d8f5e922714ec99548bb835213b2415c1ff28b63d923d4c75b100e451491894648ec718ccaa0466783ca040a280d2cd1b9d134e3188ab283e7091c0f9437b8b3e1664a178b8c86e74df488341f98a620e720f9c1f901b20c3c183831306f607cc29c86c30d7a187c1528b072d420dcc4c8961723a107ce1bd81f906260c1c18782fb14720cec15e86c70d820d5c164836109fa13dc0f984ad097a090c15296a12c0a59b413a89ef07ae012c00d80df26de404c7f384d30a02199c39ad08f1ce1199e41580ff2801140652596291c1d134e35080d9299e54cc2d28cf70a52131c2f484d3015e29bc5248a370cce1eec0b444d39c16134c7248e151b1a13a498f8735104d134e6e28e0e86f707e41898c1b276a2c1c0fc85ad062628e416482bd2b96306c183830f01b212b425e8243054a5a841b9909f06f6450410983550de24cf4b028fe707ae15f49d8801d23710dee1dc8275067616b4ae58c1b0b160bec9b284d323b21e0c229841711de0decb09961516e205a43dd880716da339a269c3d70036007406f95ab19ed0dee795882b1d9a382407f850083f307e41f185e301b20dec1e4927512fd0dee189830703f216642d183e30bca178c14b8243054217548b480c906f61ea4b36876305920afca6591ab09a51ea693995c68ec723bca2a860189fa07cc565437b83f2168c1f4831322d20c1c2cc83e3077212b42f285e3052e0a842c582fb24ea571c1bd93b90c020b2415f94cb14ca2e7460780d52b6e1b6a300c3e32b8e168c1f49169019216641dc84ad01b20124300833b0d820d5c75881692b1217f43dd87b72102201c3d5860d255a455c5f2460d974a305c9008ce28c0345a41a982d7054e1ea21bdcc53189a2e2c5248acd1776445c8418b3f09e24ab406a9551054e04cc40682d71ab60d5c0c28bfa83f3586c93d91a107d212f41f183b9095a17942f1829704860a842ea82fb060e18040fc82cd05924dfc8fa91cb06f622ec54c966d0692134e6fe8dbb01fe4b7c78a437bacda4ee42ea837b0696149469d8f21043a134c2a48565106a20f43f884431226395c50d860d0ec60e44343877886f7360c79085250a92159441e87cd0fe20e742218dc71c7107e618391a10b420ee42f285e3052e0a8417d837b11762b5428c933503f12b5631488ef08ae114c16b88ad915a48e245dd24719e2339c19d94f12a6d0dee8d085e50bc60a5c150837b0a324cd493a85ff23a64d9434c954706710dee18385a10baa162c15486290a82155498582fb27721c241bf87bb100e0ee493a8d832b121a0c1bd8ad5065248e445d8b6da55a2db42728ce2a55b455ca328ab095ab2b54053912295ab40cc7908d1d1e29180693d91a107d212f41f183b9095a0a5c12182a10baa0bec3008133059a0b249bf91f515aa4dfc8e5966d077204cc84195870a320f5c21391d926a61494acc843d1e421fc42a4883d0ac92b5692692ac8c0349ec8d083e9097a16841f1829705420bec3008629257631546348c5d15aa2d14477863129c118062f285e30b16146499a935703f307e4165947883f323bc30296310c020b5c0fc9152a6af49d481c923923a54aee2d083e3077217942f1829705420aa431483c50aaa4aec985c8ef08ae114c16b81d326c94aee6298c4d18862e2c56692750e0a13c431894650b7a0dac16f88070d0620ba67ed15719f949eeb0d927a99cf33c4582946519cd49ee1f483e305420bec183927b059212f4950924d02664ed41dc84ad0bca13f410092ad1552491c38482570f7632c4574866117a94ab65549083989a314c5248acd02aa51941049082a4f74a849da830707d20f8c14b82a1097a4acc99a92a10b160bec8d0927b067648e422988ef2b6e40e48908168a073314c62a8a49189e40e459f527b8192) (ReplayFast.packedGroup 6 0x104c89c8dc924f61c0c5948f1b1d063c7c234921906f21eec3df87b70f4e1eac30691dd15622f745928b811766082ca014869842e21a41ec842490d3555c11383e3075224cc15a8d3f166d0cbe0df830706260c3c2808243052a057c25e8457095a0af417d80a7020a0cbc2c58419226a23bcb5087031b060ee44348272865f02f410b856b044e516c01684bd08ae12b419783b907b223bc6c1966d13090cbe05384ad2a5a0f8c0fa84151c92136489a8703065e360c7c2959105462d9c26b85db16f20d2462f44d7ab0a3ce2197c2a31e3e1104125897111a223c20afc2bd0546057c649956101c60cbca8885172b96097c429432f9926038caab8217065e47d4262891f09561bbc27e432faaae131421091351aea1bbc48f84aa82bf085c15e822705f60a8c0538105016e02f4a2d802d02be2ef40bf8f65065e106460d9135023a1c0cb268d831fcd0cbe1978f65044e02f405b802d009603dc48f84d711de360c78f8f23199623de3558c8c89af029c20a84d7226a1c0c847817f095a0a8c7f389d7267e23dc791415faa5a057c2624027841e009a280c5010fdd20ae5ff84b50dd32db4634834f168514060df830f06260c1c14a8243057a085c2808027057a140410b82a3044e041405d945b288e20ac5de8f6503260aec28883b70dd120ae113821728b6511ca68952c888303dc79184412591140615e82fb0a020a8c2d6882b154e12f422b8d831f0a09ac4e7cdf11c0a119c707482b9926038c0679561054616b425691d1097a214c12d950f04be0adc7e585170c92224c3818bd71e45140610b82bd020a541428089eb1a3e12f41ec89cf105659346c14aa7854616b48e84501aa0a041410b82bd13d62a9c25e83d9139e20ac15185ad057a03dc761850100a23c8ca8e8f148dd359343744aa7854616b446e8f2293fb0f4c25e83d693d7541410b82a30b5a474425e83e3139e506a0dfd165037e1fba470cdb502da39f2265d5cb0a7614549b9917e837f06fc14a82d7061e132c9af88e093c735d426e48e191c20d8a4ebd33f13ae409459383770f761ee442f885513c6230c36f94a893c72b8ca698b5293af0a8c56d8c89169630a4643820319ad238610b913b2aae44d43768d411dbe502a265c1bf052a0b5c18780b7017e0d8c2658551a25e1a7c8aa44cb860e0c4c1878295048606fc26582d7021a0414256833b05f61544b5084bd2ae623824c2c0f7130a0a8c74989d70f760ddca1b8bf293af0a8c4038ce70b262c046728ced04161ea2470c3b9017e029c89a88ef0e0621a447083eb04e60a8c74983790f761efc40387b519ce4abc2c992ad19c9238620d858b04e521a63c4878b100e1ef41bc8c4d255a314a2a8c0bf017a02dc0868105014e0cec262886917b223840bf8495017e029c89a88ef0e063f9a066c5510199261679794291b6d23864708e5690d323842d844cb85ae043408280bf06c610548988419017a02dc05384ad06760bec89a87030de210d4434822504964e3483c851f029e16c493984cb2b2225c61518b6712e223dc7c2497192e22d142718c6292e30de43db878f26b62ebc58e94ef154d23de2c984e716f1132e15188f111a23d6c74985db06f22c045d48beb19ca33a4666820b09952346b0a83790f761ee442f878704e2176c4688cee91e33d64151961506f21eec3dc885f0f0e09c44688b0519e251745f348d18b261aac5f1860319d921a620a91350dda02fc1b19131083202f405382fb0546454c0fa8b4f07b212f472b886911e223442c988f71eb523464fe89eb11a23ae44c248f789c2139c47b48f193c6275c478929712e12d3e05380bf06c61054898913502fe1c0c256833b23763f9c43b933f204a183ca698b4f1eb92d9e5b38cdf15fe312ca778b6a96cf13842738b6690ef2d4c6188c99252e328226acc2f16a2325c94b8c9e87a3147c84841bfa2ca135414a82d7061e0c1c0df83d126be1e7c1f4913b2aae085c89a84bd0dda3a748a985172bc51e7e1ec87ee80cb01940b143d1821a041415182d70fde12f41ec83d120ee0d540328163241e23bc374ccb3186e32bc5ce95cd181d0f4605383632a0a4b740b18bd9033e11544778cb3186e32b494b8b58837f135416b81bf07a2012489d9557042e1fbc5bb921b092a04c21e8c1bf09aa558437441bf89aa0b5c187831322ce029c19d91350fde1c0c378879f02fe50440df8ff5002248e41e890b72122145c1ea849511de3f9a1e8c3d1092a23bc636479f97b2127426244d5a2ca1352396c5db1a291356121829505ae0c3c18382fb17f25a84396935f06c60c5c89d955720660f9c25682a30b5a0cec17d80f7042e55846499135097a033c38186ed09aa454c26e95e30a1e147c1db845317ae3d6c3cf8bcb0e6e3d8c3cd8f951cfe21dc7a14bd780060a8c947943117ae082c1b283790f761efc3ad81eb02ee32f40c38139195932f65b0859316b91cb616b833b020a0434022941122da2f640a7804507ce0a8c2d69135097a1c0c37686f1076e341c295850f0a22424c99e84dd197a3d6c3968dd91b3621dc6ee472d9ef63e143964cbd895a0a8c07b928f197a3d247ac85db18b20de44a7820b0f761d6c0bb8033281234547bc4cbd8546364c2ed8cbd195e13846624d939e723b3c7728faf1e812fe616b908926be44ecaab8bf9042e44d4376915323fa))) (q (ReplayFast.packedGroup 6 0x89414290d31ace56f2346c26f223e05a2188c311140d140628e94cf17f62924057868c885b1c542d292590a02104c6ba83e313de392c21682852c6110b62d292590e2a140420983e313de105c051922903da41ac2168357230d140691281cf054a34f40e78501083a0f641d4922903e207bc912822504a63a1c01691559a3201a2743d22903da3a1a280d16923ee025ca8a80df0f0614041f14e8b8d2a583c866921926dd34f66a58d3c9d0f008c976934526dd34f60e793731bde14ec29c84f71bd61bb469e91d923b645547f38b0511e2275a69ed37309ee1c0c6f784f9042614ec0e785391836162c69e90e711e23a1c52c4d3d872e34f4743cc87191a2bdc5a541cf852a073a6f5d60f2b6127c624a89f0839f15f4a4891f7039e484c649857d04be4dfc8bb8247036d069e6f58e871c66069c74541cf852a083c2be91f7039e0d548bb5213a426020c29c857d2656042c14a921b84be35d490cc0132bcd354e92c8d530bf60a14b495213852a484c9cf853912a9484e611853926e649649958d53111209227b3c715097a3d9a8fec71100323a9a84bd0970b59474e7058ee504ca3c828e8c5a512be40fa2e9c5770ba506861ad81a0a35301041ef8084a30b14ec980516d867607446c1515985fa00821e6c5cd086a07c440983cc83d307a45604cc5a2b21c3c3848cc4a2b330f43838c40a18f479416c496f8e3e54fa1e6c5cd216e10d43c181f1079a431c4b743cd8b9a10c41e6945f098944e69d890cd24f61082896c5390b513ace2318eb2a187430c9638588a15300f408590a8a2330b540db9266a1a3022c01880ff1152507285fc2a3008a025c8d080c2a14302444545097a2d20322849d29b0f0125fe15180d912fd3f6e07f8fdaa11f44647ac5089a6c6025c20e507383ee07c40e5503d963a21da7e9d07114f247c2454c7d10e4a014c21488a9077d2eee2fc927280c344f4ac6806117753f162d0931505513ec6a3f913d05e52c3e88282f286030c04587415d82ba0bc27d5d0b505493e9e38c910a88d711ac7d88fd288d73e9c7e2846b1f553e9e81e84671f4d3406164824897df49ac0f943019a020c045f74ff597a256a20e4d3b1230a0722219c431051e10ca7f3c281049136866cf8da11b55377629b8616982f4f14a5349558582305a44cc57b1bb919462ed8f0e8bc3255486843458006164c38585b7068a1a2c2f08651113107a62db859303d121267498253055e1bec37b94c48bc31a2c3859243109221ac2f086550d65144e37b8513218534f61cb8a58949b293469e4fcb8cda13127cfc5ef272d3e5640c8cc89d77188c1898eba9f0b14e474f87569ef70c4c33e41b9986630b40dc8b389dbf44f49018ada9d57519c9a64e9f8af23aaa749c0230026094c4814e838a7a4e1a281c5030f95395e498913c9be3010402e83db0109377629d84130b55376629d92489b9309d46ba4d9b84860b52654c30919511cb6018852d01fe1cb26aac549263e414441a90728a4339b42908f02820708340814cdb875e0ec42868cda99bf4ec466f4d418c46131268cc237054933c61528ce7850e092266fd1970395335e98c83a299971b54ac685d11a3244f265ed27303fd318e11b824898a7365c3654c4d879e484a5fcc7190cf12fce0ef80fb036906861a881a08caf44b432d86571ec12fae0a5804897cf1bc45eec1f70326474a5ebc1b726dd2f2eabb85db14952dde36991e92c0120665bb88189767130c46293851395188693a82230c412ebeabf90d11a3d171e2e394be931f263c5224b818b32167c5ba4b79860e5012441c20b096618c418192fc905f130c33e46798cf2179c31b86390551206625e83c3110642fc21b41e18c621a24223921f100a201c40c882f03c242825bbc3c30de21bec25e928696db15ec9f14b6ba12e009a2c2c5850e012d9e8f495f0969f4e7c35d9398968b107c5a1cd752b512cdea609142964b1bc4984488786ce03544434b1d94be02bc5a94065893a0192582c2c922b12b6e942965704812a9e6398a55087631aa4fbc1ed09b925fe321897e93d70da41b28bb493af32244c2cc7908762962478ce9f1aa91e963d28bd291a31c542d294e290d355746c44441a84e3b0a197c07121aa4c5a013c313004e21a4164830b065e083c0a4814b12650cbe013829504860a7c43488d10882561c9bf91f5065e23c458383e305464594ab095cb13f923c615f82c90546104c29d91650fde0f64acb923a865f0afc16480f7233223c41974971817e047a478cd1f1f3e55fa468c869004e0b2415f82952276555c10b8c932372214a434c441017e047c01345858b0a097a220c441004e0b24187913b246a21a48d493672b0e0a8c95595612d1e0d4c4fe84ad07c6241a434c441052a44ec01382bf0592214c9bf9276888311043a4c2a30c1b45942d64441804e27dc18782bf0c1a0c2c0218217052a04145ec8e2510f6416ca8193d5016a45a4a2385b1177a44d426283e30de20edc9c8850f2126304c220460d8592009a280c74913f90cbeb36832f1d8601446d3432f9e2a50046d341bf88321b4a0afc0972365009e8b281bf057a14040af80bf004d057e0af87ee844f572c9b98dc882bf0a541218501037e0af41538227061e0c4c18382fb0546085c0af84bd0ad6115c197913b2ac221a4ae58c1b23ea3a7432483e3074e) (q (ReplayFast.packedGroup 6 0x49d4878503fa4ea40fa83cd27520f143e693a9332925b49d4496466ba4ea19aa6aed2751ab9438e93a94228a4749d42914f35a4ea3cd2868d27521f1432e93a91089fdb49d47f64eada4ea3ab281ad27520692f6693a8bd8911349d44444bbda4ea2ef24f7d27513dd0b7e93a82de8eaf49d43ab5061a4ea4c3a82fd27526513f1e93a8fc69ae749d46b94d0fa4ea343a69fd2751a7d359e93a8d66a0b749d4ab95045a4ea58ba804d2752a2d32f693a9630979349d4b10498da4ea58d22ffd2750bfd258e93a920e927b49d44c6492fa4ea4182433d27510cd21ee93a8962903b49d482d41ffa4ea07fa380d275201109e693a8c2914b2082440e87b70f1e08a406c82fd06062f2464582352a6a08f431e87191726078c484870101aa09e434e824d180d207612b8c8d103a0bf41818bc92136322a40ec257191a0ddc1a491691695187652c80af16950c9e0ab8c73184a2f148ac8ad684b749d465e412ba4ea06eca1d81c11779018e93a8097208a3f9c124938d04b6145c193861d0482018c0958193103a24f2095d38d0a2e047c82f812b05a1207693a90451fce025c12d94b3103a1d5c9c6850f04920c9c30e92851b96146e1f39386864f4e3428b809704b62074a59832706a20d5482f963f125e146c0f781fb10f5417e93a82412c6a043406f4c15aae2305419e8c4aa08b025c97a8fe704bd40866748cef18a24a5c5b74e4788fe391a80ac0af16a13fe69c384209ad7082c6b54fab8dea41123a1c0ff0066104c7d58f4525961d0a7d5c4131e8a4e9c7ae4f65a4ea4d0c7c28394840f081c5644027a4ea020c0134edb8c3e189c2944eb3aa424e7274bc9d303993a46942906d220936ee6dd83628867480c6ba84328ff710543fd4e8b8ca63a02723c47d1d01264e7e992848c4b49d4013461d861618f44c19539289608f4312861d202921ee93a9035048a090c0ff811124ae264c3e1881d2972025c28b850f0a3e2cccb1a80bb05d60bbc43d87011c8e1c545444e478d8a1c6c3144d5b9c1e3c941358f629a2753dc4654769854e5362333c20502fa1d9c3b4875b0e96199c0ba4ab195da2bbc5478a0b2a622bca557c657254a3c2a4a5c65512952a2e54592db15620bfc5664a8babf62c0a4e2d1611f1d161693a828f0b0924164318511249915d668993bc84ef15d413b489b871e022c9b54879938a2abc57e431186225544545481b80ba47923c9c53123ad1dd608b813c8d4f17e492646a38a7231f44be87568b7f125495f45738e1e50fa014c029003a052451e456f8caa4c5a133ce7f04ce39a2299c7931e5d0e96241853726250c7e3918e90809b14cc2f880330e5e0e9482186a70d461f143e787c70eaa013213bc38f01221dd206dc03b09061cba046c3a30f8e1ca43e588470c2a141c865404d9036226c101879b27de06149f585f1022e0884241803b071621e406d831f0ae61de40268d5b0a862412026c04d011a1c8a06dc63306d2054c08b822100760e2c3d787b30f5a1e9c42f81eb10664e54a2e80db0a86175c2b782770b7d2f860aa8be09ab7356c432945c88c73acc231848108d24082720c20725f11cbe39793da9b8f14c4932432f80a60cba6a9d0cd1aea2a0e6948ff8914f0e344534a29ac2628a42718a828f273b6c1338f1485cf0b9c3c94d47953e2b645728a8d191e2afa67ccd891b8e36da62cd35b1a8e09c2623c0b50376256c5ec4bfb8b6e09fa451c30911450dc61b8864710cd2d0602990d0965f14a44af93290da129064808a3688a3147c2284a1b8d92354a2f0c30b0bc107f60fe9230878f49d48f5401f803e0f1a03dd27500f5264e93a899293ab1c544504197832e4d82095c12b1ec915ae041856a81d7172c07541cf8546073a4aac043018623f60e0927511f922d60098e468d6b14b435a47e3a9765a62346c7e321fd197eaf791008a4f083c4ea44518a4e11421e3c011078d047e93a811e8a03417c9b642258e3658fa0f1c313285905a69b8865e803334f40e7857d044a16940f1939f0d7a00640b490b50526255200cc7150ce600647d5416982d234f40e782a5050a131438a85a524b215f41128e8b207d10b6a038cf68623080c1028207140d078e0b485a51a7a49642be82251d16078c75383111d59078e69e81690b4a15f411281e30dfa1312188c2850afa47dc90d41e3839e489438a81691d160a9492c82850e0105a638a8d3d24b2073c26181690dea5374360839282d348a40f781ed0402489438a8d3d097a130c2d29169039e15f412582250b1610b412e90cd22721e0c28081e306221a340b44311ac562d0421d8b2e83c74e7c9b7802308aa45a49bf90cd0afa09743c1960f244a1c542569259039e078c5a08b2f087645a487186090afa08941888b7514621d8c97e41e3a19a09740f1868d85f63f9c12e41e38c121e0c25681e3050a1c043158e4114361a3462c84691d2e10ec623468da62233e421d870f19ba2bf4a778b6883c7182425682250622187c29481e30c564c4445a4501a6de008c22a937f219a15f412e87832c1e16940e7824b0b161b3c19d8bfb05f61a320b4c51d299e14040b487b70f721eac3c3914d04e202bc520468d8d1a461a909d59124263a042348f4ea427119c2408e76a30f140418891779d0e03fc88fce0f1c12119c7024e879bb636525fdd36f00464dfc2be825d24b2) (ReplayFast.packedGroup 6 0x82c1bf87bb10be58341c891650b6a2eb41518ba90726164c3094393853e0a545c543918722206414a8ba087230a545d24171897a48820add18d0ab62cba098c15b0262459406c89b91195056e6a5815b026219cc0b88e8322ea131400980150c3e0b2c09883ad22ca036438a84fd03da07bc0f8839124ee0e4c2ce84131a7649ec97d43938e2a247493a86d08723126c24a8b2f20d627bc407898116fa10820b8c3d90262056c160916922ca0b2c1c981711aa60e421c9d165075a04c430f815b051f48a40f8947b051b0364152899126f1056e09883ad22d21c548b2815b0d7e1b241468393245213dc0f7924b0c3e0b1414782490d92108430f871509ee543435f916501b251ec87285290afe54d47b3428f81b2105406f8249051e1a3e89b82f4872704c4741839289df0a2415243938262352c0ad828d0d9251ec3118d4107123fd2147d0e5224a14a44c88588851b04c4146924b1a950a360ad8d4b049204c41c9828f051a4fec00980a31ed645d21c9c71502621afc87286c9075a45948b48bc921d63fe41c8c3a920d210820b8c1310e2a006492584f682b7056c098871524a213da0adc131075a459406c947b0e2a0a9414482391792257c44486d082630eb48b2947b0e2a13f40f8813108261b4c36593af06ae43340ad93bb1a2657420adc13108264ebc8b4815b0e2a13f40f88171086e491c9bf92128263056c38a84fd03da41ac0f881ef02e20eb427b924922ca45a4a3d8391008e456c4319567029a1084689950d07263dac1ec81310b3a41bc347911f0c2e1d0c277468f8d1e1a447dd8fb509de2d0471946918c2e447a347c4670d1e28c447c89c91e96138c21d865519b91a3e7d98e2f09de2d047dc439182e2484c0adc39102b511565708ad9087628220adc71502b613dc2098d1b0d22115425e84952d160eb443184970eca168c924801908321674363868f1bcd0e4638a815b0b46104c68d81710d2213dc22a84952d1612f48b491650ea640ac27183908ea71c540ad84f70826346c3488455097a1254b4583ad10c6125c3b285a3249200642ce86c70d1e39ea3a1cfc116823eda348c71502b6168c2098d1b09ee0eb400a9055097a13f40f88f6b10821bec1ec954b024a0b5c92480190b3a1a44363c6c71b411a4638a84f707b213f40f884131ed6168c1d6924900321a3c73a8e731cd23ebc6e28e668d1f10640b8868f1c121204707468f82e2104c34784811e7e2d0479b468f9ec21d0c79e415b875a459406c871511421b2c9d786910d1e51546b9801502b6415425e955488c739e4231959d1d01185e58f8a308b9f379c1348e688b934ce46c4417182e217248778eba8b9305c428ed16501b20a7475d4391a05602bc52d41718e2a13f40f884f71a263a6c1d6916501b245a4a3d86a10b92167420984191a360a940b8878306ae4a0c2e7852924920e4402392f705922a2c28e8f071e12132478643918bd20a943c1827509fa07c427b8391197a533c144908f0c2e3a0470781a91eb9185e819852f0c2e213c42b88510e4a414439f872913ae0f646d0931f25323b1a1c8d03307221d4c7ac8e7d1c1606a445d882726623d2a3a9ce631d010e463fa83911d023d147a7896d1eb90e463fa90330a5e185c427885710a21f443a9873f104a1ca48868e77072239d473489431cf50e461c887250a5e23fc08c8ee31b662fa494c804b11a23cda3face0f0a5e185c42787f51bce380c70492f11c09398e80e8e63205a25b481352838b3a459400c826107be4fda2e4c71509fa07c468983ad22ca0364a3d86d30d962be41ab8691234a09842e480a3084149de692947ca34b173c1524e779e9206a473b510d89da39ec7ae910d1e913f5e19493d89d370eb438a84fd03de3f5c38a84fd03de0eb48b28e9a9faf1b2c877869113693a6e06c859d16e923462e7878313f9173e2e78fd682e30eb48b280d928f61c5436988d1234a05c415284fd047207c474d8fd71be200626e1c2a5060e3dc2255d3f704910eb62d2853d21de3aec8b285a50a7a51ec38a86cb13f60a9427e81ef09ee4ebc87788a1074e14348b484c5075a480c25592871ae6501c21043ada8f6169429e91650e2a1b2c4fd82a509fa07c46e193af21de0eb41d3850d22d24a0c93b93791ee23fd2943c9810036008c1e98d730955370e8b483ad0b4a14f436982c30e2a1b2c34a90ef074e143ca3d916522b60b24629937f04c2468c7fa44ef89de370a941c0d9280e037c85583d2a4ef1a54a3990cd00361e0c1e9527593021082939c3cd24de5212932c6c9230d0ece1ef83b2a4b339f401d8f2ca46328845ab843b16b9474693a91d09ecf49d47b34c47a4ea311a597d275165d1a8e93a86a2a43749d4aad4bbba4ea2eea60bd275182d293693a8a4ca43349d49e6497fa4ea25fa907d2752ce13e1693a8f84a3d749d49414971a4ea25c2665d27519952d9e93a8b66926f49d449b51b9a4ea46e2363d2750d8d027e93a809ea25749d48955187a4ea4e02876d27521d9100693a84008cdf49d433749e5a4ea2792449d27511253ca693a8f28a2c349d4b30465fa4ea197a567d275159d210693a8840997749d465d5159a4ea5622880d275220144e693a945a8a4f49d42934b7da4ea2df27b4d2751ed1442693a933ca0ef49d483b4583a4ea160a87fd27528413ac693a8eb0a1e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1634a4081f103da4ee41bf87b70f1e1efc3f387c106ca12f447388eb0772164414b8b190b7a218435b93c9015202b4114824b049a0fac05294b102264c1c591863302a608ac41887330e5613340c64591897a1634a4081ef1fc207b438f8b3b02e24ee4170870d151e0c0c1bf87b70f1e1eec3d3881916ae288447485908e4312f42c6948103de3f840f6871f167605c49dc82e10e1a2a3c181837f0f6e1e3c3dd87a710322d5c51088e900d6164614b83e916321adc125824d165a16444fd853b1f5516461708339066e0a9c1728b231a964b922c6c58d02e30b841518b5d151e192c25e81712d1e1c845b08b85167509e64e685990b3e146413c8ea685c32d7c1708b470986591a2c6c81924610b865af831316be2d745a384c3151e2c7c59d871b11ce23ac33e88d91a6a2d6c59182fd2ca21eec40387a723ba188c5b085ad05c212c45ac42e19f9a0b848ab8fcf0a8e17cc2c8858d23892e165a3820b16be0c0cab587bb10be2d6430784b51d72180c5ad8b23097a0c1c7854b1f9a8a2d1a58dc0af14b12bde1498d749547119c9bd4a2f99f633cc2708ce4932358fc75691250491146e84e840a87cb0f9429e851a81eb017c07a463b8dea18ec49b443980ae10e24c0d3f7081e479402b895492eb0a8c06c90aa92330a8c06c8fab06dd245616a83551acd241623384691d0104269fb803d1476505c084892e91ff274c83048fd812e47b2468d0591da1232e8f390749177126c8ac48a984920a5c89248a1a7624de2293c1050a4d227e935936703a1227615180d912f9222e683857e836709d40d9899082d30a14a794003800605a2026c0030099078600181e0910f000c44348898006227242bc0031c2121460018d70908b000c9214833800647223b0c0030ec11dc600187708ee7000c3b941eb800607aa399c0030e651dbe001876e8dd7000c375483180062112416c00310651b7600188308d47000c41646378d8a1afc695461b9eb611fc73f45fd97be468a289c71118a5117e1ef95c2881f01648f24409ac8e15ec22f83dd29921c7cb1c840f0811117e151918503e615ec22483e30492019c22f82971f4d117e15191850af60f8c0f985e325420a842f283e90892117c8d084bd06c60b548bd832522b1117e8c283e325420a841f4924d234215ec1b1922f08bd103e91291a109ee12f4a15836286e7178c2cf82a301b215ec75889cb0d8240fc876829706e61804942840f09b607b48bc440f8af60a8c207801300360edc49b81f304920f74b2343739d6215ec1b985fd220e10dc0fb906b2ba50dce15180d90af6167c360903f2c720dca224c53912e9086e15180d90c6e0c4c10d861b0b3209e635e86a284370c4c15180d9043631f42cd922b019108feb2a907c8437468410d86370a721c64334905f0b5e105c42882a924d60a8c06c8313089208fc2c586a3052e0a8442b8245166212fca0392bf27da030c68f85132012080434184ad0c12029c08f827884370a8c38c86370a720c4c06c866920be16bc20b885105521a8c14b82a123ee215c2248559290a005402195130a261b74898821b0cf20b4236ec6370a720a8c06c885105421c64334905f24d60c4c2d78449048a0a5c20b86a310ae2cc40608d1f008600542c584bf0d0612b430480a708b60c4413cd1bb04f243747ff42799e1a57b413c86b922e621c45da8c2b0dba30b2289c1ef22f1112618982a301b21c6431b866920be1a8c15482491f8a144c224485785520a8c06c823d23e209247e2851324e64d2a428c6370cd2213e2fb82de8cf341dc1b146378bc618dc14b87190546090c8858679102d18de31b83131b2d18de15182df0c6e18e415480c9109e19f4124907d09864fda427c66d2455209e1ec9174835714c40b5847f0356222a412c5390d8616744f78528903f52fc3ab92f28feb06549df47658a620e8a3a9c05900ae23f2062c10b01891d0e0e3811e8a6f0f64482408d8a6e023239cc4bf0e36227a363d1a1019113ae40f84ea85cf0b9c43046918d16553a338c5570ce11a1e04588a88c2727ec842457fa4060a922afc2970481157630488b889e32e4cafb84f08a37146c1f244f189e2157c2ae8391145e08345d5870d0c2613c45c9837f0f76217c403875b154617545d08819174a12cc44194652c1a4514297905d2639157600186870b160e445c984f10aba28bc1068bab0e1a184c1bf87b90f0e1edc3dd8aa306ca035c5ce91a10afe2c6c5d680af15ee09c4b238ba7049612f4a158ba5170a0554a66468787222e4c2788a2f041a2eac386861306fe1eec4038aa313f62e748d0857f16362eb40579297174e45e4b2381ed097a136ca618ba48c2713c45d58aa30606157a278c4f107220a922bfcb93175604c46a584ad097a1ea45d244f1975215fc2788ba08aff0e4421d8a2e8abf0a845c5455d86960d245d69169163513c63908391145e0c3cb0181d916360d745d69531174e47645ce43ad810633d21c9c02d089e27ca1c8c295072251445c9439185462ea45d58b930722157c2ae839305462ea43878aa304160c0c1bf87bb122a246407b821722ca2eb489a84f90de212b425e8ba509e21ea41d683d90b6a341c5d043ad84160c0c1bf87bb100e1d6c3db8365096618c44418155228a5194416860b277a014c343873887232e4c551839317560c0c1518ba90e1e) (ReplayFast.packedGroup 6 0x1f0449a4a25897e48aa510c03b2819069e12381a693ef1c343848d028b9f173c73f49e1a876072a450c9f722f113664f084d884ef02d44ad9076825b04b4a4c4163808a058c51082771142459c51281fb29a207bc1858307097a205c60b4a25914209dc5108163008a414c9318511060e289451483c705ad28a615f82bb0426477a512c213031d22860858a21008a414c31242779442011482982470c4a2884022816304ee07ec1c081c524c6143c1aa91a109fa1bc44504a2182c64684510804524c6414c0b182d90382144451293f9244a13f437786ed0de2482c6e18ea0944b042c0b180b5021a2884185804520a60b640dd943b206a0922510c163008a071c0e2827703f6498c69690530a220d5416a913905760b54175824882c7011406580c9021a459c25e922509fa4594376905314425044a8292dd0a464b940b14a21821618946e949798de24de2482c9052052120475748e9acfa4b123bfcd312c6d09de87181c51975087e10f82768cef0f648a488e90cee3d341ec877e91d30f6424a8cda91731894124467787b2459c1d783b10efe34b4286801107aa12547028daf1e9603fc2ed8c7305462952052d6470149098e2d695cb183652aa052c7ef014a13dcafb871525e628e2052c0a5048e098a253cf0326463c3a131c7ef214e029403580d92c8e0a94040807d048a13dcafb84f927aa1c0c37786ed0de21c540f781f10ee250141b18291169e3a4c9b98a890a7627a44f984a7072e2a2c6fd8f0d1e16239cb0a95ad01f6489a052cdef07ce0fa4b2390a70fde0a9405285c702625652052c7ef1132429c152878301b219dc13184f709f24f5493586ef0dda1c540f681f10b5a4dccae5836312f202941d48f470672552c8c446778fde226485382a50f06352c2d693732b96306c97988e91cc23d1a131c7ef11321e0c06c8a390e36098c45c867713de15f47a349bd8e2a16b224fd105093e3a4245ec8bd137a3dfc70b8f79168236f24decf5d1c123f6c6d948bd9cbe378480b88bd20151be62f185e503e6104c29d80d9137a1be447449bd937a0d8c15e917922ba23a24e6d0230dfa42324dfc841197a4c324dec9bd16520ff447449bd848e07cc20c93e110d23fdc47348eba7c221a407f88e691d307cc46c917903da104cb2383d90b3646842f2853b01b214a447486f504863f12474d22522a6439419b8b292475239eb098a2909ce289246cc1f3244a57dc20c83a90a76306c9b991fb297e4bcc51c82a504860a3448181f703e200a48a947fb887633423f0c0450ff51f568bf86788f3302dc04b809323491dc6a03906912051d8619283628e571d0c723463586d20d941b38bb089a7134c55c863516151c8e20f80a88e43528483746db8bca0dca366d2c508521f843ea466786ae1b32300c039006a36222c8c2a924f21022293c415008a0264033855904464454063852713a604348c98295166509660d380a883372ca40cd8d430a5209648c1458da3e208f47e944cda0e20f5c2aa8b0e86b3463c1ac82b504a60fb6a588fe6860b0554a3b423b860a2b320aec23b02b90e565528a9b15390b860c2824d07d9063635085d50b5a164c0548ac922861ee43c3834f031a282c0648ab1015e10ec1388e4515ce0a94125836301e6174491c95a9240a46bc730942a836b091c312418d8b2602a4564834f02e2450c3dc88550d72085c574860f15e205042618ad682e3139c57440adad1202b405482a1052e05c40da818d1882139c61b41b59962139c66341718e3e13f40f680a90406175449082a3091606d4170818d02e2162c4dc93ae85c31bdc06480a9148e30dc05784e3027230ec8358d1b08ae546c833833926fe57146f441b58e3e13f40f682030546122c2f3858b02e2063461b84e3187641ac3498cbd26f9063610181550e1a0c0c75c92f90aea328c27887bf034a4a220b8cca714da32c461f8b9f01ae138c05783490db632fc62c8c11049650aa056c5d51242122c05485c5015a05c4afb8cb109c6139c38f84fd2c7232fc663888503da07bc8358693170218020b8c171015a109c054820305461754150818d137e26f45368c3f015e0d241bb87bf0ed61d340da817d17e6060c0c0813710da01b439187e9087906362e285d512425a1c189967b0af62eca0b8c0ad01520a8414b82fb0b8a175449082a302e22504b43827925662f6c56d818d148e30dc2588139015e0d3c96a8666831b0bf41a6914317aa28d43df8139015e550a0b8c2fb040605542ea8921054605c461f8a6d173e0d9406a80af069206340bf8187030a32fc60882af28d61a7c19c8c85198e10cc22291430e120ee43dd9147100e05cc24641718b8a1c64b43909b0c7a0e5433f92b31f0902b638f80a9015a0c0c0b881550542192c4a08203110a0a5c83d8b8906d603541708761100e51941dc963885c3061c0c28c3b17ee0abc897418da3621dc20b8c2a30542291a056c0a92c7205541dc9465101a1f043af8e4111ca0a8461b40a9815a2cec54782e101522d6c75c8b58815b3414056830f05c202a45ad86310e1642d4149835116322cb42db80d5049a09f43cc835d06d620c43458b60815b0a845ae40a9968e59940b882e116764ee43868a8f06060dfc3dd875b0e4202a4a368b231ad612d45ac40a982e2288440c8b5701ae2cec1708a8f06061c3439090bd014e)) (q (ReplayFast.packedGroup 6 0xd74adf449f85422b2432c8af10e1a0a8c505820d0c922b9cb22858b15ae20648d080a9093e0d2489146498546282c564820d0cb22bc433283b105f64be43db878f015a035c213870d0baa0a5c8d08aa1048e192405480c9215e092c51b8853015e489c0288bbf26ea20f439f82c9206601ca332c2a31416035c2138ac90cb22bc438685d515ae0a5c55091a1015202bc1a495db228e1eec3db806b100e1e3c1f483e3215e12b425e83b9220a2bac124863122ae0bec0f9866525724c0a32cd5f715ad124626180a486b303dc56485d52b72176c56b8491015248fc3dc87870d1a092c1ac8af109860a94b4b958d051e2bd21acc5d501ee0d62248c0f70baa2b5c5288af106b323ec57785db15ae03dcadd881915d618c43258ac91542480c2e880f307720f1432c8235122654a4b02824b0922193c91f88d505f602a41ac8af28923067c3dd87b9100e1e1c248814f0d1a07fc10980a88d1b0d2405782708923332424846598c9646bc564820d25f21eec40380f7155a2a8414b8ad72b76480caff83b915d63e548ab464994162a8435b8ae687631c7c1508297051e02b4b2381630bce4bfc4fd85c10762186442991af289609721d8c3b1008e02b438f9647051e0a8497f81630c9218145b346498baa2484ad491af11b618168d0937e876302b438f96470bce17042d9828f05420a5c69682490452058cb2282a307620edc0098e99146e214c1d795a906762bc45058aa11592196490690992bb50ec6056871f2c8e179c2e0828f052e34b40b183b10baa14ac29e82d905aa1814a418a3711e60ebc4ae854701fe46f2302c2d529060ebcad48c4915e10ec605692ff052e0ec49428067054219dc2ea89212c8a1c7c4b796331d2213342f392230c0a22944be8d4b07561a348bd43b184920104b39428fabee0a3a1d7c8f32b5205ac2e7428f851e12fc1d88015075e144486d844d2b86484c636428f889a19f2056c0ad051e179429d85d51242192413c85af29ae15e41db8011008222a2324c313015b02b414791490bca14ec36c8717127616bc95092b320be0c1c324493b85460a5c29d83b7002647d400a926326ce090c15085d5124217942f18599159e440449d9479113d24ee34a920b093e37f424f89cf2b5d22f67928fdb1bf9227e183893a8e2f0a3c14b853b076e004c8fa926326ce1b6415080ad0bca178c5e482c10c52227c38b80a9235655d236cc28f015a17942f186d91792446c29d83b7194a010493c86bd21ca092236cc0ad26ce0b622adc5e305be156c74f40ad851e452405692b3254214ec2ea8921080a46fc16f83b70082092418383130c9319242abc4bd014902b614782a10baa24848a484050a7646fc16f86d90bca178c2cc86c9207e272c9b383b724c600540178041220202b433b80a4815b0a8c2ea8361117a127c4e78cab015a2ba224fc0a9015e56dc5058a4714da3ae45334405854614ec8df82df0bca178c1508297080a43b4a4d4405848a155c29d91bf265a10149b383e7076e0044120899105da49946cd44058a7616bc36c91bf0cee4a1424f8067080a10d46a781f703e227849724b2d870248e2147c53b075e0a3c0524913a13e4812147c5ad0a760a3c26183ae851f14ec1d7828f0e92036429d92ab1d3e21d4a5683b3244a55147b3428f8e9214ec43a8913051d2c8e04b9514963f008c04b89028c6f308c31b4a9d9e1611e47364753807a23f49d2875315390e1e29883869533572c9b98a98963315f49f3825c95ff10ec57f4b0f8426433a585c20d04122b4a56dc3030cba2bcc3078ae893ef0df489489f69573139c2728cac9563139c8ea46858e361a12552c6f505860bd24e2d5651e1526ae31c8ffa8c0311cc47b43cd8c0236a40188dfe853b1c4414e8d2a81e303c421783cd07a9229629e85fb11391ff66ff80371ce11fde3c787ab05c11b6e6468c2916964a5c64346d98af616bc36d85aa891b055422387fd091918ee8f889c50db114d601a853525dd1886388913d0c761884b1e44338e121fdca73408583e258ea03dc07b010a0f7c052407b810a020c03d83a708660f7c9ea80c8886702141ef824700f614f433e8b83074e0f6c04188530866591cb3b477fa992214a03dc8a51bfa26ac042807b205e3c8c790804107b6020c54e8d310efe176cb464a9d861643a404b81bb03822f7c0168e2505062072452cf23014e3c8454e8247010a0f6c29685db10a61864948865b0a8e158441a9051048a3b0c45293371b923c6254ec08507be3c724d5c24700822a7416c853d1356414a54ec08507be3422547c5a3076d26ae0988ca4810b091c042925305b1021602092532d2201041d88085017e2602042c041076226ac547840f0082021402b8a9d042607fa54ec041076226ac9fb81930082415428782612b6926ae18589ab246d2a3e02095e51e45292e3cd905105ba4eac0069270946b3c8446cca4b1ebd10e602e84388ecb195404646f98ee61e5413e466fa40651ec15245538aa6174a1c3cd7d23821d9214dca9d146a2a3c46c91a103e6011c9bf9185290a0a6c14b91f50df10a6eac3829b070e19ba54eca3503e60f640524a9bad2e5702547ca3526ce07ca51ac2a30b5a25c404182cd16d528a67908ed91e2e3c643668da690cb0bf451943a580760e92397c0390e5d070e0de81c303fd1996386866510ca) (q (ReplayFast.packedGroup 6 0x2bc479e407380e61d54002846d15de3d22039cafd00761d5409e8113001a1dd495f85bf091601cc77d8af31de101ce57e8755007604f408992bf25f601cc0068133048e0b1458f824523e21b9c59d84c115192cee85a88f8963f4afc24585bf1e1e2bcc7824afd8eaa001423c8aef1ea123f608588fc80e700ec3aa813d001a001423c874115fa01cc6d84afd80761d5409e8113001a001423687750e822bf401d80731b6a36bc29892bf0b7e122c5788daa95fb11b4241803b1dfe2bf40398dde95fb00ec22b848b092a01cc6f28dd715e714c4578c54707821c943e291b695df11fc00248d7a3e22bbc17b88d709892bbe31e84c495db00d48564aeb81de43a21ccc20b07324be2513d5d901062a2c17d8a2715d61754562843b199e0c0c6214a27848a020404180d9124e52c451393d70df61bc41ee944905ed2bae53a8a0f06062922574c29709e10d36618834d16a52b9e25a8c8c95af2a2416c48919a4e46ba275c1190992224427541f3844e07ca567d2bf21052a4602b80590036042c4aa494d95222cf45b48eb916c90eb68888b28844f0a7c041874922ca0a8c24892f3044e49ac1f180b7017a1454ae58acf075a22e44528295020a04344a643ad8e924594151849125e6089c56780bf06c602f46e94227a2ca0a8cae5808315ce089c3a49165054612449798515159e0eb2180c4e309ce0c021d6c3a9053e020c89d8ad706c6083c903856b13c1089e0418749053e44ec8b282a30a2a073c574853b0b52089c45783ac95d3020c8b282a32b962b9e1f180830aae085c74e4ad7a46a374a228c3a908a25552568c4c10cf909660e88258959f020c31291650a720a8c335c2cb0616572c60d866b0c5124ce18594e2875b020c89d83631afe0b0c15a83ad042e24ca484cc9d060630ba34ec35513060abca5e823d206e1a7448444618d161182564ceb328f92b0686780ef23bd2af690195dc95730e0c152467f939619fa49ec187111123fe07786e68d5f03f443f467586063c2a2d8c91d059627520ebd14303ae1342269c3d9074e3fec2944315808a2c8c70f833885f3058c1f1423b81b223fa077d3d523422ae40e0922509fa1bc40778093012e4de2077c043057e071c0e080ef0cea13f481b86f10dde1c0c9128149059a2ae48b484c50b6212b418581bb02660beca1d812b127a40d400f82f91582058c20a88b1054a09d44e381ff029e0c5486b8abd09a608ec1bc87bb10be1abca548ac48d5f2bf4588843b142d08ee5668ad109c208ea18ac57515ae2b9c18a860f15922b3c7ae86af1ec50c566308c5b17820c546004ae798a2292456dc43b18852b5e5298bed18cd2b3e7ee8fdf1ee637442148d7695933fac80e901108523052560c67501de07040e3830b0376052449e812b25452ae60858979859a189233ac675038213f22d8c0ef038e06ec0e085b10cea13f22d8c36d098a2fbc8b492370b590db6151821b17de1312077c0ef016a02e48d0922512f103be0e3830b0376070402185b1287607fc5ec80ef23420db24bcc1c100860f1c9fc81fb12f213f2556c9f517f12a8697a82d6916322c4b274a67a53a43549604a0b81fe50224bed1a1165125d66df8f9b1f0e3e843668f98872f0e5c8cc8462860b12c418245858b8a25d204dc09b0b09229e3768faa80530054014456f8a5e15ba31fc21d114d160e14091ea8143160c05044518c7e1142483c013163d1ff698c87fc840f080c103409f83ee027a00fc01d003d1ea6ac18906896712cc3d4495789863d9a45ac025116924ee2ce91d0924314c49a041e189c20782489ccdf039124468dc81fe91f7147c89548f580623f6a45fc2af1f6122a604e9218914b0174840485d83f62eea04fc1ed013d213e51888790876272238bc0d719991b6615782f08ccb0d8c19282d48cbb483cac345c78b8e240a32cd2f3276a17d62fa884e8ca3100415180d90a724acc2d78f8525e9192615180d90eae41fa24fc6511e2111be21a86f7227d0a665e4807683d349bc5b841dd81522ae46608cb2831b450c1a6919d11e905c623782fb03d242d41ac80a9031a589c0ee849f141605c45778af30e0e164c057915106a22b020f4c1dd093e0d643248af2831b0d640ee8af3093e2bbc0c681dd02e211bc17d849f15de2bcc38390b505320d440f48aa082e30774579835902e202a2237c1dd15e60d64237849f0c930634577446f95ae35141ac80a9093e2bbc0ee8af30e0e2bc457484e70c1e11bc3248aeb1992484442e88550cb20cec90a465983b211ba324d66515ad11be1ac80a903ba2ba45798af10c1e139c24f8aef1592164c4ab435986b24894564435995ae127c57781dd15e61c1c1ba846f1416235421d87bb15ce217c40c8a5115d633245788ae90c6252a41ac8ada88df0774579834b093e2b5c5779451052a2a84ae68ac1032611bc1aa923488df2ba4578837503ba2bcc24f8aef117e02ec05a8bd912b616c426991af1992536c9ac41d5a2e2075448841dd95ae1c5489a92251592127c5779169015248fc3df876b0f76217c4038349040e1924578870f141602bcadd8f9510322bac574863106b2197432c949502fa0774237848e8cb3120423381af03ba123a324d1690c922b0434a87110c46124436546498922188c4ea8aed015251445058185093e2bbc57484e30c922b2438794948c93) (ReplayFast.packedGroup 6 0xca447391770622360c39a43298652378472f90171682402a194cdb31eba382447a8ecc832f124422c411d8f420be4037918504560a8c38e964b0bc617941508247023a007400a80d9032e4fb42279160832f065c4758b291bf904763d082f9048e01bc151871d2c96116414d822b0bc61794150830728f20b5c48f811d11d637f44e78d8285f301bc2f185e50626461a115c06f05461c7417c82cb0676116429d82970486178c2f282a101b20bec2c5822b049615f483d91f504ba0ca44e6801300460b7c4e584b3265a476c188910124261cd627890390e6a0ddc3db87b90f1e1e1c35b868d16c512ce29d8a8f00dd08ae38e806f05460a843d08311060e0c4c596936505f20b2c259833b08b214ec14b82430bc6179412380d905f6162c056859b139a26fc74384f120721cd41bb80d50f7e1d344368a932b5a08aa3d0c06f0e63168c05642f988b20be403744b38676116403782a30e3a592c29d82430bc6179415080d905f6162c259927f0b46166c5968313137e0c4439880ff24261cd6473903914e245c453b47318622273c81c912106ed12ce22c83a90159116603782a30e3a592c29d82430bc6179415082470baa0bec2c583112292415443185a30b36004c00a802f1d32591c27e84b303da347c3959365165a454c34c8313099611643418e87139e40f475280ff2ab22982395c86923a622f429244cf83ae133c26491708e3b4684037466b81be28ea1e1c3c32d1501be0379165048e19ac3124353958e2cdc55f406f80de1c74098947b06a61b2491481ed03e20b0486f8deb0c3e14e4146471d86a619ae29c866a8cc3242c9ea9141227e4f4483984c50dde116421a954c86a701bc1a98131244a14eca5f937308321984395871d0cea01bc1a98131244a306c29d937323f6454c0fb828c8e570d4c03781310cc2489429d94bf26e61064395873113ae4764265473180de0d4c91281310832104c29d9373297e306c330872b20aa00549098459226248e444f472ba44a1c7683993788cc314ec14d886286a70c3c03786610b4a091c00c81f306a61b6cb4b81f313ad0d4e91481f11a9645a438a937f0592047c189893306a613144078cf68db71cd472396291eb9198615286610de21bdc14291410e3a551c8a94661854a090c33081f306261b6c395871d05924d9474989d709ee13f447784c503e2125c5b393788e3b19840f983130e391cae37686db054a19840f9831318361cac38e82c913ae23c447784f528ae096c14191528e3b347c38e472b86c62ca438ec9d7205643ec90484e70c1e3fa236dc2a50486091c33095cb03e60c4c06c806f042619b46f58291138e3664a889073082e275c4b586db21f6482430790191bc640343668f908db71cac39a46618cc2084c12196050cdb0d545604661862607cc33084c500de476426582a524061254554466180de091c69e969680df198429c85ad00de0d4c8b4853b03e60c3c18987a880df198429d81f30db601bc36b85d1154d01be33085ad00de1b6c29c853b03e60c3c758866d0592131424d8497111623bc4eb46db8cc214e40da4675814a130c51c46618b5a21d4995871522ca489427e81f1051915fe81f84c48997187436d44b38ce643e217cc1f326ce168c14d426d80ba24da115cbe1129d046e265836280df591c4de84f6804331b408d826d244a30dc01084c31a6a3c2c5ea82fd02e100869128cb102e200840378c6d14ca32bc21d8ca3103232ac61b8303045509b6010806f18da2994657843b1946206465582fb061e0c4c0b88c37196208ae1cc83b90afd046e63695f7004201bc6368a65195e10ec7ca8ca280df0084636806f07620a8408d84ad04560fa43798939019256dc4488dfa823731b40b882a1186e01bc08d8cab127212f433a8cb084570ec425683e907c201f47478cc909225a1208dc02114ca083403783b118da26c408d8cb1052e078c92d817104f232cc95982571eca1eec31e875b17aa2cc40358d6a8237046c181817082370084532820d00de0ec463692f90f7612cc0b8406f8baa00845328c6d13660bec1878313060e05c461b8cb117aa082438692f90f761ee43ad87a710be1e1c172921700de32ac66488830732504c259960d0cc214bc47a85f10772151c03580ad25820cec1278e0d283209b2037cae902e20c4c658830717aa0c3c61b82fb0042299410492f90f761e9c17282a7242e1edc3d5878f10be054c3868365135e26cc06a822b0e66046c17c80a92b5e0b849138183030e303c0378731195a1e845828d290596384c8b7816d1d010be663682132901093e17c83e68043008405482a3195e1c74658870b02e231b41138083053e30dc181923f0f76217c1278cab2c1a220c2ed86090c4a3c42127c3bb18d9008638e8cb1054632bc1c8817118da020c0d1829f186e082c18192f90f6e1e3c8b48cb328662bc4651935b049e2bbc01083bb897a1fba010ccb102e20c0c10592f90f76201c4d789b3195633241cc921f02aa0eec010811920624ba2577c71d053e32c461b916919660a8c657943302e2082c3858aee95e332c40b88c3704160a8c657870b18da020cab08aef814e4b3a38ed45118d919fe25f8d08898352e42f3413d93ce5392039c71d0cfd001601d8755027a003400284830eea04cc1cd8afd00e63bfc477848308ae122c24a8cd51ec2)))) (q (q (ReplayFast.packedGroup 6 0x1fb422145f581fe00c40d4816b0e8a4e6a2dcc4191bf206a477c45998a764dcc2d68ed5083237e477c80ff0e8a22da27fca1f148a29840eb8a5a896f3ce47728faf1d9d0c9e925833c82f306140f541699e7a4ddc7a240e7a3e2115c8f190da811f05a408384b718d630940b8820b054631cc89487b70f1e05a40738b8f215e08a49ad81fb019e1eec3d388070f7e0d944c480f702f231bc0aa81eb011e13fc99784ad11462f1419382fd148647748ab8033155513fe612817118ea220c30488b882f330940b8820b054631cc894816903ee085c3dc88551b0e31d401084fd22ca1bb463b84dd18e205d630790c082d30a8c6398c251926091c0b48c6f1b0e51047d181752b063c2a0bac06b02e2082c1518c7322521eec3ad84ad148605e40108bc502660e24744416982d2324c0358c2502e2082c1518c7322521eec3ad898b10fe055463a871b265e12b40108a4302ea04e45e281330e4658fc14a807f00f209144518fd71a2105a6649824700d6085c612817113161bec378824509fe12b45218bc505e60bdca7a81f5132e0abc0b444b7842e30940b880e9086a558454384b70de201ac12291f109fe2f142568a4284a7094c5b3456782e204e4054452586aa433a096c49903fe04b428f8bdc8a170b540db919515a9142664089a5184d13ce25e896e8967159c2838610879714ec31485f525e5049609283cb21b511be1ed824908de1564882878304811286085875288df016c03383e688b30bd48378ca9231a4bd2031d2f51ed2018a228d4370f76217c301444b93ea58f479443efac660ef63c18e568777089c51c4399814e03fc479408589ee021427c439196fa14e440f436da3ee57aa19ec53b24920cf21a9d63304910cf60568353067a104c6d68d951b7236cc045896d1b5e36d46d98d950902104c6d6806f0a5e369432a83911b56151c1b692c30acd0e4644a824886db151c2148509106d0d4e19e80ad082614ec037886307b236946da8dab1b5a36e46d986550a5e151c04584290ace20d439287d1077a0fbc24584c709924d4c6d7433d815a10646c4433185b20b541a89266853b0a54942406d8e2201b214dd19108ae0b4a066cd2b019a1372133c35315c908ae0fa81f7171906c628f85f70bf64f9a012c025012e025404987d482ef1a4c8ed4165808a031a0a0c6232456050485381ed1b75054618580451d2d052e1338e6e823b07dc0f890b909b5040e617843b148903765108e70816303e40d7406da2d619ec4b4829d21dd00a6014871b2bea3222014cb0101ba2dbc05886a119da00a453980af13b627744ef814b18a2408446a83030f761f04403885f02a2306434f810300d601b4644811d19ca008425e91db245e44c44a284a107f611441f44103805229cc62888d50f7e1d3435080dd16de02bc081802082a300a45398c5111aa1efc3a6876b01ba2dbc05786a120420d3c1028185035e008408191d902ca13cc666414b81622c0406e8b6f069e00a453980af040a07641a88293183213c40c2868b22fa035444387b30ed61d340d7816510d902c66778ced160202c4a3d8c50816333bc38a84f70e1a03745b78349005229ccaed87bf06060d9410284ad191212f467281550d5e07ac0c380b081bb45a467781db160232245288ced01ba3394628830300521c24539820d13b6277c49a81438f761f043ad880710be0e64a0980530239037625e93d4816300a4539820d25f21eec42f88070eb61c3490f815528ca220cb0681770a5e112c94592c08053008414f80dd22d2037410780bf016227e41c88b0118a2082c4ee8cef04ae1edc3c7815118325494014814b199a050c1fa846e82a30e4413a92df245e115c1dd8c8881bb02c45808c5104160e4413a8b6f22ca33bc12b87b70f5645f460c88ab01620e445b7916519de3144580820b04ae1edc3d5917d1832067c34f87bb0f4e4d2489792e5054e2f8c172933b19d902c6115916519d22dbc0c38c5106920e44580820b06d6276c677902104ae075c27280b10f7e1edc8b8876b0f1e09a40d8935b026a226c0a880dd03d508ae6748c51045622bc60c422b9602082c1c8833d24021eac3db9165267627da081cc512042040c8ec871683e7503c0d9411d8e120d94b069465110618c429792c10a8e182c41a87290e4a1de428588290b7220c2037c22b00de04740f985e30bca0a8c06c829b06260cc42cc859f0d8215fa198c313045601bc08e81f3052e178c2f282a1054649948d082c9115a1b6c265429bac8e01ba115c71d00de04740f985e30bca0a8415180d90456168c2cc859f019243141898dfd2afe1a54340903f1f96233c703422b845601bc14b829b05f34dfc8fa429b80de0a8408e81f31a3e08ac151915b023a091c1e6824300de17548e98525229e3c52115c11d048e08ac19883cd00de0a5c6ba82430542175417c829b0e550cc603782a30653105c064429b96520cc46c1422b80de04740f982a11a3e01bc151811d03e6178c2f2822b0436461c03782a3023a07cc11580c90bca3c7cb2384fd06da07bc14d849511de13647ff429b80de16842cd82a301b21bf412185e30bca411482b422b883a065e8628dfc823b04740cb857d048614ec22c806f054603642f185e50f424cb4115829704ba47bc4df907b04960be4123871d2c960a6c8c282a10baa0bec2c580a507b2) (q (ReplayFast.packedGroup 6 0x8dc05294ad10ea16ac95583df26ce15e44ab814114f2092211bc131229108060378352824314ec0fc919902820804492806f244a52fc8fd823702421364898917b24cd04860fc91990282552c29d94bf23f608dc912820102420e5c2654121ab9614ec0fc90550022249491282a50f060f4c8cc81412a9652fc8fd823726e60ed4100925f00de0cf467392050996273c09080ff1d4a21945044237a5e61d5c6844201ab96306c29d91fb297e07e492f89252332415400880150cc107e606c85ad075210640fc80a50922489410983df07b24bcc51c811b27a241cc8aa8a3c82370b0c08d41f98b5a14ec9b995cb183647eca5f83a9014a155c248922525e628e41b1811b055e0ad4191836f09ea0a9448b89031a3224b2090ce871fca048447341bd9262441208dc14103f201bc1698201015a046c2cd91a126fe3a640fc820100de0b4c05280ad023614ec06c8141008e468497b859b22f207bc83796432b0e4fb4098922507b25a2c6ec8491067649ac0998249045206f447c8a8b10f2185c14b8395215e1e5c3b5830102f906f60378da50242239c786412181fe38d47158e2d0d9a387208dc1412c8604c4912855724d6011c29d806f297e4dcc0de814d0242046a0dec0472282084c0a481bd0dde1f8c1528917120608dc6874201a33205020fcc141044e46620d6c5a32291050603782d50282055c24883ca82af01bcade414183f21b2419d81410546497c304853b00de178c2f29185035a45d400a92650eae1a0c8d082a122f2099425f8363040207bc97d90c9052e01bc2c582990b4e2ce42658157148a2e1c61684e712790a666468b552bda326c64a8e6d088e26ea0d6c1f90d9205042f285e317920a8c06c806f089a166c63e93b4828306b406c853b03f24e7c3648b7d2b9652fc97987570281099626c8a9724d212fc95f41f980de0b420d6d25f0a7601bc1da914922760b4414f822705461b2470a9369023501d61698e1505a1002677d81ad001201d40988eee80eb002403a9169023e01bcade800880eb0e6c03780091df21a847758df900ea1b2477f865508fa140c49440759bf201bc0d6800906163bb416986bd04ca3b5450d8deb2d2610744128a82801301d4004829903f246647778eff0a5e01bc77586551df211f41ce8c8b00521f1c4fa872910fa3afc99d92250e72261489e888a83f3002419340758532572c60d8515001201bc0fc8eef05aa06b477c84130a763bfc03a84671dea155c87040759de63be40378eeb1dfe195414c80751dea2744264849119d507e60fc8ef8864f01bc16a41f980123bfc23e806f1dd614bc14c8c1b03f237e401c83a10f8e1ca443e8ebf044e12449129535151507e677f852f00de3bac32a8ef908fa07e43e5884705aa0c9c5518ef4864f06b420b806f1dd63bfc32a829900eb089c03790e107862b446674009835a0a640378eeb0a7201d46fc8419082e4dcc7778ef31df23b5428a8c1b2b960c9c0048943252649b477a84270852131c778924513e239ac5e68ef708fe196c0b784ba801314c477c8ef30fbe1f443e987c5074200240fc802f179a3bc423281251de90c9e14c80751bf206b420c8eef2b9614c429c93731daa105c779806f07660c9c3e887c507421d0c5e64327a526109c21483271de10ece14c853900ea37e40d684191dde16a48fd93731daa3be420b8ef300de3bb48328be5017e44fc168924513023bd46d189430fba4f7203ac3b300ea39ac05381ad0532107470a849125e50ece29c8299076501d629c829900ea0ece2bd85a880eb0ecc03a8da30966029c20e81ac896714e493e4075853201bc77580ff02d601d43a087cf27ba166477743b3835a01bc7758ef10766368c94e8b410e823bcc3e7841327ba3bba1d9cef10a8e0e3401b853905320ecc9258eef0f26470c3e2864b24d24dcc1228ef51daa3afc08c9658876700dc29c81ad1dee0ecc20985b91df23bcc23a84eb1dea49a42489252876701bc7758ef71dde11e41c38680864f4fc41a941ad815a3bbc298829900de3bac1d985ad064e37e43c987cb0f8e211c3949169015212cc3648ef9035a3bb2259c6a11dfe1954259432785320c9a1d9c0ad1dde14c414c806f1dd648941d98df90b5a4aac8318da3006a25ec9ee93511d7e3bc4b19913d1cae019c83885d10c42587a1d9c56922ca0eca2b4c2990b590ece8b490c4864f089c84b42999df20c9c2ea806f1dd602b477783b30532368c77f894b27b90a6629c8327054603642ea806f1dd614c42f185e517920ecc6d18249006a4f7468e87c50f8e15042a387d10e523a7c72582991de2590416f8ed51de63bdc6a88f9c876717541d982451dee3afc2388dc687670c9c1d98ef91dde0a8c2ea82451d7e371c2a4914f08fa119468b8bcd1dfe3bd46fc83c7130253b48c8432780de3bac33d8df90ad2104c77c8ef30c22368c19396468ad319ec6fc85e50bc601bc7758eef0a621e4c3e387290baa15a42b286550a823bfc5e482a88cf717942f185a30baa01bc20c821b082e3bbc7798ef90cf607e43e287d10d5e368c12480352716347476a854112860aa465e8ef48d5f106477785a30bc6179410d8ef90cf617546e38681848a3afa33dc47d230e3bfa308c0ff011617545a08ef10bea39ac02386110e7620e403a856902e6195477b88271dfd184607f85d50bef) (ReplayFast.packedGroup 6 0xa842cf851102b201bc010823d043646848988362847b03d4050853b02b2074c03780210542155c1f182450b3e14442ea8e27182644c410dc45308d5074e07a80a10a760f8c04085110a1a01bc2c891a11ba503d6b2382a104b2074c11e82a301ea4fdc8d091ec81eb028420b94850436166c2d185a1054603640378249052e1f0c2f280f5228245e406f8d1f03de09b44ba867922622dd415a912484db03645ba8bd083a7468411e82590b46168405082790e3e0a8414b963906da0aa40508d1f054603642ea85e303a627941b1824510d209b407f8a57143e29845158c8f147d09b61368e3a855308f412c841d07d60a5c1b680a12c72168c1508d1f04f20a8c67b84ff27ee0aa407f82df10d20ad61d9833c8553168c68f91bb0142168c2d082a301b2175403782df079a0e5c1548e0b1a3a355c2a08e3b114e0d8a154cd8d1c7205ac19e82cf1bd909e612c859b0b420a8c06c86fd1396131211ec2590b42218c2f185e5047a17fc0a0423d8bc60a842f282590b42218c2d191851bb20284154914104f21bd482b823d0282224c3b08d1f145109e62f282590bc616842cd82a301b201bc324857e84b30284b1c82a10142468415180c9218a096413c8d1b22620ad463542798e3e02b403782a10142468415180c9218a09642ea94c9264e006c9fb824904f24d24136957f1c7509e605094c90af601bc1b9961d08924acc8bd855e84db4d24abf8e431b1625dc71c425984b24d34050966b1c9a39442148c6a84b302842e28eab290907a62a385491ee9065e2bd8e23269a4c9c2d7906b0046197a076c0d501ae2e42050c0a1032e056412c92b32c8e01bc1ee80ed0491065e050806f2c66092405093f10a1a591c92482592566155402e82a32cde01bc15082df032e0cf416c419781424fc4b23825900ba400c93040f18ab203b603389fc81430284122964701420a8c02e83dd0b8a096403782a10bca03b43418579032e07a41ea927301e216bc28c90a9208e09b413c944d0c12591c6ec82a300ba59bc1ee806f052e09642c584c511ae242c17490dd062213c48b6904d05da2cfc5668c4f18aa58540c38be111110bb62d3948c85d30a8cb238dd900ba59bc1e542799b2e1312136d44d08b5065e0cb864300de47c42f296470b8a028407682a105460174b3783dd04b215e437a80d900de42c40379187218e24543324197ac8e028415183dd289903b61ee8d2b093609b2050c06f0492591c13c913d093615642e282590546036403782970bca0a841a982df20f64a142d085391eca028407691410cc903b617480a18ab2507c03382a301b22a941e380a119a607dc076943b075a065a050d13d0936171405091a1075a510478042798bca01bc12482a1052e4a1413c9141054603641e281591d3e14e403785c52c8e1bd47b2907b04b20f64191840901420eb417682d3292e2aa465842ed80de38fa13cc06f2c8e092414b92850b8a41ec1508259234e34ac4c882ed04f214e417c82a301b2334c0fb80ed06720b4c16a943b06c50be612c8159254210241e14279ac8e056412c85af0af60f148d3832684b301bc12c85c504f209248fc840484f309642e2859f2c8e0a8c06c806f00ba0f748658279277625fc2624259ac8e168c33b8713054603640378413049201741ee92e104f259bc8688fed079e4d2c15086bd092a0be412c4413ac8e167c7ce93bb05bd07a6037850d03d1101614b9284879701bc0ac859b0b460a8c06c8c7d0b7e148426543b385460c4437686f717920aa42a086090d0605642d1806f0b1609241148297047a0ecc1e5864b09961014af685a716722ed46168b87148a2b1c2738153127910166d28f031b023c3a1d9c2a3062205642d1858b014e086c43b81b923762f4442c87a4867b1bdc37686f5067605642d185a105460364037914106c619948468699155a0cf41d982450797156411482a30baa08f45e8839723350ece8a0811e872f0f346d28f0301fe0e5a19ec159054601bc124881b20ad05660378159067a15641d9433da342168c08d81590a320f8c12289ab067a0f0c2d0808100de32941638dd2878701bc9da82d2867b168c15091a106c6046c1f1807d01020a8c06c928d0b36056428c824520ae1bd419e82c326fe3a6419c433d8b46046c15185a10b360a5c15081590a320f8c12289ab0bc6408c82b80d91fc619642a085d500de142c16a845705f2129c03784171dad0be64778a8a82b30a8414b85e50bc6166c2d185a10546036403785290bfe2f2416a82d302b2092403e8081251a46841b1904b05f20ce20acc11b00de17942f1859b0b420a8c06c8529179217fc16982a1052e168c1228af507c60cf459888a506a60f5c7f189b5211a05641b18beb0b090ece12483dd01490e5e71a8d571c550dbe4a68b6286a7156403785e30bca0a5c4c9433d80de09242ac8067082e0c9e4fe8323a2f207c4669411b844e09948d0822704ca1cc408d43018922196208dc227092201bc08d80ad075219646e942b596520d8c68641ad8bee1cea08dc265035a01bc15a80a507be0a8412485e50bc614ec1db806f06022ab48d091790236155c544866506c607b48bd90e512310c0616282cf02810ad613280d900de0ea415a41ad84ca036429d806f035a168c1db82b580821014124429987b211ba132c121046f14ec03781310e2a))) (q (ReplayFast.packedGroup 6 0x14d498f4147814216b2081c0a10b5103e605380f9039605fc0f540e180ae2f4417d8d0b034e16dc0818199291e45a40a3816701f60b6c5638b3904062fd4126818501c20a9c18c87af0f62201c3ca827b26b608a428091f128ca30aa070c24d20e20574615815501c2309c0e980d5148a308c683913d07aa155417941d386d61be2070c36b01c254943ca8772828f0664a47814700ae2f4417d82af12460d5ca848b19231906660d3805702061c2c68585b706d6051c5e882fb0d420d142c980fb17ea51fc15794bd18562ce468f8631033230b434484e5211620b20ccc19f13c644ba0a3c05717a20bec37a86830dee342c0a3947f055e1a5445f82f505e6523c0fd82290332040a0d3c0f52a55066638280fb185618c492e8437184d051e685836b0d0603d45e882fb0332059c0a38909060616dc3858bf5049a0d14a478693185a45343d887ad0f2a20b44958631045247c46154147986232745cb8147181506665638ae1028e2afa0b3d57f22d247ca081c0fb1861015e5e8823505f6092417d8bd10206066411a81a700ae260c1308166834f0a549fb4199846a249c14a8249081e00fca0286d9122e1bec90293f704c1040e5e882fb046a249c14a945901ea145c2e580eb02060924207803f24de260417886d912060b0c16395a126de356c51a86552411040e5e8823505f609245e8823501d60bec14a945900ae040c4c1946f22d2059c6a091ed119e4dbc742416785f62f440cc829528b208d40d380570206059c8b4957f1cde05bc12491ed28de35049c141a7846a249c14a824923ca00fc59a93ca82072f4411a82fb00ae066414a94590206059e07d8ac6820703d4484948f05f62f444c181670b2639bc0b581030a121744ac695a104c24dbc86685171b9e10e41ea410381ea040c21d95de80af0bec5e8823503320a540d38249286a01049e5815d00ae1bec1579205247a09820d3c2fb17a208d4a51945905f62f4449395d9098a436c25182c5130d06665e88235052a0bec25541678676260c8f940f581f6059c6158ac702aa0a8c522820901ea2f4417d82972c8a46844fd8d0b184e2ce41b580d50b7a066494487730f2e1d2c43092d710d906668d08b3902fe061c0c28c2d17ea0abc19c8d751141059e07d8bd129120beca2c8d0b23e208a41518a45158e2fd410481a7184e42bc3cb876b2bb2468459c957f015e061409c81ae81f70d945e882fb033203ec181870d15ca059c50481d3157e0d04345888d0f6e1eac12c8a9f28b208f456e82a70c62099c18d8845151a092c2d991410dde3dc212cc78f17a20bec06a825915c216dc5fd86a3045218c48f88adc84b3069ca928ad883a703ec181819902ce28245728bd105f651fc1578add0c6208f40e98d0a847b08d417882f303de1bbcb0341d391aa1edc3c7820d06060bec0e98ae101ea069c97f8ad92c160bca0e9c275069616dc0e9416786062b945e882fb05460a545708d0b0b6e059c55f947f055e2b74318834b03a62c9ca5e86ed2c11074e386830306ca0df43db86a30d124b7c56f416786060a8c57082952b9a342a07dc199194203ec52f944117a20a5468582a3193a1c24571820b02ce0d345a9837d0f7e1edc3da948718160abc2c984cf19321a7c8ed855082cf0a5468582a3193a085c05f85252b9a302a07dc19919420d2c571944101ee0664650870904162f4417d837d0f6e1eac0e9920923b2326434480fb228242ec37786f1297a302c8a6818b049620cc7b880d51a1503ee64c8ca10e12082c1be87b706ca2d4c43b818709ca03ec62281670e65074e3d5878f01ee32845e880f5052e1c7c8d081a713f6179c6858b531746449c8be903d0496302c0cf92e5066d069e07a9644833306648b295de833306640d380f7288203648b48bd105f604c49148d4b23b207bc691954b03a616742d28b7483a703645e8842508360fdc5ba8627023e23bcaec41a781ee48241818ae108762b620ccc0f701b203d43fc94411372344a0cbc53901421b249cf95cb1b75046e11a93d2815b046c6a580ad0b3a1b2418586bd0d86028403791652bba47f4262903f09fa06cc0f785f91a75046e8b486bd0d920c2c0568227014219bc08d859d07c6020403e81a70d8601bc0cb851921ca56f403e80810616074c0bb819920d604bca5841d380fa020418581d3047a52c415d90890bc108f6011842c83a753549e941a7a5ee4dfc08f89f319ed065e364830b1db505660508264815b352c8b480a90d921af43618609014201bc25694ad255643fc3ab862b015a31d491284c5040e30947e9961f25f902b605094ad16da10c4056830b044e0f8c84b807d01023f0c11380a12656008453484e327c1028603785d50546036405080f502b2178c2f281970a7202b41f083e3048a0a842ad866903a61b248b4837b019202a48d784fd034e389c0f682c7268a46aa0e9c0f50142056405683e1032e178c3284197814203d40ac82a301b2074c12c80ad048a156c37a808100fa0f8411e85e50bc601bc2ab802108d62104b1c81971f8508f612c81d301ea056405082a301b201bc05682a1048a156c24891af0c8208f212cc0f502b2028405683e283a7074c07a80a10a760f8c15082450a2205640378491047b0f8c01091af01ce249ca58860511dd086e15186c683a703d40ac82a30d8e074c07a853b0aae) (q (ReplayFast.packedGroup 6 0x84c915866d193a429c604860f08c230ba0a6cae10052429c6178313193a53e45a888ff2165050e01490b322d2325c64f84e1086504ae105814325f1033e10587090d420dd4b2e837d0f7e1dac5a880cf00520476273948a819f2d440678c97030e063401440cf814e082c38486a106ea59741be87bb0eb62d44639812b18fe033c52e80ff023a3274684867f095a00a4648813902aa55a208ecb5129f200a2067c4c70f6e1e3c3df87e70f76201c07b80791926567c99d8443019e04745ca8c9d0fd211142de935b215e1c943e8921f24da421c215412b82561a841ba91d909a904ae213820b0e121a841ba965d06fa1efc3da8b51087a47643f48c970fa2134498d84ce81cb01e41244083804e0a74183802700f2020c09580792aae009c14e949f227648d4072814d07b214f4b478628825701e4013945101075584b1940278486009c03c913b2aae0c2c10b8c932b3e40d4071808316ea0674095822728a203940df845905a506fe18582b1005a011c8b28ca4833b24441578d3e825701e485a913b246a04ac070871b29ae214a041c079042e090c85a913b206a567c649923505460904145808302562f44338885282572ebc7804083844e214a013c243004e14340958539039e01e489d9235042e42d4acf898d1846459404183ad01c23c02095c12b0a1a01e489d82172b3e26342128c2101d104ae03c913b246a14f40a6853d0369009e03c913b246a573c29e8027025505365dc82d882570f8c1d583a720a6374a088c20f06aa34fa085c4bd07d1041e021881d188e0532074c29f00f2085c08880cf2b3e42943a480e901cb01e410b811101ca4294aab956307c60fa44fe850d0a2e15649e940e9854603dc070817118e630945c78c752bd2082cb2887bb0f6e1d6c3c7827f04fa08a412591f11f1231bcab794272825020e6cb822480ff34cc2ed8e8c80f3091c03c407b8bb6453a03cd33b054601e4306807922ca020c14f80e105462374788407980f601e43f7407b81060a7c070807b02160a545a2407982164594151807b083a15ec2d4852b00fe01e407495cb042e0a542e9851501064fc492084fd0dde098c60d829f01c2020c26280f71e06041c12d90f1033a11ac0438f0d1bf6323464384e50e8d03a6074808305460a7c070810b052a09948b281bf236604ac28a95a884cb020c07082a322ca23742d68f10837f01ec8ff412b810603a410b810b053e0384213807b01ee256440e87fd087e1fac3e38f0f239e3c0a087d48325c901ee14f810f021601ea087c08301c2042c14a810f1e1637640db845e821f12b4083810f103a0104086d3d5029901ee04180e1021a01ec14a812a836f2d0c210412b8082579492983b52b520b542879482821b01e4087833b0616010404189d91a3e55fc4d68695066e494c0db40b5823e25c405a812b049d032e111810504ee043416281bf03ea0bbc4db8637019636ea0dfd0790d1d0496085866a81f701ec6d381bf1e3a0494791806f01423c040b98265044e0a7c563932f01f5049609282df1cde0acc022917505690b7e78f81bf1e3a04942c58e151e4a1b4c30042b39bfa3c7c0df8f1d024a04cc23a81a903a22d2a154c5db243904960928f210a5a06fc78e807b1b4e3fdc2ed82a91e0205cc671964085533c840928dfd00f6369c39682b2824b3c842ed807b037e0f9c0228f1d06163c7c15482b5205e0b7c014847508ba39bc0928f1a85bf06fcb2341258bf2049215ac1bf1e3a3c7c79085db1e4a11ccb238028855306fc78e83a70a7a0aa479242b384863b0a0dfc07b1b4e0acc6fe81630832105479181bf07b20ad479041bf856637f40b18f1f05be39bc7418f250902106479186ab037e323216fc2b31bfa058c78f84191e461054022807b1b4e3c8415a853707b2209c78d8f25037e119c47b42b58bb63c6478b8d3111d10ace03d8da7014e0ad479180a10a760994159822710c50ad679080a700f6369c2c5872d1d860ad478c890110a50ad6790807b1b4e1cb476185db014e3fdc90e8f172b4e15641ec913d00ce58cc1408243093635b445f8240856755d40e88e6f1e3e01bc780816b15260284737847f08ea11a42408f151e3a3c6c79281410a760acc09785bf015a073c09042b39bfa3b644298e6f00de3c0404485f4855311cc010419383261b8a13dc00d094909e60b68e6e83f702843fc41e38e320a8c06c80a103c6179a0ccc0a113f504f619d8b292896251a02cc0a124b604f402c82a30332468433580a1084906660cc80a10e3e179c8a5813d05420a8c6128a55171e31d4970870d01aa24d4ad487b704961e3c8934199827a0a8438f82a301b202842f381e301e904f609e819900b20a8438f82a301b202842ea8297048a4bfc2f388c50b8617048d7889105e60bdc15982af03de07ec294825d221214fcac08021058e0b14609853311a239bc236803b229e3d2a0ccc199027b016415180d9014201f4b238279027a109213cd1a101420a8ca03842483331c7c05085e70b824684010817101420a8c06480a92b5204e474c937f1cd9016e74492bf0a41016602c83df2c8d01668d082a10e3e0284151943527ee016c02c80df25fe179c17b819929663fd2136c71f01422212133c4830099096606c8fc3227e037a11ec4a121d203bc12441cb81de047a0ccc71925a5059e20f817082bb) (ReplayFast.packedGroup 6 0x110c3f8883d258225744ca828a822301e4071805f227603dc7888995131a0a2c930889712ba23cc5598655065e00c4706409b81c6088c46d828b146d023e37791348107039403c8c9300be4594071913b053e085c14a8223054644d4376808f2b9609044f081cf00f244ec9728082811f4cec262807901ca44d4013842112021bb4ab08c9300be03a4071913b042e0a5411180f70916023c1c9802f2599023e69784110a2e2632013c0e500f2324c02f829f052a1d24013871b28a24cbc8858669089a026c0fe808f0676214a013c07901ca324c0719561053e0a54013968f24421bbc088804707ce0382023c223220a58cc9428e910c762bd41d5804724d208b69ea917a8223009c91086ef00f21d240728c9300f2555cad4904105164e8430c4027a2ca039403c95611926017c074802701ca020c07280791926017c3a480e3052a088c03c95572876044403c81f5875e05c2074d1052c660f244fe402780f2324c071913b2aae0a7c07280e9004e08b48d740e981d21d2424f40e980f21d2464980e301ca09fcad493210516143c0fa910f01d109fe03c8c9301c644ecaab829f01ca0a8c4e48027045b03a41b18017055e43248bd8339221e143c9904215817a45940728223042e0b5416c9139005a40d410a92b080ff089c07b807f1a663eb478141f59cda159c0104107820a53fc083417986ce05e200bd053002e14f488d802104ca49a497a93b324c208b4054827f02e204e49128e6d235e41bc0fa94fd03ba39ea13fc265045a02a429e92690042446c165827f027205c213fce6f1cf60774917922523550996339828e845b14f488d816303a20b149e89053002608b497a82cb06aa0d6c8378261049b05c44a095a8845b02842004225825619e2101ca3308762f1a0dfc47900760e1a0dbc593034f0134036414d85ba0154938412b81ea59e208ec0a10c2503d605082a301b2344c4dc87f881db183c31884af262101d62968f22809b468402682a303c601d40768a5f1412287ca7c8a5881db01341ba82a301421c7c2f385b32c8a078c07a80750e120d2c1bc87b70f1e1efc3b582970d4203b40958b53163a047464540ed81da0dd454f8a8d1a8e09f413f9227015e092c114806b034e46ea095c0a12c8a0a5c03a81e3009a0dd407a82a30baa06dc47188df169604ac25a814d169906de076870906960de43db878f0d420dd491394f900d631e427884cb215e4d6c64782290496301c0d3c249165a4d220a6c70906960de43db878f16922c5c5a595250c1e2cac2289489164101d68d0807501421fe42ea899d137253dc4ea804d06ea078c3d44075a342028414b964503c601341ba80f506ca0a8c6c28a6119422d545cc8c83286e083405780ed0e1a16f43dd87bf0f6e42f49e387a70f1e1fdc03582290d6e30344fd824904960c1c5e98ae502a60b943b481ea809b0a84612814d0542468459c82a3148a067461981e3186202844fd8297170e06dc06a804d054e01d418382bd176a2b1c18e885117ea05fc38f84c1066d01d602682a3234202840a682a103c603d414b81b701be27ec68f805904923c041b182af0e3e4492026c0a1052e06dc4fd804d034e01d40df404d829a0a845c380a12342347c61981e318620a8c522896512c203d41b18317062a4ae40df82c9060e091c12182cb176a2b1c81286330406013480390051eee3e4c751860b27de163c1168776809b3d847af8db51cfa013477d420382a617541018dc71242150c173420381423cbc7388ec51dde3cc42c7822d0f4506fe0f182a101ea175402c82491cae3c3c7818da512ee3c120dbc2a103c603d405081b7034f053415091a103c630cc18391b4833b0824563414d85421c4c2ea899d0142309468989b90bcd033e05092fe80db0534036890b16a101b60368c9f15c2050c01481a30272080c0678c2f216a0d446048ab1049a0a4c5ca40cf80da327c0678ae080db0534311871b028601b46cb86ce80db45a4639916514ba40540ce8d5f15c22d440148139029a050c4ce862306ae1ce40368c09192212b40c281550eb2426ca1e414d993a4894617870d029a2d440a1802915c2069ca3a81391d7215d47368c9102a62f3ca3f90711812559c16182c7067e1f6c0238f9708fa3e920cec14306ba42d20a6c143029a069c0c6c35b2169053664e802902862b84a3a9169193e183c78584c5031a42d4617820b25fa05343198341179e51fc604418d95c251d40a18f0b098a45a464f8c9d067605341ad8c2e829b084c014860f15c2050ca1b820b25fa11443db87b90dbe2f3c3c78855118605848f884e1045231cc64b819523b207fc63f90af050e2e520a1c313193a050c037802905964894617814d06c227545a88c97149e2b820a6c14305960af464e8029193e183c77f82c91d02045c17d833b244a30bca1b87bb10be266c4cf814d06aa3024570868b28ea082c7c185a708a218bc316858f0b2a1ddc155414d82860b2c1648c9d0052327c3078e8116a204e45704143829a2b841898c9d0286327c8b48b5100de247464b8a4f005105361878c2e8287050c1898c9c82870bec570814d095a0c3c617820b0e120dfc3dc8855031a084c3368c0906821a2c014860f1186050c27080ef0dce325a0c6c02916a2534c0ce414d95c200a40a68c9709c20634067819da44a30ba0c6c2fb0052))))) (q (q (q (ReplayFast.packedGroup 6 0x14f49248163223602cc07f8d950b92080a059c0170d8a414c009867702b202cc7ac8f370bb648740658f571e7d02ce00b86c520a6004c33b816302b2446c0598f570196176c8478202816745a405481a9211e39d41548e72805f086c22683d902b23cec07f9053005e4ea488d80fb02ca4bac7a1808b0d0e02ca10dc159223639fc00b8f5b0352080e1b080a882cb0f640ac877e82b72c940ad40ddacce03720a1c2cb02ca058c0a1821b09760bdc1a082470702032407781c5097a093ca97804721b6146428f847906aa244a0b2c143048e0fa410d84bb048603240b289070de2488a0a1c21b0976050c079842c8287086c06481c509fa1bc48b483810676029c17d83cb0496050c46e82710f161ef49ac8c24804f009c10144f1804e263a18ac027062913be0138aea82b3009c0ac4329804e46920fcc0270651046e01381f880f301e408d4259804e0962090c0270241065e03c8196847b009c11e4455804e1152275c079209d08ae03c822a82cb009c0b244e5804e59ba039c07900e5137e01386748997009c265426380f2098a26ac027109d134e013861c89a301e445844cf80f23b6a260c027157112ee01386d68967009c55e423b804e08ea255c07909a512a60138b22894f01e454c44a3804e1f82250c07913c1126e0138ac488f3009c54d4475804e1dc2239c027163511be01389808213009c0844467804e44720cdc07903351186013861688bb009c277415b80f2056a146c0270519116e03c882488b3009c6e14453804e56ea224c0791b75110e03c8ac88623009c188444180f250ea21cc079127510ce03c8b2e8863009c4aa442d804e2a9a20cc0272a69104e01391a88823009c8f2440f804e5452204c02719e1101e0138df0880b01e47534401804e34621f3c07917650f5601389d6879f009c8cd43cb804e4de21e4c02713090f1e0139696878b01e457c43c3804e1d8a1d9c0792af10eb603c8b74875701e426f4397804e333a1cac02728990e4e0138a02870f009ca67437f80f226a21bec07927210dee03c90aa86e7009c815436d804e43ea1b3c02714d10d4e0139406869b009c752434580f245fa1a0c027102d0cfe01395b681bf009c06f433d80f2434a19cc079207d0cde03c928c865f01e451e4327804e387a128c07904a10c8e01393f8863b009c830431b80f227a218cc079080d0c2e03c89e680ef01e403b42f980f2274a17bc02725c50bd6013960485df01e44dc42ed804e28c2175c07913410ba6013941685cf009c9fb42e5804e482216fc07910f50ad603c895e8567009c83442b180f2256a063c027018d030e01380c28193009c06442a5804e0a92155c027141d0a8e0138a14805b01e4016429f804e281214ec0790a510a560138a2c851f009c506428b804e286213fc02714b109de0138a448483009c5304227804e2822111c02714ad085e0138a22842b009c53b420f804e29d20fec02714e1073e0138a48836b009c537415f804e298a088c02714d9041e0138a5e820b009c50040f7804e2842074c027142d03960138a8481c7009c4ff40d9804e287a065c02714d502fe0138a06816f009c52340b5804e29f204dc02714a5023e0138a7e80ff009c509407981b2009e047802700f2026c3f7807f00421fbc99d80b7011e083c01384c5133203bc0b186e71b32416c86e407f897a01fa047d165053e023c01380b7226a1bb410b881300de01e414a862505824bd49f38b291e4201d405a80bd81f63c5205ac0791b4e03dc220408f8486009a03fc0270546050c01382fb00fe02d48b2808f16aa0a7c61985730f76217c03c87ef2676328431284ad0c12180c05dc30717a502de01382cb036a009a05ac02700f2026e05f943912f241ca047c027053e459468f806f00f2164c31282cb1e4501fe8b282a3011e237403f408fa2ca31da03fc07f011e31d40b8820b004e0bec03c834b0c4a18242d386df0fde12b4988408f82e2009c17d871b265e4504256802129a602a2041c95326b101fe14f8c2480bf4ec42c0922c80973ef42ed8fbe808f23bc010402781ca0a54013804700be012c29380450f3e041403382172c66395c37f89c1216d017e023807928a2361c5b8404b81ca009c03c8217052a04140239285053e012cb198b711cae038437f815f02c244e47c78bd9017a1d249c991652561012e8b280e515ea12f410b8295008e4a1401381070446019c025805f25ba2b3c0748427053e45ec97a8083011e0bac1628523005e01fa047c2d1190a0d8a041c217212213f437890b680ff01e416882af165239bc6d3802102e205ac03f405f804e041407280470ab2019c14f8217052a088c8b2856b017a3e3c5999139251a0b42025c105017609dc6b04047808e069c023829f2676009c082804b0e92459405b89710cb20852025c0e1093d011e013810501ca4cec3f7829f00f2085c14a82290446089c12783e3016a45942b580bd017e08547248415074e329430492610676032c120804b008e127c43c839511f22a2c85787910f1e21543db923f1786139c90a404780f20a8c07b8443139236943f98e6d00664e8a013c29f00f20a5407295611926555c07191652676009c91086ef008e12a41f388cf01c23c2a013c08f042e01e4072802701065584649805f01d20f8c1d4822726764594071829501ee026c088852d0bb6) (ReplayFast.packedGroup 6 0x82cab587b90f0e1efc3b5916906e6489c057868d049648a40f6957b180a06144698178854f1754153837329f20f52153c5d50696164c181820b2ad61eec42f93d507aa12b40d4c1a92951085e1498b98841b079c256806f041a1a1410b80a108aa01b603684f105370bf40134217814201b448584f106da0f241b994d308a90836050806f01c23c4c172836d0c1e0f520f3c12100de429c0a3845103ce4f5410b91d90419085e037867d01422abc172420d8cfa038415489c521ce3ea20f3c06f0cfa429c0a385270142029c20b84f909ee4f540f681f10dda1bc406f84dd086a0f4c4a280e108aa21dca938f0a83c3051c91284170a4e01bc29c83010436342427c93d503e2037c10b83d318ae03844ba410f8676043c68f41cd86760b1c19991f282c300e46fd400b80163c0a087c213244a48a495e81cc8017369406a810f00160584020917503cd05860f083db1e1e3c140b0907483c301040f3905303c20ed421041e78cae3c2a0f0c059214e4f5427c84f703e21bc4122804105660daa005cda501aa002c7838f0f2b36058641a9051076a127c0d383db1e0a0ed425182452b523b046bd8d7480170ed42b8849f1e1e14b40b083eb212a3c142a387d70ac21f7c41a83f10e4a002c41441d78762330c0cfd675022105861ed81a6821f3c3c2ed83df034d03566d283b51e2103361ef80410822117c54895e6816f1c3c622401f984a007c8b480a9019a30e40b08c3f02e20554087880d0ebe035410380b7033e008447282fb235e0ae45c481d702fe0614a358bf6833f03541c9410f82c230fc0668c3902e2007c318921f088a043c8358c3b060a0082087c1ed2452007a06ac171003e033461c8161187e18c413680cf0042219c06a921f060a111461d8d1b081a41aa06ac0b7019a30e40b8826d186a007c14b8b890b7a03540aa91690152081c4028809101a1eb43ca81d705c209f40bf8bf7049655ea00fc1e10152007c1368c350e3e0a5c5c48161187e310438280cd187218c40678535033205c42e08155191e2fdc0f3819f00423fbc27394e902722304a5b8bb705f61114a25810f1909079e0548c41016e30eca75893c83c3468400fcc25054e02dc0f380a906b208240b080cd1d2a084c61e8c3f18821c1461c86310042078461d8195003e0b8c37390b3031e04cc268820d254e026414d91af0882213420542e398820cec1aa8bf728621a2c4229442803f06541ac8213187a058461f80cd187216cc2da85b7186a2e243c180f32406007c20181ff0772110425094d1203e050c15c91ae83c31c14318830503c20b8c35888030bae216a153c1611fdd079e0b0814700423fbc0b881390346310405b80c928620d3c0578e451cca0b3c6f9416182c2078c1524161984a0a5c61e84c30922033461c80b7245605c405480c9015e00842588e591cb50336612817100420a9c61f81e7097a41b42228819186a155c1b480a902c202dc09c84b5061203341f687670ffe121c21d839b187a0dc4ac083ac87db0fb4066c3090e2a00840f3946d097a155c1b480a90c8e138cb2384fb187607b434989d5123a03341628d6487db00841b480a90272079ca4480a9040e2fdc8d590fc86130a9c61f8021096a0da4054813903ce12f48368445040e31047f784e7091220043b695b329122fda153c02103ce05c425e83690152081c0b0864702725054654830917ee0a9c4b394af1881079e0f383698426309440c94810725079e1b48c3d016e15ac5c480d5019e309425e802102e202a41038bb70ae604e461f91af21e6079c25a8f0b1882156c61d43698baa0fb20f3c36902e246bc0a984b503cd15ce18988c48ad70a5c1f6cc2510320e4a15cc5d101e608d4902878305ea028c15c83ec8a1b143463d456988120ca20e7cadb039d00660508018874b0e9413340e595020392191c32327e9159e186869c8abf01bc42944b3814212ca1ddc0a10775083607794a4833b08340ce455b80de16c22a9c0a10aa51556050912c8aa302849b9454181424caa29dc0a1297d14de05094ac8013002477e45358142179a272c05d09c914ce0f7885c8a63028444c452f81424aaa294c0a116f9149e05095ca876b14ec6ec80a50769123648a82d884c70284131434389621232170c34305c1149645d8d2a83370cec0cd452380de16320f0c70503c1145e0508b4e8a2b15dc47d450d8b9e120c44b450b81424dcc29d8dea82430284090411b8142046c72a450988d63c4c781872f1bf50aa664584d30551116e0508b7d0b4a187c22d80ac8a073a24870846a883b1c5420e814689ff14e4056821a897759a435d4479814221d2228c0a1183511367f382a4872319742084389854a091435d436b85220a9217fd58708210aa6718962521e9099605480af0221086e0508390842f02842d494bf2359080e17f845083fb0f7490141d786d603543b741a98dbe55620b2c217042a073c0eb81fc816709a46fc402f82b2058c0598a3502b2058c33b80b3005e383400b86a11c023aa42b8877f1c0500be059853d2492058c0ac8cf9005e02cc0b18159146a005c0ac85db02ca03fc06582ef0ff10596059853d2492058c0ac8cf88167005c829801502c6056488d80b31c12379c7068e0b0bb6099401084691c0a4afc165838906ba0ec44e48dfa816714f49248159016600bc6db40b3802e)) (q (ReplayFast.packedGroup 6 0x3c66242a5801e1062151c00f08110a860078400852f003c1ea4295801e0f2a13ec00f078d09b6007839681cb003c0724269801e0e1a133c00f06e5097600783668457003c4e44225801e0bd210fc00f156d08560078c5e8407003c17241fb801e0a920f1c00f054507760078ac283a7003c57d41bd801e2c420d8c00f18c906b60078b088333003c54a40cb801e032a0c4c00f1619057e00788c88287003c67f413d801e2332095c00f15a504a60078cc281eb003c65b40cf801e2c4a050c00f18cd024e0078cfa811f003c04740918ff6085203ac00f06d9018e15a80598b120a72026c2b105e1009630782028037113c24b8fc6802f194c58140138192050c83b849d16e1003e1509647001e0164007804d04da092400980f107c5004e8d08013008a0c9c06f84a9081e01340b183a703320e6c007824901220a5c38f90e5224a066c97280bc8027003c00b80590025005e026806b002e0f8c00780a1052e006c0128f3b076209a476e8d750841009614b800f00d6005c00d80ff0baa014c0d692b48037018c05085d5177e37ec7068e01071a4b042a3805314ce20d46f38725258a0f04701848b1aea37dc94a85e921c238142f785f31c1e0b1c6fc4017801e092413680f0801f013403180a10baa090c12380130036009403a82bd05920b2c8198ab3002e08742a4942526064dd40288dcd1a2a20d441f8153020203f407f8e0d1bf2383c3cd8de700f6045c2f893ef1bfe0f64700838d0c7e003c94a85bb0312074a00bc0a100c62acc2ea8df51416005a03ac0250036091c009824300c602847618f230e5a37f2012c01b048e004c12180630142175401280751d864dd441e87cd1e462bb405e4025848e004c121804d00c602842ea82cb1566009476993751f9220d4798872507b2128c0b44025809a0b2c050806315660b2415e801b048e004c121809103320a5c2ea802526ea3f2441d884701260f64022822b08ce057a04fcef11ce63ccc08b85f10066087c76e40939e5e39c477785f110de3caa012c2cb0142018c55982bd0486175401192c1002d008e5598835107a1c943e6884b1d8a005c25192c51d91006e02684c3048e013413680910e3e14d42e1801b00460f8c4fe91a101bd006e0cc80910e3e14d42e0833b052e006c16093e712f9008e38f8163023a46841d3819a80371c7c29a85c10676066414b809304ba006c15f93e680370a5c38f85350b82024402682470036024c12e830707b2008c19d8243019e0b5c04f802519c20adc3748bff1b0612ac75c801e81270cec2af401b8e3e14d42e1833b04da02841f1853f13fa227400d94b307fa25f2012c2a900c5008e19d809101420a5c031852b156619cc31481b112f9005e7698ed11d863afc76382c907b2399c1d28ec48027078c048804d01ea1c7c29a80250b8209b40cc80cf01420a5c03185d500260ea41d39141113a17a44798cf929e6181ca4183171b2a368c08b82ad0f3a1ca46db852d20ea4dd46d581bd1b3d004e38f80910126004c02680f50a6a00946d88d8904ca0cfc25a8170802704a4011804d097a03d400983b70a22436c049937f0036024400b871f0a6a00940cc80a1052e23cc6ba83ab1b2a07746ed833f1b1d04a602680f501221c7c29a8025014204a2049c091009a03d438f8535004a066405082972446084c25e8093025352cc479409391e653cca5e8a4c804b1c7c01280c902c6488a012c71f023a024c2e183a7228222740cd91791b4e07bc11282b7004904768a0840e81eb013405083e907c61c7c2798535003652cc479914101bd02460fd82ef023901c655995a9112e23cc4ae865521b1018e0318059009a09b4031824900e20fa4045c4bd1ca901c6045804d054203d48d080631e1e033c0cc88c5027a3c841b1871f0a6a36d4124829704da0e9c44e82b7037a0c5479c8e0b16823d04ac5808b082a0bf2031c08b00c601c420a8f4100c6022c03882a1048e090c14b8db503963d6473e8033012202847af90bf259102467678051043a02847af838f0332011409582e9217e3b948a980910172071425b8bbd005a044c00787e525260fcc21384c9063a04a47a5415fa342454a038ce0b048e36d41218ecf00a200c4038406381423d7c79682471b6a081c796815f048e36d401a82970256175479092c9271a15b495486ad00c63d82103c33b05920b2c15e8e7d1ec2099c77d415f8116028420f82971aea0bf2045c04d05c6022c0af824706820284170415f82be0b8c583804c82bf0c14045ce0b05c60bf4123824304da419c0af81a31b6a3d04767808b00a203fc018930482bf0a840548207003e0b8c12380cf01420a5c026826d05f628dc51a88d9049635d41bb87b70f1e057c0578d911ca603f438f81710a6a2d9c2d9801b04fa2e6c2148e4f09e63d4c16488e082bf0a549ad815e860b03240b186f285fb028451b42e380b201341d880a107d20f8c45284f285c313cc12740719b6a382c2ea80ff035a01c2154c5d505523b1c79e8dab11ea3802154d2c1106a1c9492a90871b3d0a9e0998f0b153a05b400542239dc2052c0b793928417047c05c844083cb088c181820b2ad61eec3ad82a7190645a45a482a903ca239463c42a9854e320c2ea916916920d2438a8303041610b415481310b16176c6a58425083612b404c86630c12491a154c5d50e1e) (q (ReplayFast.packedGroup 6 0x4894261801502e2007c18181110876329c0fe81fa802b01ac00584bd098600541ee83df02e2007424f80cb025203d4104911302c2355c787401d804212f427f84790a050056912801f0986091c03e8171007a12b40358015026654048b48213055213f469086ef0de246bc2fe80970569005600f83df07ba091c0108171097a130c00a80c525ba5a2c02d8303033e04a200ac171003e0f7c26184bd048e008410984fd0de200541818129022210ec11f8ca6802b0bdc02d40118c3e00941f1862303f606cc00882c506c20b2c35f86c501be1334292401183f6009420d83e30366004435385330b7e125400a801d06a604bc1eb8b731b320ca2008c025083607ec6b1806900220074033890280d3009420d8d6303f6026425e8e55238e458c148404b83da065a013d2d90caa5a02012c08700d2058c20a922503f61e0c098804b0626080c03a833b095a0c1c0d3833307920094013404b810e1d0c0348163082a48940fd8783026201148ba926b014e023c38d890b1b8227d46cb963f02122a240258259001e46ea047c08700d2058c20a922503f61e0c098804522ea49ac08484c504923f9ca2c9633062a012a043c163244a1054043809302c601a4047804522ea489416b8131082a011405393870a1e027c15983070626247c10184d900ea069c1998267237653e41e4409fa2821b8c0fd824317cd024e0b1813100d2023c91280ef09de0afc48d834701f5023e0b1841500d201148ba808f244a0b640fd8c630415023e12380cd05b1021e3c181fa80d30f641ef803280b307ec04b80b905de0d8c1a28325056e06cc02c4033a44a008eafb83e3049e04c40fd813704860f8c02281352406093c1d38033010e1bc423a81cb00d2071419d890709461bb412c86ef0e060bec13a84ad014e12f4049809f052a0dfc82d824b057a0d5431a808f004609c43c588730f7a0de43488bfd0d66085448285d904da193437540239566072c2c980291d0e509401190752b36183c7be408f9ebe03440478eb6813f0114251825904860bec0fd8275095a0a0c15e811d013e3d64047900f203610a44f68f80811f03442c986ab09c20b8c0a182152aa6023a08ecd9f1b5627b42148dac813f072c251809f1d923b1c3668ebc813f2acc98f94250f02164c3ec81691dce027c3668f4280d3366403440878486021c12783e3074e07ec1e2811d012e025405c890703361bdc8a980fa823b04741f14087849e0f8c1778b7b023900ce1218673006614645bd92610596056a019c2c1039601140fd80330172021c14182cb048601a6a68806905f21b8a043c24305963664a68828d00d217e427540338946011412181fb081e12a423a82cb010e07ec13a8b25029623447f8819b00a200cc7908e191dda35643be413783f6480c09a813704920f8c1278fe704720a241528045094614f40a28327029e018e224861f00c5051612481fb054a3f9c0a281c5029f02449c9414584920a8402280b9005a044c0d182a3041607ec2518fe702a2258c16f83610986053c7368da51e1a00cc0498155028a11a478441558e9e1f440aa8157893e00a20aac46909c23e2c9368fb8826f07ec9018135026e047c02181c7049e02e40aa8fe727250556afb814f862a0a94aeb89c2826f0f8c09b81fb240604d425182491fce0a940258091abee0c52025ce6d1b4a3c4c7828f0d090200a4048804b0b263f543668f8c826f0f8c0988162826b49ac1f140e580de2f5a069c06f02ae196416a40d18052164c048405fa31a462c02f4005a36e1f3c85180af000902ee05281e6816b0a2c2c981e28163514c83a40a1836e026e57280b105f6026c4b9809b01620bec12081a71866523caf68567055e2d549ff923f045208d43db8b990f1e584204dc0b1048208240d38c0d016a2d549128c33291e57b41a38d6f0f761efc3db875b0f1e32340508139192a0554258809b2ad102d60ed80b11216523a058c0b10626328457380ba816302ec25690a7017612b49ea8b550482069c619864f0f7e1dac3db80bb095a08244d389a3015e10ec64181fb016a03940ef80d101a602c40b682a7026e04d418f800a81cb0d9439981870f0631dc1fa8c9a8177090410481a701ca053c60680bb18661c3c327915f0f7632543ad8d6b29122f4a05dc0bb029e25cc606414f829e02ee18780e50482069c619864f0f761d6c6b580ba829f039412081a700164894619870f0c9e34843df80750f6a31dc64691d908fe11b4a4e8c9a81cb03949128c3281cb03941ba827503f503961208b99042e30cc03a80fd0f0631dc1fa8c9b0482069c32787b70e1e0d9410480b50aea1ccc099817f030e062c5aa8c0d06aa1b8a05ac14f02a605545e98c950c8e2de2058cb551a3e06ba050c241034e0c348f89459045258445cc409b8ed6061405881788127039404d80910126033c57f828a81230244014409b81422fb404d40939d7202d4049843b19b101b66da85db1b6d003e007806c86cf003c2264359801e0e221a0c00f0ad10ae600782b88667003c2784329801e0ca211bc00f046d0c760078454862f003c26f4029801e00a218ac00f09a90c2600784c0860b003c4fb42fd801e2c2a17ac00f094d0bc600792ba85df003c3cc42e5801e126a171c00f145d0b86007845c851b003c14642b5801e1162158c00f08a50ab6007842c8553) (ReplayFast.packedGroup 6 0x1c8c1f1801f02e200841dc813903f61e0c12e84e3149e0d0c65c406181921b4c36591e928aa4dfc03089cf00410186909833e80bf01542628d4a80ab004438a84fd03e2352c91286230986199c9d78055219a10d415640558c464ebc14a851280231c54a3d81311a9648a420d842503e202640088623098612fc9d7924716ee10dc03081fa802304c420d8425245207c4a3d805f0022015430f862705190156a3d93af05290046098841b084a026491481f11a9651ec38a9169023e0d4c9f2805f00d2015430f86271a82110c008405f8e2a43341ab805e80d3006c6a58131084a45a408f8353083600ac25e8099245207c40f6947b0e2a55ec034861f0c4e01d416886bf00f20ce41fb81a701c214841e4407985d64f3a03ac2c505764634219880f189901a6a3d8131084a45a408f83530e2a01569d790ef0d960b5415a91028057552c97d82d480371c548b492251a3613f40f681f10036026402a8357219a07e406489d507f60ca4267401b9a96346c2ad802b00d224744ea8357059e433400d801503e9006e03492250e2a13f468d8d4b13aa188c01581ed003641aa034c02b00d2346c38a84fd03da41ac6a5922508f2006c2ab90e108ae034a00dc4c5055a006c2e881fa80d31c5427e81ed20d6352c2ad8623097e115c22582d480571c5427e81ed20d607c40f792251a361a4c2ad84c70d4205dc09891d907f6015421283570b4a116c0158075080a01a203ad493067a1c84322855280d3499c18a8e331c6e3884714806909d217c44108ddc805704c421287151a3613f40f681f102ee0154912835726de116c2d283fb20d607bc8b4855b00ea07ec19480791d6a1bec170802b2cc63402015ce890056118203ac17726de476468d83fb0b4a489438a84fd03e201d419d81ed20d611140f791690622352c25681fb065201e4014829d22520f2417282690d2e1eec05795f717c2201c10781b50786123a03ad225039e00a2034ce331c6e11f471440558d261b3c368861f0632116c99385cd13de10da020cbc315762c5201dc41b06161092013c041002a0f841dc88f1014a2abc005802700b600a2013c05511e2009c7408e7f0bb6158c55a402780aa23c4565802700723d8a013c03b07461f1c39487cb102a211c7cf8615004e17ac2f691170bb617642ef888f02de353436e8115092612e202ac8f115963d4c7968e7d1ec24964447904302de375440881130bd24adc7a5404180820054557867d00d239f402a8f6080d3005405280691cfe3d8c02ac47b00a901a616a83db001600542ed802908c6115c8f083310455010600a8aaf014a19f47aa8f530bb600a41ed8041002a01a403a8a7b010a0054853800b03ae021c098822c810f429c9ea846080eb0b5400a80a5025e2b3c8f091192b4901a616a82d909460ba4231812f159e552c8f0962309b9015600a90a707b607ec901826c8073176c014400b801600540528156801701ac00580151e1611c4786401d822e223a00ac07d002a0f741ef8039048a01d400e8f2d1e723b3c2a7805500d2023c7ac8087005101a679692b91c16107c51b91d700d235d200ec075002a0f7c21280750072091403e8081048e00541ee83df29ca4ae4035809906164f94049800b1e5e3c9c00e81e91d8a232c41a805505ba1c948288eef077e4cdc093842704ea07ec108823a8127026418580930a8e4b046ab8921106a00ec828820b21ba2874733812f029a2f32049cf3b1d8e01ec6e3803b1af20c6c73940758072091412383dd07be00a427f83172cda01d404e9375012620d47828f271e7a292c2418ef1058639ca04ecf2d1ec211f47ac409387be0f7401c8245005213fc18b807500aa59b4960883520a24f0413a8089a44a07ea03acec51d9e4f7c3a180748073005401c94e50072091c1ee855709fe0c5c0518f05212a09147608ed713da14042be827505b60c24526825e80730224123801507ba01ac12280390016127c7608f6d1e0a031420b922500aa05840fd83a100d309d49734039848a02242ed807d010200541ee83df013a03140518f3b1da200e4706809906164f9406580690526084404940cb8f8a0e74105861a81271c94828936d029a109c0048127047500e61ee80890bb6028c79d82451da201541ef809d0716024c01c87930f8a01a45f482931aea3b9a051c245048e00541ee83df092248940fd8a2709fe480c55483152946039a04ec05b1e4e3b149128069106a13fc43e8f308127091404485db048e00541ee83df001a044ca5883f9013a028c91281fb04ea0a4437d86f10126016c24884fd2a7a0c52049c7930f8a1f1c828872927823b1c768924f0caa13fc7694089848e0f741ef8f2d1e723c3c0498e0b018a475c3e2872520a209147678069210e4db449f82930916135c16d8d750112044ca5891d3070622a2044c3dd07be3cb406280931c16091c7878f39048a022476740c59b3a13fc66a408980aa08748eb89510f8a02240348af71dc9024e1ee83df1e5a01f400a8245011e4f940d18093082e4ae47af8f590b26021c1ce87cb104613b2049cecf1e72135c7a089ed096e09d46e5408f8132025c6c9408788fe119473e831b1e9501d676390011be901a6392905100aa153c9b68233084e0b6c261831480b754ec797401d83d2159200ac247098600540b8801d02520c0c912801e803b)))) (q (q (ReplayFast.packedGroup 6 0xfe404792250086030c0fd8243054200b4109824519ce2072047c01b00ca0fdc48080910126023c033842f244a01dc17d885310320a9479a8a3707ce08ac23080998bb63832049c06501222064008801b07ee0fd41f5806f244a11448c28491014a12cc2aa82a1054a4d541dd8015085e3cd40498da508d637ec07f81648127118447c80411516139ca8f40918022006c03283f907ea0244037922508a2149c8c2826305c20a8415284411dbe132c8738e6117a211aa048c01b00ca0fe41fa890110a601dc17d808f0ab210bc89e8e6101220a945e840918432429c40e941f034207fa047c06524060222032d2250542240400d806500fe082c1528077001e0c7203fc011082e48948c2826304190196032801100f3155c08d406580f20194480807f03f6090c1228af51caa339c1f1849d15a2022c04c843081170a9418a807680ff01e4b328e5480f3006c2988415244a240403b82a50121019600d890100ca14c420a8069859e214a032c08b15e9006e48080650192006c122806904860b3c03a81f480cb090c03286f12c060b82032c069048a090c032835b0545019603482450486006c03c809905ee071c83b807f054a0194043c8c702e10196299851b00ca10da03fc35b00d101e603482450486006c03a890102e20b3c1d74069848a090c03a89011fe2214c9c98099018e010c0a5816b02e1006e121801b0132031c02180c905ee59fc48082d9038a489417082a50546123437695f905aa499c90d904907a1006e03a890110a6225c03b8069146e091447982c3003625741c680530a8e15bc41a883d0e7e01e41cc92b480f338346fb93c31bf1006e034890100ea214c00d824503f601dc17d8ce7054a225c51b865500f201fc00880870292070c0329222810f0bc403a82651c1901fe480807500ee006c15082a500f20bec33e963d1b2e130c49b40798e3646ba00dc90100ea214c1ae835b112e01dc51b8655003609941788e0c80372404034829300ea01dc17d8853070a006a034c24500ea240451b807705f623cc81983af00d201c433b95a50cfa40ea03bc2432b5101d6008814680d340cc4808a41112e31ec286876480bf0054092405586a20762017c0210022033c02a8199015e00bc0c49297244a04aa017c1a7004205c48ec81d301ae0044067805503320d3c0578205005e00a40af813d2bee48940de812b0e0a4d1c12b919f228e07743df87b90302060c898876b0fce21541f5817d121e04ec370872700a610aa02ac1db005e0044067802900420bf4095825706961eec3df87b70f721ffc42f87e710aa01540c486891186242c0de405586960d940b88029004247640e980d7121606f430788b311861ae40ee86df0dc248bc898844507d610ac9ea84ad10ae12246b48484805f0044067802909ce06644858011019e00a4273819909c206240ca8021037a069c9ea9141244a12f437786ed05fa04ac0d684db069603b422b82fb043e0a941794021a44a0084071801105160d3c05a80bf0622095c3dc802f10aa03a448682aa805f57dc113402183b6004414580210d1600ba010c0110516076c02a805f144a008202fc2fb00220a2c0ed81fb05da5164010405583c6015414785b503b602fc008828b069602d4387836526b20d7c3db87b900be1a8c42a80e900c31934476405580aa076c05f801105160d2c0fd81e323b242ec3c191410ba201fc377871b01d201849ac87b910aa05d4155406185f60bb4a5e90cd1ee100be14f802f0555015603081d900220154145406180220a2c1ad80548043008415540558556008411388190561008635080b501ee017c017829f0d16015405f836503c61c1c074860f0c621acc438886b10be1a8c01085b50b6e0bec1768227051e0ae4082402f805e138403f806106aa0cd2030c213044e12f427c402f817e01540f1859300c200bc73082fb0aba020a017c05503f6018438d821301ee00bc03f9131285648bc2c390f7050a1c02017c1e30b26111c017406183c6164c02a80bf01d2183c04182fb05da0d54152898280bf29441134055869602fa017c1e30e0e075405f40218c6212bca54401b9fa20b3cac3910a80330b9c1244011804248a40f881ef0022116c2d2859d1a9601bc912823700361c5435081fb075a00bc2ab95f7002a0064194829d0bd2015442082912a164a042848aa9151501561708248805f0084914801100de48940fd81f103da352c11b801b0e2a45a401780550ba20b84124812505ce33da02ad22503f6116c11b8055024a0b9c1228cf705220894a3880e480ab489400c832908721312017c0110a3a0086008871500aa008438a801100aa01bc91281fb08f214bc00d878301e6480ca9485d11102252490282a12af63a843608d4b1d6214944ab9592804345a40548011244a006c156825d2bee0c5c010817106ae138c0174055a44a07ec23c852f0a52189c03b86231a96133c2a085370f0602b480985230a2900be0548139003e46aca2281290222307c05b40119a964894008801b22d200bc33f84bd0f5100be912871509fa07c40178055002245a406481ed0036017c87793af056a0a54126405faaf6182401080a9003e01a40948265197e304438784e32af900be02a801122d21c546a592250036220402f802f00c101a600f81710152220c5278cb4805f182400a80c9005e) (q (ReplayFast.packedGroup 6 0xae00880010aa2171a00dc0890022489432c800d0002006c014d58d0405006e00880bb003600340378001050a2b5c12482d3007e1394091837d0405006e006801100de00041248013002e0e445444017801a0044000958d0419004e000819703ee145a006c0a5002a01bc002c24900030004008800d244a07ec3c1807900020044006922503f61e0c00286090419003612180290486004c0028609244a20bc0fd800d00021e0c0454013800a003451b82450c12090c000922503f6004c1d79033005601c2009c00d10a600440009225048a090c15188b505420b0c22083ef054a07ec00680770022000436a80a1034e0c74706829b06990016122802d001a090c009801b0002001400b83af02cd00160068243000a006c0088032805b006c0068243000a0044016803381423832016c243000a004c006801b048a23cc016895d0002005c1d79033253e1cdc70190a11bed00b600682430026006c44b82450a7a214c00880670ab200b400b83d9075e05c485393d507520cdc224402d81120004015c7832c65006e12180050036004429c8103000202243c183012c6604841438013001a37ec7058dff1c02151c0158e07214e2fc41ac83cc8057004410d401b848600140068e0e8027090c0144005801a001400d80290025006e0148005002e00440068001048a006c16782c70a7214a485a886905ea14ec0fd878323e63c0402b8757063a05cc9c1401b800a005c789802b003642d4070402b801a004405d8001024210749128d9703f6332c106401b800a005c16182450002006c1de8200803700041228f451b722d0479e4017802200340008029002e0c042ab80a5002a048479883cd1caa59b42138ee91e8a568c1d04017801a004e0348896800b00340148005048a005a002c00500220c04740812100220c047988037014a00542ab966d074239543e384270fd6397421f40058052003400280130036225a002c005058a00440068001216a07ec15281d10f06069c1a68d1f1e020a6c18e4029850200a485a81fa80270014009800d00020b6474080291e6233540158cd70f8a1f447748f4524da131caa58f4f023211cc405402b9e623a0423f8f5c80270044006801305b20484014889680270044006853d27660b1410d92250e3619a442982e1054a224a002c2d505a200341228013009200a401580050022003485382a1066e4efc0cb402b85a200a400982d5048a004410d800480530a040fd83510b05001695c800d0b9e23cc1d7800518f5004e1688245001a050400981fb06a2160c00b40138052050400682452066000414085cf075e004c3c180f080270034479807712ba0e34029929d0e7a004c3a88221022e1dd4055872680530504122800d214e07ec1408017875e0e6401040139daa02cc004400da44a00ac014833b001a000411481fb05c20a940098011060214a43c183330eae069c1e78203063a10ec0f2401383f60a1c12280290056005c000802d019241dc0098e3d2a15004e00986d5055900b600b8001083500ae015801715e900ae0068029005a0914121802b05020d9c02a9256805b429c27c93d5009500ae1228243001a000401590c3270a09440398340805700a4121800d059e429c01580e11cd900ae122800d0052090c85382cf002e4ae40708da51e063c2c54e816d04f63ff2014c243216a00340fd8281005200440f083010a5207340874029802207ec1409393048a0a9400b80010f060c54730950b0142003c7f98f22802f00049358025002e090c91281fb054a0a049c987831a120c5200bc243001a4ea401290a7008a003400081fb05c20a84152824519ce08e41409175008a0ba429e802524d60f940318299038a02e416f400d8486003416c922503f60a0412282a3054a0a8408f82d9244a07040dd881d1a1e00a403a93931cc246ba006c2450486000491281fb05c20a8415282a304720a0400b81c720ee0b54093848d0dda0034012802900ea0b542c4853f2942011a014c0c1017200b2006c02911e20032014c045005a02e404340178e86005a00dc0110175005e12182d5244a00441b182b70cca00040fd878306a60a9412291310036009400b401b802207ec1408239048a090c1708001005623bc014801b017603c401983c88037162429f829c802f0d4c16a800d11e2118c022802b2c460962006c67d151636947368f131e1e3c2c0b680168003006c021800100de004420b918504c6489405d82d905c20a841228049001a51841bd80f107c601fa006c213065d0006122801b00ca105402180011ce2006c03284150002023c797801b082a3cb400d85db082a00e46d44001811e010c000800d08fe3d6430d8db30bb600e60b5802e801b000400d8065082a4ae402180dd07421f1c00687eb1cfa176c0d383e907c610f42138fd921b900060218001001a00e473e400d808639fa000c01b00ca105495c804301ba0e8c3e78755011e029c0008f5f1b6e3d6c6a6816b0356428c2528273020203f4006804f0f1a04fc0d281ea8003006c03284152572023c01c801b082a010c06e83a30f9e1d546da816b00021292047c01b00ca105495c8243008603746d28e6d1e063c3423f839f0f8e1ca43f58f0f269e3c140478427093e10f2047d105021658ca032c901008601dc17d8245075e00840178399013228da021c01b00ca) (ReplayFast.packedGroup 6 0x7c00a824903f609d400680070006006400980251b5200ac762401985962b2a009c0070026007c0fd8275001a005400c802b1b5100660038013003e00540fd827507b200646da8e0b1e7201449c79336803300640588daa8027000400a8ec51b3e3b3c6fa83d90a5a00c476380ff25a1000e00380030179001e001801f03f609d4000800700263c840ae8ec28027001c000801f002a09240fd827500260574103401380020b2473382bd1d7e0e941658ed2800f00540018da7000200541248db5002a00046cf839b0592037403d4003803e07ec13a800d000200540148025000636a46cf8db500da001a001c00d005200940018f2f0006003401480252572007c0fd827500263d7c00dd093263d004e00680011da1000e01480250002005412482fb095a000c7678d371d8a176c01a90ad0d6a34743e386ad0d521a942a285430e521a8c9f4959a8007003401480252572007c0fd827500a200aca8e84a5006a00a400a801f00460ee400680252572000412482fb067607ec13a84ad00f642b49648d490f8a1f2411e9051108639f411782310a0a141c2a6854b0006165c2ee843b0026095400d95ff005a317404f84c30eba1ba2016c2fb0c9e036c3dd83132baa201c67e401b8002007c00a82490676312c26184bd013e0d241b7401383f6006c60a400385f60d2c35686a90d4a000c189801280574ae4796805b284900a600f81fb04ea0cec014800d000237d400a8cf911b22efca128bcb1c1900a619d801f03f609d40068001002a029c1358cf91da200c407f93f311b1007e00a830f0009006e00095e08033176ca1240178b260102007c2930022003c00b93d51a3d003e014801b033a006400b800f06661e0c008801f07ea4f541a681b8805300a4008809a8053003c00d81a70c96015c32787b90f0e00640ce80170e160004014826f049656349ea8266805302bc967401b8032005c007864b00ae09dc008809b069650dc3dc88550022026c9ea80d9121a09fa00cc0110141005e007864b00ae12b400b8019001e192c02b84ad002e0ccc008809b001e069c1a594370f761ee442f8855005252a414b40198666069c00780110142026c1a5801a802f0004ac6801700323f9a014c6df00c1006e38583790f76217c37291808033006416482cb060e003c325829300ae069c385833b095a092c00880a10136006c9b2802904e21e243c2878b10be1ef4a1b8ac7176a2fd4319945d0bb22112014c213052627ac007864b00ae006419d84ad0496029c3fa8029158e09dc5da8bf5185a06740a9914d0f5e1ecc3ad80f902f500a63fa800f00320cec14282830496192c262800f034e1c2c1bc87b70f56084c008809b01420034000812d0052183c48280828053321c8a68c068037004404d80a1001e069c385833b095a0d54188801b06f21eec3dc885f0f0e09c40d484d2803702840d3800f04ee0d340dc843b184e44cc00f40198526003400c8a35002e33e413a801b002247cc5878d1e8037006c9fe80bc803700047614019802e001400c84ef00220a4c00680a10326472a00cc0970506005c00284ef001e192c130851f0032004455082bb2436084c1a94019802e0c1c0024017848e005c00c846f052600a200cc019072a005c12382d1065a0a4c014803d239a006c1914029801e192c00680e10c31006e1418019002e091c168832b05b217ec1ca82e7050a006c90193630d36197c27a825a8037492c006841a8033005c1738247001e192c00090cd04c2143c28f801905a20e5460182ba80330034000846f10c6139421195a10559005e00b835505264334084800d0002089421082ac802f0a4c17382470506003c325800d0002005c3778019232e0984190839505e613d46ae892f03fe1264209869b00761ea200bc293002e006612a801106c5005e149831105ce09841ab8b670c5623f412384ad001e192c0068001098a0e448f88ad70c12494c5e8842525fa3092009c1b10b2631a2007d2250022028400081fb002e003c00c92030026089402e8d1f18ae2c3a00cc00f0022026c05081a700260d2c13b843b184d004e0068f22801f005c009833b003600a400c800d0002042418e95a9001e1a1416293fe803300a4009833b0036005c03580110142003400c863d02120c74156800f01aa1092014c33b00361c6c014801680331c6c000801916cd00a60fd80012b1a480c112935d04a5006e00b81fb002202840d3800d0002041c618819d060a10ec3dc8c810f0e56341258271014e31d490184070849005e0028013802202840068013048e36da009c31300260e040ec4013820e004404d80a1034e30c40ce834b060a10ec3dc8c810f0e09f412580ff04e100360448293002600440a3800d02b2022403780010036142c124810904c6005a00dc00d002600448f9801b0c96022402b806f1e01004e044800d0022006c325806f12e6015c009802b1a3e3c02009c06f002200344b9801b0c96022402b80010492026c1aa801301763c4c02f860f09a637ea00dc0110a4e11440008089003607cc01485290a7209443ab8551097500a64858011001a114491281f30e3601bc000802915ae0bfc124402980023494148401b811201bc00d818d0022051c006800100560d542858028805700440a38213001a01bc000818f2be600ac287853904920b642378191002d))) (q (ReplayFast.packedGroup 4 0x1c04080150016004400782c3059e2abc29f8009002e0bc402683b300260ffc20f40099ebe3d8c0048c1d1da1003e00892b9010200540058027058a003c00b804d10924f541b14017802e08aa007cf5500123cbc00e8e7e800f001400181fb080e480c0408245002a002c007802705864f54003400f80220b149ea8363062a21240264007880e002c122803f002a4dfc0268085062900160028003861e000c187824703f6090c13a800f000e0b34164801b0031007e00893d517fd006679080bd1b4e596c792803508ee0232003c1fb048609d4003800f9d963d4c7aa8d551b61001e00381fb04ea090c00780070032006e189801127aa006a007c8e1057a0b2c0078d951b3e368c6dc854908f6386a007c8e102da008c733877b1d01001e0fd8243000e003c008817107d24f541cd840f074e128c5ff80bd012a0162003d3d5005e00840088bff004a0af41658007003d009676180bd1e3a369c9198e6e8033006478e401f803e3622011c8e102da3a2a00fcde71c1e37e47058b7f1c0d006e4158d82803309e46d34013802a4f5408f4003800607ea006c00f03f5001e07f806c80070044007801f03f609d40068001002a000c0038e0d1ebe3b44b298db6800f000c000801f002a07ec13a800d004a4ae47af8ed11e5e006c6db40038002) (q (ReplayFast.packedGroup 2 0x1400a8081048a249c08689272962001c4c180110012002c00a800f003e2ca410981c90445004eafb800c800701bc001400f9e3a39bc79080bd037e3b0a004c0150149001e0758088800b000c0028007010200547bd807d1a720cdc16793851a7207ec462863912160d8c7b78448800f001412281fb0006) (ReplayFast.packedGroup 1 0x244a000c0008249001a00540058009000a004c0088007002e0104791834f27aa23e2003c00d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36755 : (runProg 6 (evenMask 217) (s36755,get4 s36755 0) p36755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h40 h76 h82 h84 h86 h88 h90 h104 h106 h110 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R (R Z7763 u110 110) u116 116),(R u1 Z3 1)⟩,⟨Z758,(R Z4736 u76 76),Z758,Z758⟩,⟨Z1911,Z5661,Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3884,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1156 88),Z4896,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,(R Z5766 u36 36),Z2155,Z2155⟩,⟨(R Z3123 u116 116),(R (R Z7052 u18 18) u82 82),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u40 Z371 40),Z4188,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1404,(R (R Z5039 u76 76) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2509 49),Z5868,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7227 u18 18) u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4546,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1643 88),(R Z5436 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2739 113),(R Z6679 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,(R Z7395 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3745,Z7836,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4759 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5706,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3002,Z6959,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),(R Z4022 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4957 u38 38) u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2230,(R Z5788 u36 36),Z2230,Z2230⟩,⟨Z3177,(R Z7133 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z4358,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,(R Z5117 u36 36),Z1478,Z1478⟩,⟨(R u113 Z2535 113),Z6071,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z669,(R Z4580 u36 36),Z669,Z669⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5481 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2791,(R (R Z6749 u18 18) u82 82),Z2791,Z2791⟩,⟨Z3560,(R Z7640 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4842 u106 106),Z969,Z969⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5724 u38 38),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3057 127),(R Z6988 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z291,(R (R Z4088 u38 38) u76 76),Z291,Z291⟩,⟨(R u90 Z1318 90),(R (R Z4993 u38 38) u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2276,(R Z5810 u38 38),Z2276,Z2276⟩,⟨Z3212,(R (R Z7176 u18 18) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R Z482 u26 26),Z4470,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1504,Z5145,Z1504,Z1504⟩,⟨Z2594,(R (R Z6203 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3359,(R (R (R Z7269 u18 18) u82 82) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z708,(R Z4616 u38 38),Z708,Z708⟩,⟨(R Z1789 u36 36),Z5606,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2834 127),Z6823,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,Z7666,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R Z4867 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2139,Z5745,Z2139,Z2139⟩,⟨Z3094,(R Z7033 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),(R Z4150 u36 36),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1349,(R (R Z5018 u36 36) u76 76),Z1349,Z1349⟩,⟨Z2354,Z5837,Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R (R Z7197 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4513 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),(R Z5164 u38 38),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2668 u36 36),Z6487,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3445,(R (R (R Z7291 u18 18) u82 82) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z733 15),(R Z4664 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5632 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2881 u24 24),(R (R Z6878 u110 110) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3665,Z7722,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3721,Z7786,(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R (R Z4741 u36 36) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1918,(R Z5669 u36 36),Z1918,Z1918⟩,⟨Z2965,(R (R (R Z6913 u18 18) u82 82) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),(R Z3974 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R Z4909 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2159,(R (R Z5771 u36 36) u106 106),Z2159,Z2159⟩,⟨(R u63 Z3127 63),Z7108,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z390,Z4326,Z390,Z390⟩,⟨(R u90 Z1424 90),(R Z5044 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2518 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4553 u36 36) u38 38),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1655,(R Z5455 u38 38),Z1655,Z1655⟩,⟨Z2750,(R (R Z6714 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3530,Z7424,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7842,(R u65 Z31 65)⟩,⟨Z917,Z4767,Z917,Z917⟩,⟨(R u40 Z1978 40),(R (R Z5710 u36 36) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3012 u106 106),Z6972,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u22 Z250 22),Z4038,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1247,(R Z4980 u76 76),Z1247,Z1247⟩,⟨(R Z2240 u111 111),(R Z5795 u38 38),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3192,Z7146,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,Z5127,Z1482,Z1482⟩,⟨(R u113 Z2540 113),Z6095,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R Z7251 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z4588 u36 36),Z689,Z689⟩,⟨Z1751,(R Z5491 u106 106),Z1751,Z1751⟩,⟨(R Z2801 u86 86),(R (R Z6754 u18 18) u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3578,Z7647,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3826,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z4852 u106 106),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z2104,Z5730,Z2104,Z2104⟩,⟨Z3068,(R Z6997 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R Z297 u86 86),(R Z4109 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u90 Z1326 90),(R (R Z5003 u38 38) u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2300,(R Z5817 u106 106),Z2300,Z2300⟩,⟨Z3221,(R (R Z7180 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u90 Z491 90),(R Z4478 u38 38),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u22 Z1514 22),(R Z5149 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2598 49),(R (R (R Z6221 u18 18) u82 82) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3393,Z3393⟩⟩,⟨⟨Z718,Z4626,Z718,Z718⟩,⟨Z1799,(R (R Z5610 u36 36) u106 106),Z1799,Z1799⟩,⟨(R u127 Z2846 127),Z6833,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,Z7676,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨(R u22 Z1086 22),(R Z4871 u38 38),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2143,Z5752,Z2143,Z2143⟩,⟨Z3100,(R (R Z7038 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z335 79),(R Z4154 u38 38),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1369,Z1369⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z5844 u106 106),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3244 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z573,(R Z4518 u38 38),Z573,Z573⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5170,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6563,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3455,Z7296,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z738 15),Z4682,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5638,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2912,Z6886,Z2912,Z2912⟩,⟨Z3689,(R Z7729 u110 110),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R Z7795 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4745 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R Z5678 u38 38),Z1923,Z1923⟩,⟨(R Z2987 u26 26),Z6917,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4002,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R Z4913 u76 76),Z1181,Z1181⟩,⟨Z2214,(R Z5776 u36 36),Z2214,Z2214⟩,⟨(R u127 Z3152 127),Z7117,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4336 u38 38),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1433 90),(R Z5054 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2527 113),Z6011,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4560 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5465 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,(R Z6728 u116 116),Z2764,Z2764⟩,⟨Z3538,(R Z7485 u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4827,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5715 u36 36),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3024 63),Z6977,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u22 Z264 22),(R Z4052 u76 76),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u90 Z1264 90),(R (R Z4984 u76 76) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2246,(R (R Z5800 u38 38) u106 106),Z2246,Z2246⟩,⟨Z3198,Z7162,Z3198,Z3198⟩⟩,⟨⟨Z455,(R Z4436 u38 38),Z455,Z455⟩,⟨Z1494,(R Z5131 u106 106),Z1494,Z1494⟩,⟨(R u49 Z2544 49),(R Z6155 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R Z7256 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨Z693,(R (R Z4594 u38 38) u106 106),Z693,Z693⟩,⟨(R Z1760 u106 106),Z5587,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2805 u86 86),(R (R Z6759 u18 18) u82 82),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3594,Z7651,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1027 22),Z4857,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2125,(R Z5735 u106 106),Z2125,Z2125⟩,⟨Z3080,(R Z7012 u110 110),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z302 15),(R Z4118 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5007 u76 76),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2319,(R Z5822 u106 106),Z2319,Z2319⟩,⟨(R Z3227 u110 110),(R (R Z7186 u18 18) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4486 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1527 90),(R Z5154 u36 36),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2632 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R (R (R Z7283 u18 18) u82 82) u110 110),Z3417,Z3417⟩⟩,⟨⟨(R Z722 u110 110),Z4646,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1813,(R Z5615 u36 36),Z1813,Z1813⟩,⟨(R u127 Z2852 127),Z6838,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,Z7681,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3876,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4884 u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2147,(R (R Z5756 u36 36) u38 38),Z2147,Z2147⟩,⟨Z3110,(R (R Z7043 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z344 79),(R Z4162 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R (R Z5027 u38 38) u76 76),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z582,(R Z4526 u106 106),Z582,Z582⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5176 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6595,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,(R Z7349 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z744 79),Z4702,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),Z5650,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6897 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3694,Z7742,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7814 u110 110),(R u65 Z23 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4750 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1969,(R Z5690 u106 106),Z1969,Z1969⟩,⟨(R Z2991 u26 26),Z6930,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4012 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1216 88),(R Z4920 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2219,(R Z5781 u36 36),Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R Z7124 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4343 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1468,(R Z5093 u38 38),Z1468,Z1468⟩,⟨(R u113 Z2531 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4572 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5472 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2781,Z6742,Z2781,Z2781⟩,⟨Z3543,Z7634,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),Z4832,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2029 u111 111),(R Z5719 u38 38),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3049 127),Z6982,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z282,(R Z4078 u76 76),Z282,Z282⟩,⟨Z1273,(R Z4989 u76 76),Z1273,Z1273⟩,⟨(R Z2266 u36 36),(R Z5805 u38 38),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3202,(R Z7169 u110 110),Z3202,Z3202⟩⟩,⟨⟨Z472,Z4458,Z472,Z472⟩,⟨Z1499,(R Z5138 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R (R Z6175 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R (R (R Z7262 u18 18) u82 82) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z697,(R Z4604 u38 38),Z697,Z697⟩,⟨Z1765,Z5600,Z1765,Z1765⟩,⟨(R u63 Z2820 63),(R (R Z6763 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3615,Z7661,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1069,(R (R Z4861 u36 36) u106 106),Z1069,Z1069⟩,⟨(R Z2134 u106 106),Z5740,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3089,(R Z7028 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z314 15),Z4142,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5013 u36 36) u76 76),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R (R Z2343 u110 110) u111 111),Z5827,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3233 63),(R (R Z7191 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4502,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,(R (R Z5158 u38 38) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z6303,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,(R (R (R (R Z7287 u18 18) u82 82) u110 110) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z728 15),(R Z4656 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1846,(R Z5623 u38 38),Z1846,Z1846⟩,⟨(R u40 Z2865 40),Z6861,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3649,Z7696,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3880,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1150 u24 24),Z4891,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2151,(R (R Z5761 u36 36) u106 106),Z2151,Z2151⟩,⟨(R Z3119 u116 116),(R (R Z7048 u18 18) u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z354,Z4172,Z354,Z354⟩,⟨Z1393,(R Z5031 u76 76),Z1393,Z1393⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z5860,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3256 127),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z589,Z4534,Z589,Z589⟩,⟨(R Z1628 u24 24),Z5184,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),Z6623,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,(R Z7366 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),Z4726,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1901,Z5655,Z1901,Z1901⟩,⟨(R u113 Z2946 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3701,(R Z7755 u110 110),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z7765 u110 110),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R Z4738 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,Z5662,Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3885,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 Z1158 88),Z4897,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,(R Z5767 u36 36),Z2156,Z2156⟩,⟨Z3124,Z7057,Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),Z4318,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1413,(R (R Z5040 u76 76) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2511 49),Z5872,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R (R Z7228 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z620 15),Z4548,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1646 88),Z5441,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2743 113),Z6683,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,Z7411,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R (R Z7837 u110 110) u116 116),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4761 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1975 u110 110),Z5707,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u90 Z3004 90),Z6960,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4024 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4959 u76 76) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2236 u111 111),(R (R Z5789 u38 38) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3182,(R Z7134 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1479,(R Z5118 u38 38),Z1479,Z1479⟩,⟨(R u113 Z2536 113),Z6079,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R Z7246 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4585 u36 36),Z671,Z671⟩,⟨(R Z1736 u36 36),Z5486,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2793,(R (R Z6751 u18 18) u82 82),Z2793,Z2793⟩,⟨Z3561,Z7641,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4848,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z5725 u106 106),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3061 127),(R Z6989 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4090 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1320 90),(R Z4999 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 Z2285 112),(R Z5814 u38 38),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3214,(R (R Z7177 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z483 u26 26),Z4472,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u22 Z1508 22),Z5146,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2595 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3372,(R (R Z7270 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z709,(R Z4620 u38 38),Z709,Z709⟩,⟨Z1796,Z5607,Z1796,Z1796⟩,⟨(R u127 Z2837 127),(R Z6825 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,Z7673,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R Z4868 u38 38),Z1075,Z1075⟩,⟨Z2140,Z5746,Z2140,Z2140⟩,⟨Z3095,(R Z7035 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z328 79),(R Z4151 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,(R (R Z5019 u36 36) u76 76),Z1355,Z1355⟩,⟨Z2355,(R Z5838 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3239 63),(R (R (R Z7198 u18 18) u82 82) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4514 u36 36),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1550 u86 86),(R Z5165 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2669 u20 20),Z6551,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3451,(R (R Z7292 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),(R Z4670 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5635 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u88 Z2889 88),(R Z6880 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3666,(R Z7724 u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R (R Z7791 u110 110) u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z4742 u38 38) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1919,(R Z5670 u36 36),Z1919,Z1919⟩,⟨Z2966,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z201 1),Z3978,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R Z4910 u76 76),Z1167,Z1167⟩,⟨Z2189,(R (R Z5772 u36 36) u106 106),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7114 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4328,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u84 Z1425 84),(R Z5045 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2524 49),Z5995,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R (R Z7233 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4554 u36 36) u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,Z6720,Z2753,Z2753⟩,⟨Z3531,Z7428,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7845 u110 110),(R u65 Z32 65)⟩,⟨Z934,(R Z4803 u36 36),Z934,Z934⟩,⟨Z2003,(R Z5711 u36 36),Z2003,Z2003⟩,⟨Z3018,Z6973,Z3018,Z3018⟩⟩,⟨⟨(R u22 Z255 22),Z4042,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1259 u26 26),(R (R Z4981 u36 36) u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2241 u111 111),(R (R Z5796 u38 38) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3194,Z7158,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4426,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R Z5128 u36 36),Z1490,Z1490⟩,⟨Z2541,(R (R Z6103 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3321,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z690,(R Z4590 u38 38),Z690,Z690⟩,⟨Z1754,(R Z5492 u106 106),Z1754,Z1754⟩,⟨(R Z2802 u86 86),(R (R Z6755 u18 18) u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3589,(R Z7648 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨Z2108,Z5731,Z2108,Z2108⟩,⟨Z3071,Z7000,Z3071,Z3071⟩⟩,⟨⟨(R Z298 u86 86),(R Z4110 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u90 Z1327 90),(R Z5004 u76 76),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2314,(R Z5818 u106 106),Z2314,Z2314⟩,⟨(R Z3224 u110 110),(R (R Z7183 u18 18) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4480 u38 38),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u22 Z1515 22),(R (R Z5150 u36 36) u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2607 49),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3395,(R (R (R Z7280 u18 18) u82 82) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R Z719 u110 110),Z4630,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1800,(R Z5611 u36 36),Z1800,Z1800⟩,⟨(R u127 Z2847 127),(R Z6835 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,Z7677,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u22 Z1096 22),(R Z4873 u38 38),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2144,(R (R Z5753 u36 36) u38 38),Z2144,Z2144⟩,⟨Z3101,(R (R Z7040 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z340 79),(R Z4155 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,(R (R Z5023 u38 38) u76 76),Z1381,Z1381⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5845 u106 106),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3247 63),(R (R Z7215 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,(R Z4520 u38 38),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5171,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6571,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3456,Z7332,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z741 15),Z4690,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨(R u49 Z2914 49),Z6889,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3690,(R Z7731 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R Z7804 u110 110),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4746 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1956,(R Z5679 u38 38),Z1956,Z1956⟩,⟨(R Z2988 u26 26),Z6921,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4914 u76 76) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2215,(R Z5777 u36 36),Z2215,Z2215⟩,⟨(R u127 Z3153 127),Z7119,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,Z4338,Z406,Z406⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5055 u76 76),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2528 113),(R Z6015 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4564 u36 36) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5466 u36 36) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u22 Z2768 22),Z6729,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3539,(R Z7594 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z4828 u36 36),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5716 u36 36),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),(R Z6978 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4062 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1265 90),(R Z4985 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2252,(R (R Z5801 u38 38) u106 106),Z2252,Z2252⟩,⟨Z3199,(R Z7163 u110 110),Z3199,Z3199⟩⟩,⟨⟨Z459,Z4438,Z459,Z459⟩,⟨Z1495,Z5135,Z1495,Z1495⟩,⟨(R u49 Z2546 49),(R Z6159 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R Z7257 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z694,(R (R Z4595 u38 38) u106 106),Z694,Z694⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨Z2806,(R (R (R Z6760 u18 18) u82 82) u110 110),Z2806,Z2806⟩,⟨Z3595,Z7654,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,Z4858,Z1063,Z1063⟩,⟨(R Z2130 u106 106),(R Z5736 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,(R Z7013 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z305 15),(R Z4120 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5009 u76 76),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2338,Z5823,Z2338,Z2338⟩,⟨(R Z3228 u110 110),(R (R Z7187 u18 18) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4488 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1529,(R Z5155 u36 36),Z1529,Z1529⟩,⟨(R u113 Z2633 113),Z6235,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R (R (R Z7284 u18 18) u82 82) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z723 u110 110),Z4648,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1814,(R Z5616 u36 36),Z1814,Z1814⟩,⟨Z2855,Z6842,Z2855,Z2855⟩,⟨Z3644,(R Z7684 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3877,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z4886 u106 106),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2148,(R (R Z5758 u36 36) u38 38),Z2148,Z2148⟩,⟨Z3113,(R (R Z7044 u18 18) u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z346 79),(R Z4164 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R (R Z5028 u38 38) u76 76),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5854,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z585,(R Z4528 u106 106),Z585,Z585⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5177 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6607,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z7352,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),Z4706,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),Z5652,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),Z6899,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3696,(R Z7744 u110 110),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7815 u116 116),(R u65 Z24 65)⟩,⟨Z811,Z4756,Z811,Z811⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5692 u106 106),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2992,Z6933,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),(R Z4014 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1217 88),(R Z4953 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2223,(R Z5782 u36 36),Z2223,Z2223⟩,⟨(R u127 Z3164 127),Z7127,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4344 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1469,(R Z5095 u106 106),Z1469,Z1469⟩,⟨(R u113 Z2532 113),Z6039,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7242 u18 18) u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4577 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z5473 u38 38),Z1712,Z1712⟩,⟨Z2782,Z6746,Z2782,Z2782⟩,⟨Z3553,Z7635,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z951 84),Z4836,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2040 40),(R Z5720 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3050 127),Z6983,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z284,(R Z4080 u76 76),Z284,Z284⟩,⟨Z1287,(R Z4990 u76 76),Z1287,Z1287⟩,⟨(R (R Z2268 u36 36) u48 48),(R Z5806 u38 38),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨Z3203,(R Z7171 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z477,Z4464,Z477,Z477⟩,⟨Z1500,(R Z5139 u38 38),Z1500,Z1500⟩,⟨(R u113 Z2573 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,(R (R Z7263 u18 18) u82 82),Z3353,Z3353⟩⟩,⟨⟨Z702,(R Z4610 u38 38),Z702,Z702⟩,⟨Z1783,(R Z5601 u106 106),Z1783,Z1783⟩,⟨(R u63 Z2821 63),Z6768,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3616,(R Z7663 u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R Z4863 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,Z5741,Z2135,Z2135⟩,⟨Z3091,Z7029,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z315 15),Z4146,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,(R (R (R Z5014 u36 36) u76 76) u106 106),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u111 111),Z5829,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3234 63),(R (R Z7192 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4506,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1538 90),(R Z5159 u38 38),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2645 u116 116),Z6331,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3434,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R Z4661 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1848,(R Z5624 u38 38),Z1848,Z1848⟩,⟨(R u40 Z2871 40),(R Z6870 u110 110),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3651,Z7697,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,⟨(R Z1151 u24 24),Z4892,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2152,(R Z5762 u36 36),Z2152,Z2152⟩,⟨Z3120,(R (R (R Z7049 u18 18) u82 82) u110 110),Z3120,Z3120⟩⟩,⟨⟨(R u40 Z357 40),Z4178,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1394,(R Z5033 u76 76),Z1394,Z1394⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z5861,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨(R u127 Z3257 127),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z590,Z4536,Z590,Z590⟩,⟨Z1629,Z5191,Z1629,Z1629⟩,⟨(R u113 Z2732 113),(R Z6659 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,Z7368,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),Z4728,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,(R Z5656 u106 106),Z1905,Z1905⟩,⟨(R u113 Z2947 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3703,Z7758,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R Z7766 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4739 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R Z5664 u36 36),Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3886,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1159 88),Z4903,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2157,(R (R Z5768 u36 36) u106 106),Z2157,Z2157⟩,⟨(R u63 Z3125 63),Z7071,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4322,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1421 90),(R (R Z5041 u76 76) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2514 49),Z5955,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1647 88),(R Z5447 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2744 113),(R (R Z6691 u110 110) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3527,Z7412,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3747,(R Z7839 u110 110),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4763,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5708 u36 36) u38 38),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u90 Z3006 90),Z6969,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z244,Z4026,Z244,Z244⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4964 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2237 u111 111),(R Z5791 u38 38),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3186,Z7136,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,(R Z5120 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2537 113),Z6083,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z7247 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z678,(R Z4586 u36 36),Z678,Z678⟩,⟨(R Z1737 u38 38),(R Z5488 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2796,(R (R Z6752 u18 18) u82 82),Z2796,Z2796⟩,⟨Z3572,Z7642,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4849 u36 36),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2083,Z5726,Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6990,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z295,(R (R Z4096 u76 76) u106 106),Z295,Z295⟩,⟨(R u90 Z1321 90),(R Z5001 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5815 u38 38),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3216,(R (R Z7178 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z484 u26 26),(R Z4474 u36 36),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u22 Z1509 22),Z5147,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2596 49),(R (R Z6215 u18 18) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,(R (R Z7271 u18 18) u82 82),Z3375,Z3375⟩⟩,⟨⟨Z711,(R Z4622 u106 106),Z711,Z711⟩,⟨Z1797,(R (R Z5608 u36 36) u38 38),Z1797,Z1797⟩,⟨(R u127 Z2840 127),Z6828,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R Z7674 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1084 22),(R (R Z4869 u38 38) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2141,Z5750,Z2141,Z2141⟩,⟨Z3096,Z7036,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z331 79),(R Z4152 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R (R Z5020 u36 36) u76 76),Z1364,Z1364⟩,⟨Z2358,(R Z5840 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z567,(R Z4515 u36 36),Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5166,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6555 u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3452,Z7294,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),(R Z4672 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1868 u116 116),(R Z5636 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u88 Z2900 88),(R Z6882 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3670,Z7726,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R Z7793 u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z4743 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,(R Z5671 u36 36),Z1920,Z1920⟩,⟨Z2971,(R (R Z6915 u18 18) u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z206 1),Z3990,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,(R (R Z4911 u36 36) u76 76),Z1168,Z1168⟩,⟨Z2211,(R (R Z5773 u36 36) u106 106),Z2211,Z2211⟩,⟨(R u63 Z3140 63),(R Z7115 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4332 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u84 Z1429 84),(R Z5048 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2525 113),Z5999,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z643,(R (R Z4556 u36 36) u38 38),Z643,Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5462,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2755,Z6721,Z2755,Z2755⟩,⟨Z3533,Z7432,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R Z7850 u110 110) u116 116),(R u65 Z34 65)⟩,⟨Z935,(R Z4804 u38 38),Z935,Z935⟩,⟨Z2015,(R Z5712 u36 36),Z2015,Z2015⟩,⟨(R u63 Z3019 63),Z6974,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u22 Z259 22),Z4046,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R Z1260 u26 26),(R (R Z4982 u38 38) u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,(R (R Z5797 u38 38) u106 106),Z2242,Z2242⟩,⟨Z3195,(R Z7159 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),Z4428,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R Z5129 u38 38),Z1491,Z1491⟩,⟨(R u49 Z2542 49),Z6139,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R (R (R Z7254 u18 18) u82 82) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z691,(R Z4592 u38 38),Z691,Z691⟩,⟨Z1757,(R Z5493 u106 106),Z1757,Z1757⟩,⟨(R Z2803 u86 86),(R (R Z6756 u18 18) u82 82),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3591,(R Z7649 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1025 22),Z4854,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2121,(R Z5732 u106 106),Z2121,Z2121⟩,⟨Z3073,(R Z7005 u110 110),Z3073,Z3073⟩⟩,⟨⟨(R Z299 u86 86),(R Z4111 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u90 Z1330 90),(R (R Z5005 u76 76) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2315,(R Z5820 u106 106),Z2315,Z2315⟩,⟨Z3225,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4482,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1516,(R Z5151 u36 36),Z1516,Z1516⟩,⟨(R u49 Z2609 49),(R (R Z6225 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R (R Z7281 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u110 110),Z4632,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1808,(R Z5612 u36 36),Z1808,Z1808⟩,⟨(R u127 Z2849 127),(R Z6836 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R Z7679 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R Z4874 u38 38),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨Z2145,(R (R (R Z5754 u36 36) u38 38) u106 106),Z2145,Z2145⟩,⟨Z3107,(R (R Z7041 u18 18) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z341 79),(R Z4156 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R (R Z5024 u38 38) u76 76),Z1382,Z1382⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z5850 u106 106),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3248 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z580,Z4522,Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5172 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,Z6583,Z2700,Z2700⟩,⟨Z3458,Z7334,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),Z5642,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2917 49),Z6891,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3691,(R Z7737 u110 110),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7807,(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4748 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1957,Z5686,Z1957,Z1957⟩,⟨(R Z2989 u26 26),Z6922,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4918 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2217,(R Z5778 u36 36),Z2217,Z2217⟩,⟨(R u127 Z3154 127),Z7120,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4341 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1438 84),(R Z5056 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2529 113),Z6023,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7238 u18 18) u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4568 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5470 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u22 Z2771 22),(R (R Z6731 u18 18) u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3540,Z7621,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z4829 u38 38),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5717 u38 38),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3037 63),(R Z6979 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z275,(R Z4072 u76 76),Z275,Z275⟩,⟨(R u90 Z1267 90),(R Z4986 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2258,(R Z5802 u38 38),Z2258,Z2258⟩,⟨Z3200,Z7166,Z3200,Z3200⟩⟩,⟨⟨Z460,(R Z4442 u106 106),Z460,Z460⟩,⟨Z1496,Z5136,Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6163,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R (R Z7259 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z695,(R (R Z4596 u38 38) u106 106),Z695,Z695⟩,⟨(R Z1762 u106 106),(R Z5598 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2814 63),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R Z7656 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z4859 u36 36) u38 38),Z1064,Z1064⟩,⟨(R Z2131 u106 106),(R Z5737 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,Z7022,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4130,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5011 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2341,Z5825,Z2341,Z2341⟩,⟨(R Z3229 u110 110),(R (R Z7189 u18 18) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z519 15),Z4494,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1532 90),(R Z5156 u36 36),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2634 113),Z6287,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R (R Z7285 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R Z4652 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,(R (R Z5618 u38 38) u106 106),Z1815,Z1815⟩,⟨Z2859,Z6847,Z2859,Z2859⟩,⟨Z3645,(R Z7685 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3878,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1129,(R Z4887 u106 106),Z1129,Z1129⟩,⟨Z2149,(R (R Z5759 u36 36) u38 38),Z2149,Z2149⟩,⟨Z3116,(R (R Z7045 u18 18) u82 82),Z3116,Z3116⟩⟩,⟨⟨Z349,Z4168,Z349,Z349⟩,⟨Z1390,(R (R Z5029 u76 76) u106 106),Z1390,Z1390⟩,⟨(R u112 Z2499 112),Z5855,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3253 127),(R (R Z7221 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z587,Z4530,Z587,Z587⟩,⟨Z1606,Z5178,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6611,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,Z7353,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,(R Z5653 u36 36),Z1899,Z1899⟩,⟨(R u113 Z2940 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,Z7747,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7816 u116 116),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4757,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5693,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u90 Z2995 90),Z6934,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4016 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z4955 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,(R Z5786 u36 36),Z2224,Z2224⟩,⟨(R u127 Z3165 127),Z7131,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4346,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z5101,Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6043,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R (R Z7243 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4578 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5474 u38 38) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2787,Z6747,Z2787,Z2787⟩,⟨Z3555,Z7638,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z4838,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5722 u38 38),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3051 127),Z6984,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z286,(R (R Z4084 u36 36) u76 76),Z286,Z286⟩,⟨(R u90 Z1315 90),(R Z4991 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 Z2273 112),(R Z5808 u38 38),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3208,(R (R Z7173 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z480 u26 26),Z4466,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u22 Z1502 22),Z5140,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2575 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3355,(R (R Z7264 u18 18) u82 82),Z3355,Z3355⟩⟩,⟨⟨Z703,(R Z4613 u38 38),Z703,Z703⟩,⟨(R Z1786 u36 36),Z5603,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),(R Z6775 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,(R Z7664 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R Z4865 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2137,Z5742,Z2137,Z2137⟩,⟨Z3092,Z7030,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z317 15),Z4148,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1343,(R (R Z5015 u36 36) u76 76),Z1343,Z1343⟩,⟨(R (R Z2345 u110 110) u111 111),Z5830,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3235 63),(R (R Z7193 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1539 90),(R Z5162 u38 38),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2652,(R Z6335 u110 110),Z2652,Z2652⟩,⟨Z3437,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),(R Z4662 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1853,(R Z5625 u106 106),Z1853,Z1853⟩,⟨(R u40 Z2873 40),Z6872,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3661,Z7704,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3882,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1153 u24 24),Z4893,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,(R Z5763 u36 36),Z2153,Z2153⟩,⟨(R Z3121 u116 116),(R (R (R Z7050 u18 18) u82 82) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u40 Z360 40),Z4182,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1400,(R Z5034 u76 76),Z1400,Z1400⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z5862,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3259 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z591,Z4542,Z591,Z591⟩,⟨(R Z1630 u24 24),Z5192,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),Z6667,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,Z7369,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z754 79),Z4730,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1906,Z5658,Z1906,Z1906⟩,⟨(R u113 Z2952 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3708,(R Z7759 u110 110),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R Z7767 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R Z4740 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1917,(R (R Z5665 u36 36) u106 106),Z1917,Z1917⟩,⟨Z2961,(R (R Z6912 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z194,Z3895,Z194,Z194⟩,⟨(R u88 Z1161 88),(R Z4908 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2158,(R (R Z5769 u36 36) u106 106),Z2158,Z2158⟩,⟨(R u63 Z3126 63),Z7107,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4324,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5042 u76 76),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u49 Z2515 49),Z5959,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4552,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1649 88),(R Z5454 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2745 113),(R Z6695 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3528,Z7423,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R Z7841 u116 116),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4766,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5709 u36 36),Z1977,Z1977⟩,⟨(R u90 Z3009 90),Z6971,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z247,Z4030,Z247,Z247⟩,⟨Z1235,(R Z4965 u76 76),Z1235,Z1235⟩,⟨(R Z2238 u111 111),(R Z5794 u38 38),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3188,Z7139,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z446 65),Z4368,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,Z5125,Z1481,Z1481⟩,⟨(R u113 Z2538 113),(R Z6087 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R (R Z7248 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z688,(R Z4587 u36 36),Z688,Z688⟩,⟨Z1750,(R Z5489 u106 106),Z1750,Z1750⟩,⟨Z2800,(R (R Z6753 u18 18) u82 82),Z2800,Z2800⟩,⟨Z3575,Z7646,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4850 u38 38),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2084,Z5727,Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z6991,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4102 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u90 Z1324 90),(R (R Z5002 u36 36) u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,(R Z5816 u38 38),Z2295,Z2295⟩,⟨Z3218,(R (R Z7179 u18 18) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R Z485 u26 26),(R Z4476 u36 36),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1510,(R (R Z5148 u36 36) u38 38),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R (R Z7278 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨Z714,(R Z4624 u106 106),Z714,Z714⟩,⟨Z1798,(R Z5609 u36 36),Z1798,Z1798⟩,⟨(R u127 Z2841 127),Z6829,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,(R Z7675 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1085 22),(R Z4870 u38 38),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2142,Z5751,Z2142,Z2142⟩,⟨Z3097,(R (R Z7037 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z334 79),(R Z4153 u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R (R Z5021 u38 38) u76 76),Z1366,Z1366⟩,⟨Z2367,(R Z5842 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3242 63),(R (R Z7200 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z568,(R Z4516 u36 36),Z568,Z568⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5167,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6559 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3454,Z7295,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z737 15),Z4676,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5637 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6884 u18 18) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3686,(R (R Z7727 u110 110) u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R Z7794 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R Z4744 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1922,(R (R Z5673 u38 38) u106 106),Z1922,Z1922⟩,⟨Z2977,(R (R Z6916 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z211 1),Z3998,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1171,(R (R Z4912 u38 38) u76 76),Z1171,Z1171⟩,⟨Z2212,(R Z5774 u36 36),Z2212,Z2212⟩,⟨(R u127 Z3151 127),Z7116,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4334 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5050 u76 76),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2526 113),Z6007,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4558 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5464 u36 36) u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u22 Z2762 22),(R Z6727 u110 110),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3536,Z7442,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨(R Z938 u20 20),(R Z4806 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2016,(R Z5714 u36 36),Z2016,Z2016⟩,⟨(R u63 Z3023 63),Z6976,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4048,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1262 90),(R Z4983 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2245,(R (R Z5799 u38 38) u106 106),Z2245,Z2245⟩,⟨Z3197,Z7161,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R Z4432 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,Z5130,Z1492,Z1492⟩,⟨(R u49 Z2543 49),Z6151,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7255 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z692,(R (R Z4593 u38 38) u106 106),Z692,Z692⟩,⟨(R Z1759 u106 106),Z5502,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2804 u86 86),(R (R Z6758 u18 18) u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3593,Z7650,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3842,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1026 22),Z4856,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2122,(R Z5733 u106 106),Z2122,Z2122⟩,⟨Z3075,(R Z7006 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z300,(R Z4116 u76 76),Z300,Z300⟩,⟨(R u90 Z1333 90),(R Z5006 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2318,(R Z5821 u106 106),Z2318,Z2318⟩,⟨(R Z3226 u110 110),(R (R (R Z7185 u18 18) u82 82) u116 116),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨(R u22 Z1520 22),(R Z5152 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2610 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R Z7282 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z721 u110 110),Z4642,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1812,(R Z5614 u36 36),Z1812,Z1812⟩,⟨(R u127 Z2850 127),Z6837,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,Z7680,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z4883 u106 106),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2146,(R (R Z5755 u36 36) u38 38),Z2146,Z2146⟩,⟨Z3109,(R (R Z7042 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z343 79),Z4158,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1387,(R (R Z5026 u38 38) u76 76),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5851 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z581,Z4524,Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),(R Z6587 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3460,Z7344,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z743 79),Z4698,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),Z5646,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z6896,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3692,Z7740,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7812 u110 110) u116 116),(R u65 Z22 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4749 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1960,(R Z5687 u106 106),Z1960,Z1960⟩,⟨(R Z2990 u26 26),(R Z6928 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4010 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4919 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2218,(R Z5780 u36 36),Z2218,Z2218⟩,⟨(R u127 Z3162 127),Z7122,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4342 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z5092 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6031,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4570 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5471 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),Z6738,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3542,Z7633,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R Z4831 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5718 u38 38) u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3045 127),Z6981,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z277,(R Z4074 u76 76),Z277,Z277⟩,⟨(R u90 Z1268 90),(R Z4988 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5804 u38 38),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3201,(R (R Z7167 u110 110) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z470,(R Z4444 u106 106),Z470,Z470⟩,⟨Z1497,Z5137,Z1497,Z1497⟩,⟨(R u49 Z2549 49),(R (R Z6169 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R (R (R Z7261 u18 18) u82 82) u110 110),Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z4600 u38 38),Z696,Z696⟩,⟨(R Z1763 u106 106),(R Z5599 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2815 63),(R (R Z6762 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,Z7659,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,(R Z4860 u36 36),Z1065,Z1065⟩,⟨(R Z2133 u106 106),Z5738,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R Z7023 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5826,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3232 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1533 90),(R Z5157 u38 38),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2635 113),Z6299,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R (R Z7286 u18 18) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),(R Z4654 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R Z5619 u38 38),Z1817,Z1817⟩,⟨Z2860,Z6855,Z2860,Z2860⟩,⟨Z3647,(R Z7693 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3879,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1148,(R Z4888 u106 106),Z1148,Z1148⟩,⟨Z2150,(R (R Z5760 u36 36) u38 38),Z2150,Z2150⟩,⟨(R Z3118 u116 116),(R (R Z7047 u18 18) u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨Z1392,(R Z5030 u76 76),Z1392,Z1392⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z5856,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3254 127),(R (R Z7222 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z588,Z4532,Z588,Z588⟩,⟨(R Z1627 u24 24),Z5182,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6615 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R Z7359 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4722,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,(R Z5654 u38 38),Z1900,Z1900⟩,⟨(R u113 Z2943 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3699,Z7754,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R Z7833 u110 110),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4758 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1973 u104 104),Z5700,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u90 Z2998 90),Z6935,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z237 65),Z4018,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4956 u36 36) u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2229,(R Z5787 u36 36),Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z7132,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,Z5116,Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6067,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R (R Z7244 u18 18) u82 82) u110 110),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4579 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5479 u38 38),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2790,(R (R Z6748 u18 18) u82 82),Z2790,Z2790⟩,⟨Z3559,(R Z7639 u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z953 84),(R Z4839 u36 36),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z5723 u38 38),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3056 127),Z6986,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z288,(R (R Z4086 u38 38) u76 76),Z288,Z288⟩,⟨(R u90 Z1317 90),(R (R Z4992 u36 36) u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 Z2274 112),(R Z5809 u38 38),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3210,(R (R Z7175 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z481,Z4468,Z481,Z481⟩,⟨Z1503,(R Z5141 u106 106),Z1503,Z1503⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6199 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3357,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z705,(R Z4615 u38 38),Z705,Z705⟩,⟨(R Z1788 u36 36),Z5605,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2829,Z6818,Z2829,Z2829⟩,⟨Z3618,Z7665,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R Z4866 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2138,Z5744,Z2138,Z2138⟩,⟨Z3093,(R (R Z7031 u110 110) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z318 15),(R Z4149 u36 36),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1344,(R (R Z5016 u36 36) u76 76),Z1344,Z1344⟩,⟨(R Z2347 u111 111),Z5831,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3237 63),(R (R Z7196 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4512,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1542,(R Z5163 u38 38),Z1542,Z1542⟩,⟨Z2658,Z6343,Z2658,Z2658⟩,⟨Z3439,(R (R (R Z7290 u18 18) u82 82) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z732 15),(R Z4663 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1859,Z5630,Z1859,Z1859⟩,⟨(R u40 Z2876 40),Z6873,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3663,Z7711,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3883,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1154 u24 24),Z4895,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,(R Z5765 u36 36),Z2154,Z2154⟩,⟨(R Z3122 u116 116),(R (R Z7051 u18 18) u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u40 Z366 40),Z4186,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1401,(R Z5035 u76 76),Z1401,Z1401⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z5866,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3261 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨(R Z1631 u24 24),Z5432,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6675 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3503,(R Z7373 u110 110),Z3503,Z3503⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4733 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1907,Z5660,Z1907,Z1907⟩,⟨(R u113 Z2953 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3710,Z7762,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36755 ok36755)
